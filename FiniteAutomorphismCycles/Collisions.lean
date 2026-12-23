import FiniteAutomorphismCycles.Transfer

/-! Compare characters and their restrictions when two images coincide. -/

open scoped IsMulCommutative

open scoped commutatorElement

namespace MannPeriodic.Cycle
open Subgroup MannOdd MannOdd.RelativeCocycles MannOdd.ElementaryQuotients
open Module CategoryTheory
variable {P : Type} [Group P] [Finite P]

theorem exists_invariant_character_of_not_le {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p P) (K N : Subgroup P) [K.Normal] [N.Normal] (h : ¬ K ≤ N) :
    ∃ χ : K →* Multiplicative (ZMod p), Function.Surjective χ ∧
      (∀ g (k : K), χ (MulAut.conjNormal g k) = χ k) ∧
      ∀ k : K, k.val ∈ N → χ k = 1 := by
  let H := K.map (QuotientGroup.mk' N)
  haveI : Nontrivial H := by
    by_contra! ht
    apply h
    intro x hx
    let a : H := ⟨QuotientGroup.mk' N x, x,hx,rfl⟩
    haveI : Subsingleton H := ht
    exact (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val (Subsingleton.elim a 1))
  let V := relativeGenerators p K N
  letI : FiniteDimensional (ZMod p) V :=
    inferInstanceAs (FiniteDimensional (ZMod p) (Additive (PeriodicAutomorphismSequences.Elementary.modPAbelianization p H)))
  haveI : Nontrivial V := by
    by_contra! ht
    haveI : Subsingleton V := ht
    let φ := PeriodicAutomorphismSequences.Elementary.modPProjection p H
    have hf : frattini H = ⊤ := by
      rw [frattini_eq_modP_ker ((hP.to_quotient N).to_subgroup H)]
      exact top_unique (fun x _ => show Additive.ofMul (φ x) = (0 : V) from Subsingleton.elim (α := V) _ _)
    have hb : (⊥ : Subgroup H) = ⊤ := frattini_nongenerating (by rw [hf, bot_sup_eq])
    exact bot_ne_top hb
  obtain ⟨l,hl,hfix,_⟩ := SquareZero.exists_invariant_functional hP V
  let π := generatorProjection p K N
  let χ := l.toAddMonoidHom.toMultiplicative.comp π
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨v,hv⟩ := hl a.toAdd
    obtain ⟨k,hk⟩ := generatorProjection_surjective p K N (Multiplicative.ofAdd v)
    exact ⟨k, show χ k = a by change Multiplicative.ofAdd (l (π k).toAdd) = a
                              rw [show π k = _ from hk]
                              exact congrArg Multiplicative.ofAdd hv⟩
  · intro g k
    apply Multiplicative.toAdd.injective
    change l (generatorProjection p K N (MulAut.conjNormal g k)).toAdd = _
    rw [generatorProjection_conj, hfix]
    rfl
  · intro k hk
    have hq : (QuotientGroup.mk' N).subgroupMap K k = 1 :=
      Subtype.ext ((QuotientGroup.eq_one_iff k.val).mpr hk)
    have he : π k = 1 := by
      change PeriodicAutomorphismSequences.Elementary.modPProjection p _ ((QuotientGroup.mk' N).subgroupMap K k) = 1
      rw [hq,map_one]
    change l.toAddMonoidHom.toMultiplicative (π k) = 1
    rw [he,map_one]

omit [Finite P] in
theorem exists_scalar_lift (K : Subgroup P) [K.Normal]
    (χ : K →* Multiplicative (ZMod 2))
    (inv : ∀ (g : P) (b : K), χ (MulAut.conjNormal g b) = χ b) :
    ∃ d : P → (P ⧸ K) → ZMod 2,
      (∀ g h q, d (g*h) q = d g q + d h (q * QuotientGroup.mk' K g)) ∧
      (∀ (b : K) q, d b.val q = (χ b).toAdd) := by
  classical
  let π := QuotientGroup.mk' K
  let t (w : P ⧸ K) := (QuotientGroup.mk'_surjective K w).choose
  have ht (w : P ⧸ K) : π (t w) = w := (QuotientGroup.mk'_surjective K w).choose_spec
  let b (g : P) (w : P ⧸ K) : K := ⟨t w * g * (t (w * π g))⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (t w * g * (t (w * π g))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, ht, ht, mul_inv_cancel]⟩
  refine ⟨fun g w => (χ (b g w)).toAdd, ?_, ?_⟩
  · intro g h w
    have he : b (g*h) w = b g w * b h (w * π g) := by
      apply Subtype.ext
      change t w * (g*h) * (t (w * π (g*h)))⁻¹ = _ * _
      rw [map_mul, ← mul_assoc w (π g) (π h)]
      change _ = (t w * g * (t (w*π g))⁻¹) * (t (w*π g) * h * (t (w*π g*π h))⁻¹)
      group
    exact congrArg Multiplicative.toAdd ((congrArg χ he).trans (χ.map_mul _ _))
  · intro k w
    have he : b k.val w = MulAut.conjNormal (t w) k := by
      apply Subtype.ext
      change t w * k.val * (t (w * π k.val))⁻¹ = t w * k.val * (t w)⁻¹
      rw [show π k.val = 1 from (QuotientGroup.eq_one_iff _).mpr k.property, mul_one]
    exact congrArg Multiplicative.toAdd ((congrArg χ he).trans (inv (t w) k))

theorem sum_factor_of_invariant {Q U V k : Type} [Group Q] [Fintype Q] [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] (f : (Q → U) →ₗ[k] V)
    (h : ∀ g a, f (fun x => a (x*g)) = f a) :
    ∃ ℓ : U →ₗ[k] V, ∀ a, f a = ℓ (∑ g, a g) := by
  classical
  let ℓ := f.comp (LinearMap.single k (fun _ : Q => U) 1)
  refine ⟨ℓ, fun a => ?_⟩
  have single (g : Q) (u : U) : f (Pi.single g u) = ℓ u := by
    have e : (fun x : Q => (Pi.single g u : Q → U) (x*g)) = Pi.single 1 u := by
      funext x
      change (Pi.single g u : Q → U) (x*g) = (Pi.single 1 u : Q → U) x
      by_cases h1 : x = 1
      · subst x
        rw [one_mul,Pi.single_eq_same,Pi.single_eq_same]
      · have hg : x*g ≠ g := fun hh => h1 (mul_right_cancel (hh.trans (one_mul g).symm))
        simp [Pi.single_eq_of_ne hg, Pi.single_eq_of_ne h1]
    exact (h g (Pi.single g u)).symm.trans (congrArg f e)
  calc
    f a = f (∑ g, Pi.single g (a g)) := congrArg f (Finset.univ_sum_single a).symm
    _ = ∑ g, f (Pi.single g (a g)) := map_sum _ _ _
    _ = ℓ (∑ g, a g) := by simp only [single, map_sum]

theorem scalar_sum_vanishes_of_noncyclic
    {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (K : Subgroup P) [K.Normal] [Fintype (P ⧸ K)] (hn : ¬ IsCyclic (P ⧸ K))
    (d : P → (P ⧸ K) → ZMod 2) (χ : K →* Multiplicative (ZMod 2))
    (hd : ∀ g h q, d (g*h) q = d g q + d h (q * QuotientGroup.mk' K g))
    (hr : ∀ (b : K) q, d b.val q = (χ b).toAdd) (g : P) :
    ∑ q, d g q = 0 := by
  classical
  let Q := P ⧸ K
  let π := QuotientGroup.mk' K
  let c := π g
  let D := zpowers c
  let m := orderOf c
  have hm : g^m ∈ K := (QuotientGroup.eq_one_iff _).mp ((map_pow π g m).trans (pow_orderOf_eq_one c))
  let k : K := ⟨g^m,hm⟩
  have hpow (n : ℕ) (t : Q) : d (g^n) t = ∑ r ∈ Finset.range n, d g (t*c^r) := by
    induction n with
    | zero =>
      have e := hd 1 1 t
      simp only [map_one,mul_one] at e
      simpa only [pow_zero,Finset.range_zero,Finset.sum_empty] using! (add_left_cancel (e.symm.trans (add_zero _).symm))
    | succ n ih =>
      rw [pow_succ,hd,Finset.sum_range_succ,map_pow,ih]
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite (Q ⧸ D)
  have hperiod (w : Q) : ∑ b : D, d g (w * b.val) = (χ k).toAdd := by
    let e := finEquivZPowers (isOfFinOrder_of_finite c)
    calc
      ∑ b : D, d g (w * b.val) = ∑ t : Fin m, d g (w * ((e t : D) : Q)) :=
        (e.sum_comp (fun b : D => d g (w*b.val))).symm
      _ = ∑ t ∈ Finset.range m, d g (w*c^t) := Fin.sum_univ_eq_sum_range (fun n => d g (w*c^n)) m
      _ = d (g^m) w := (hpow m w).symm
      _ = _ := hr k w
  let enc (a : (Q ⧸ D) × D) : Q := a.1.out * a.2.val
  have hcoe (q : Q ⧸ D) (b : D) : ((q.out * b.val : Q) : Q ⧸ D) = q :=
    (QuotientGroup.mk_mul_of_mem q.out b.property).trans (Quotient.out_eq' _)
  have hbij : Function.Bijective enc := by
    constructor
    · rintro ⟨a,r⟩ ⟨b,s⟩ he
      have eqab : a = b := (hcoe a r).symm.trans ((congrArg (fun x : Q => (x : Q ⧸ D)) he).trans (hcoe b s))
      subst b
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
    · intro x
      let q : Q ⧸ D := x
      let b : D := ⟨q.out⁻¹ * x,QuotientGroup.eq.mp (Quotient.out_eq' q)⟩
      exact ⟨(q,b),mul_inv_cancel_left _ _⟩
  have hnotTop : D ≠ ⊤ := by
    intro htop
    exact hn ⟨c,fun x => show x ∈ D from htop ▸ mem_top x⟩
  obtain ⟨n,hn'⟩ := (hP.to_quotient K).exists_card_eq
  obtain ⟨r,_,rpow⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
    (hn' ▸ D.index_dvd_card)
  have hr0 : r ≠ 0 := fun h => hnotTop (Subgroup.index_eq_one.mp (rpow.trans (by simp [h])))
  have h2dvd : 2 ∣ Fintype.card (Q ⧸ D) := by
    rw [← Nat.card_eq_fintype_card,← D.index_eq_card,rpow]
    exact dvd_pow_self 2 hr0
  calc
    ∑ q, d g q = ∑ a : (Q ⧸ D) × D, d g (enc a) := (hbij.sum_comp (d g)).symm
    _ = ∑ q : Q ⧸ D, ∑ b : D, d g (q.out*b.val) := Fintype.sum_prod_type _
    _ = _ := by
      simp only [hperiod,Finset.sum_const,Finset.card_univ]
      obtain ⟨l,hl⟩ := h2dvd
      rw [hl,mul_comm 2 l,mul_nsmul,ZModModule.char_nsmul_eq_zero 2]

variable {ι : Type*} [Finite ι] (C : Cycle.{_,0} ι) (hP : ∀ j, IsPGroup 2 (C.Phase j))
variable (i : ι) (hs : Nontrivial (C.stablePhase i))

private theorem displacement_vanishes_on_core
    (d : C.Phase i → elementaryCenter (C.stableTorsionKernel hP i hs) 2)
    (hd : ∀ g h, d (g*h) = d g * MulAut.conjNormal g (d h))
    (hnil : ∀ g, d (d g).val = 1)
    (hS : ∀ s : C.stablePhase i, d s.val = 1) :
    ∀ b : elementaryCenter (C.stableTorsionKernel hP i hs) 2, d b.val = 1 := by
  obtain ⟨j,rfl⟩ := C.prev.surjective i
  let K := C.stableTorsionKernel hP (C.prev j) hs
  let B := elementaryCenter K 2
  let β (g : C.Phase (C.prev j)) := (d g).val * g
  have hmul (g h : C.Phase (C.prev j)) : β (g*h) = β g * β h := by
    change (d (g*h)).val * (g*h) = (d g).val*g*((d h).val*h)
    rw [hd, Subgroup.coe_mul, MulAut.conjNormal_apply]; group
  have hsq (g : C.Phase (C.prev j)) : β (β g) = g := by
    rw [show β g = (d g).val * g from rfl, hmul]
    change (d (d g).val).val * (d g).val * ((d g).val * g) = g
    rw [hnil,Subgroup.coe_one,one_mul,←mul_assoc,←pow_two,(d g).property.2.2,one_mul]
  let a : MulAut (C.Phase (C.prev j)) := {
    toFun := β
    invFun := β
    left_inv := hsq
    right_inv := hsq
    map_mul' := hmul }
  have ha : a^2 = 1 := by ext g; exact hsq g
  have hfix (s : C.stablePhase (C.prev j)) : a (s : C.Phase _) = s := by
    change (d s.val).val * s.val = s.val
    rw [hS,Subgroup.coe_one,one_mul]
  obtain ⟨t,ht,htcent,he⟩ := C.inner_root_of_fixes_stablePhase hP j hs a ha hfix
  intro b
  have hb : b.val ∈ (C.stableCentralizerTorsion hP hs (C.prev j)).normalCore :=
    C.elementaryCenter_stableTorsionKernel hP _ hs ▸ b.property
  have hc := C.stableCentralizerRoots_commute hP hs _ ⟨t,ht,htcent⟩
    ⟨b.val,(C.stableCentralizerTorsion hP hs (C.prev j)).normalCore_le hb⟩
  have hab : a b.val = b.val := by
    rw [← he]
    exact mul_inv_eq_iff_eq_mul.mpr hc
  exact Subtype.ext (mul_right_cancel (hab.trans (one_mul b.val).symm))

private theorem regular_character_obstruction
    (hneq : C.stableTorsionKernel hP i hs ≠ normalClosure (C.stablePhase i : Set _)) :
    let K := C.stableTorsionKernel hP i hs
    let Q := C.Phase i ⧸ K
    let U := Additive (elementaryCenter (⊤ : Subgroup (C.Phase i)) 2)
    letI : Fintype Q := Fintype.ofFinite Q
    ∃ (d : C.Phase i → Q → ZMod 2) (χ : K →* Multiplicative (ZMod 2)) (ℓ : U →ₗ[ZMod 2] ZMod 2),
      (∀ g h q, d (g*h) q = d g q + d h (q * QuotientGroup.mk' K g)) ∧
      (∀ (b : K) q, d b.val q = (χ b).toAdd) ∧
      ∀ (u : U), u ≠ 0 → ∃ g, (∑ q, d g q) • ℓ u ≠ 0 := by
  classical
  let P := C.Phase i
  let S := C.stablePhase i
  let N := normalClosure (S : Set P)
  let K := C.stableTorsionKernel hP i hs
  let Q := P ⧸ K
  letI : Fintype Q := Fintype.ofFinite Q
  let π := QuotientGroup.mk' K
  let B := elementaryCenter K 2
  let A := relativeRepresentation K 2
  let U := Additive (elementaryCenter (⊤ : Subgroup P) 2)
  have hN : N ≤ K := le_sup_right
  obtain ⟨χ,hχsur,hχinv,hχN⟩ := exists_invariant_character_of_not_le (hP i) K N
    (fun hle => hneq (le_antisymm hle hN))
  have hB : B ≤ K := elementaryCenter_le K 2
  let χB := χ.comp (Subgroup.inclusion hB)
  let addχ : A →+ ZMod 2 := {
    toFun a := (χB a.toMul).toAdd
    map_zero' := congrArg Multiplicative.toAdd χB.map_one
    map_add' x y := congrArg Multiplicative.toAdd (χB.map_mul x.toMul y.toMul) }
  let L : A →ₗ[ZMod 2] ZMod 2 := addχ.toZModLinearMap 2
  obtain ⟨e,he⟩ := stableTorsionKernel_translation_coordinates i C hP hs
  let f : (Q → U) →ₗ[ZMod 2] ZMod 2 := L.comp e.symm.toLinearMap
  have invariant (g : Q) (a : Q → U) : f (fun x => a (x*g)) = f a := by
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective K g
    let b := e.symm a
    have ew : e (A.ρ (π t) b) = fun x => a (x * π t) :=
      funext fun x => (he (π t) x b).trans (congrFun (e.apply_symm_apply a) _)
    change L (e.symm (fun x => a (x * π t))) = L b
    rw [←ew,e.symm_apply_apply]
    exact congrArg Multiplicative.toAdd (hχinv t ((Subgroup.inclusion hB) b.toMul))
  obtain ⟨ℓ,hℓ⟩ := sum_factor_of_invariant f invariant
  obtain ⟨d,hmul,hres⟩ := exists_scalar_lift K χ hχinv
  refine ⟨d,χ,ℓ,hmul,hres,?_⟩
  intro u hu
  apply Classical.byContradiction
  intro hnone
  have hzero (g : P) : (∑ q, d g q) • ℓ u = 0 := Classical.not_not.mp (fun h => hnone ⟨g,h⟩)
  let v (g : P) : A := e.symm (fun t => d g t • u)
  have hv (g : P) : e (v g) = fun t => d g t • u := e.apply_symm_apply _
  have hvadd (g h : P) : v (g*h) = v g + A.ρ (π g) (v h) := by
    apply e.injective
    rw [hv,map_add]
    funext t
    change d (g*h) t • u = (e (v g)) t + (e (A.ρ (π g) (v h))) t
    rw [hmul,add_smul,he,hv,hv]
  have hχv (g : P) : χ ((Subgroup.inclusion hB) (v g).toMul) = 1 := by
    apply Multiplicative.toAdd.injective
    change f (fun t => d g t • u) = 0
    rw [hℓ,← Finset.sum_smul,map_smul]
    exact hzero g
  let δ (g : P) : B := (v g).toMul
  have hδ (g h : P) : δ (g*h) = δ g * MulAut.conjNormal g (δ h) :=
    congrArg Additive.toMul (hvadd g h)
  have hnil (g : P) : δ (δ g).val = 1 := by
    change v (δ g).val = (0 : A)
    apply e.injective
    rw [hv,map_zero]
    funext t
    change d (δ g).val t • u = 0
    have hz := hres ((Subgroup.inclusion hB) (δ g)) t
    rw [show χ ((Subgroup.inclusion hB) (δ g)) = 1 from hχv g] at hz
    change d (δ g).val t = 0 at hz
    rw [hz]
    exact zero_smul _ _
  have hdS (a : S) : δ a.val = 1 := by
    change v a.val = (0 : A)
    apply e.injective
    rw [hv,map_zero]
    funext t
    change d a.val t • u = 0
    let k : K := ⟨a.val,C.stablePhase_le_stableTorsionKernel hP i hs a.property⟩
    have hh := (hres k t).trans (congrArg Multiplicative.toAdd (hχN k (le_normalClosure a.property)))
    rw [hh]
    exact zero_smul _ _
  have hcore := C.displacement_vanishes_on_core hP i hs δ hδ hnil hdS
  have hkerB (b : B) : χ ((Subgroup.inclusion hB) b) = 1 := by
    have hc : v b.val = (0 : A) := hcore b
    have h0 := congrFun ((hv b.val).symm.trans ((congrArg e hc).trans e.map_zero)) (1 : Q)
    change d b.val 1 • u = 0 at h0
    have hx := hres ((Subgroup.inclusion hB) b) 1
    change d b.val 1 = _ at hx
    rw [hx] at h0
    apply Multiplicative.toAdd.injective
    exact (smul_eq_zero.mp h0).resolve_right hu
  have hKe : K ≤ χ.ker.map K.subtype := by
    apply sup_le
    · intro b hb
      have heq : B = (C.stableCentralizerTorsion hP hs i).normalCore := C.elementaryCenter_stableTorsionKernel hP i hs
      let a : B := ⟨b,heq.symm ▸ hb⟩
      exact ⟨(Subgroup.inclusion hB) a,hkerB a,rfl⟩
    · intro a ha
      let k : K := ⟨a,hN ha⟩
      exact ⟨k,hχN k ha,rfl⟩
  obtain ⟨y,hy⟩ := exists_ne (1 : Multiplicative (ZMod 2))
  obtain ⟨k,rfl⟩ := hχsur y
  obtain ⟨b,hb,heq⟩ := hKe k.property
  exact hy ((congrArg χ (Subtype.ext heq)).symm.trans hb)

theorem stableTorsionKernel_eq_normalClosure_of_two_le_central_rank
    (hU : 2 ≤ finrank (ZMod 2) (Additive (elementaryCenter (⊤ : Subgroup (C.Phase i)) 2))) :
    C.stableTorsionKernel hP i hs = normalClosure (C.stablePhase i : Set _) := by
  by_contra hn
  obtain ⟨d,χ,ℓ,_,_,h⟩ := C.regular_character_obstruction hP i hs hn
  have hdim : finrank (ZMod 2) (ZMod 2) <
      finrank (ZMod 2) (Additive (elementaryCenter (⊤ : Subgroup (C.Phase i)) 2)) := by
    rw [finrank_self]; omega
  obtain ⟨u,hk,hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := ℓ) hdim)
  obtain ⟨g,hg⟩ := h u hu
  exact hg (by rw [show ℓ u = 0 from hk,smul_zero])

theorem stableTorsionKernel_eq_normalClosure_of_noncyclic
    (hnc : ¬ IsCyclic (C.Phase i ⧸ C.stableTorsionKernel hP i hs)) :
    C.stableTorsionKernel hP i hs = normalClosure (C.stablePhase i : Set _) := by
  classical
  let P := C.Phase i
  let K := C.stableTorsionKernel hP i hs
  letI : Fintype (P ⧸ K) := Fintype.ofFinite (P ⧸ K)
  letI : Nontrivial (C.stablePhase i) := hs
  letI : Nontrivial P := (C.stablePhase i).subtype_injective.nontrivial
  obtain ⟨z,_,hz,ho⟩ := UniqueMaximum.exists_central_prime_order 2 (hP i) (⊤ : Subgroup P) top_ne_bot
  let u : elementaryCenter (⊤ : Subgroup P) 2 :=
    ⟨z,mem_top _,fun t _ => (mem_center_iff.mp hz t).symm,ho ▸ pow_orderOf_eq_one z⟩
  have hne : u ≠ 1 := by
    intro he
    have hze : z = 1 := congrArg Subtype.val he
    simp [hze] at ho
  by_contra hn
  obtain ⟨d,χ,ℓ,hd,hr,h⟩ := C.regular_character_obstruction hP i hs hn
  obtain ⟨g,hg⟩ := h (Additive.ofMul u) hne
  exact hg (by rw [scalar_sum_vanishes_of_noncyclic (hP i) K hnc d χ hd hr g,zero_smul])

theorem normalClosure_stablePhase_le_edge_range :
    normalClosure (C.stablePhase i : Set _) ≤ (C.edge i).range := by
  letI : (C.edge i).range.Normal := ⟨by
    rintro _ ⟨x,rfl⟩ g
    exact ⟨C.mark i g x,(C.conjugate_edge i g x).symm⟩⟩
  apply normalClosure_le_normal
  intro x hx
  rw [← C.stablePhase_map_edge i] at hx
  obtain ⟨y,_,rfl⟩ := hx
  exact ⟨y,rfl⟩

theorem stableTorsionKernel_le_edge_range_of_noncyclic_or_two_le_central_rank
    (h : (¬ IsCyclic (C.Phase i ⧸ C.stableTorsionKernel hP i hs)) ∨
      2 ≤ finrank (ZMod 2) (Additive (elementaryCenter (⊤ : Subgroup (C.Phase i)) 2))) :
    C.stableTorsionKernel hP i hs ≤ (C.edge i).range := by
  rcases h with h | h
  · rw [C.stableTorsionKernel_eq_normalClosure_of_noncyclic hP i hs h]
    exact C.normalClosure_stablePhase_le_edge_range i
  · rw [C.stableTorsionKernel_eq_normalClosure_of_two_le_central_rank hP i hs h]
    exact C.normalClosure_stablePhase_le_edge_range i

theorem cyclic_quotient_normalClosure_of_cyclic_regular_quotient
    (hc : IsCyclic (C.Phase i ⧸ C.stableTorsionKernel hP i hs)) :
    IsCyclic (C.Phase i ⧸ normalClosure (C.stablePhase i : Set _)) := by
  let P := C.Phase i
  let S := C.stablePhase i
  let N := normalClosure (S : Set P)
  let K := C.stableTorsionKernel hP i hs
  let π := QuotientGroup.mk' N
  let f := PeriodicAutomorphismSequences.Elementary.modPProjection 2 P
  have hN : N ≤ K := le_sup_right
  have himage : K.map f ≤ N.map f :=
    (C.stableTorsionKernel_head_eq hP i hs).le.trans (map_mono le_normalClosure)
  have hK : K ≤ N ⊔ frattini P := by
    have he := map_le_iff_le_comap.mp himage
    rw [comap_map_eq] at he
    have hφ : frattini P = f.ker := frattini_eq_modP_ker (hP i)
    rwa [hφ]
  have hφ : K.map π ≤ frattini (P ⧸ N) := by
    apply map_le_iff_le_comap.mpr
    apply hK.trans
    apply sup_le
    · intro x hx
      change π x ∈ frattini (P ⧸ N)
      rw [show π x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
      exact (frattini _).one_mem
    · exact frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective N)
  letI : (K.map π).Normal := (inferInstance : K.Normal).map π (QuotientGroup.mk'_surjective N)
  let e := QuotientGroup.quotientQuotientEquivQuotient N K hN
  letI : IsCyclic (P ⧸ K) := hc
  exact Thompson.cyclic_of_frattini_quotient (K.map π) hφ
    (isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective)

theorem edge_range_eq_normalClosure_of_not_kernel_le
    (hn : ¬ C.stableTorsionKernel hP i hs ≤ (C.edge i).range) :
    (C.edge i).range = normalClosure (C.stablePhase i : Set _) ∧
      IsCyclic (C.Phase i ⧸ normalClosure (C.stablePhase i : Set _)) := by
  classical
  let P := C.Phase i
  let S := C.stablePhase i
  let N := normalClosure (S : Set P)
  let I := (C.edge i).range
  let K := C.stableTorsionKernel hP i hs
  let E := C.stableCentralizerTorsion hP hs i
  let B := E.normalCore
  let π := QuotientGroup.mk' N
  have hNI : N ≤ I := C.normalClosure_stablePhase_le_edge_range i
  have hcyc : IsCyclic (P ⧸ K) := by
    by_contra h
    exact hn (C.stableTorsionKernel_le_edge_range_of_noncyclic_or_two_le_central_rank hP i hs (Or.inl h))
  letI : IsCyclic (P ⧸ N) := C.cyclic_quotient_normalClosure_of_cyclic_regular_quotient hP i hs hcyc
  refine ⟨?_,inferInstance⟩
  apply le_antisymm _ hNI
  by_contra h
  let T := I.map π
  have hT : T ≠ ⊥ := by
    intro ht
    apply h
    intro x hx
    apply (QuotientGroup.eq_one_iff _).mp
    exact (show π x ∈ (⊥ : Subgroup (P ⧸ N)) from ht ▸ (show π x ∈ T from ⟨x,hx,rfl⟩))
  have h2 := ((hP i).to_quotient N).to_subgroup T
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2
    (h2.card_eq_or_dvd.resolve_left ((Subgroup.one_lt_card_iff_ne_bot T).mpr hT).ne')
  let L := zpowers (t : P ⧸ N)
  have hL : Nat.card L = 2 := (Nat.card_zpowers (t : P ⧸ N)).trans ((Subgroup.orderOf_coe t).trans ht)
  have hLT : L ≤ T := zpowers_le.mpr t.property
  have hKB : K.map π = B.map π := by
    change (B ⊔ N).map π = _
    have hmap : N.map π = ⊥ := (Subgroup.map_eq_bot_iff N).mpr (QuotientGroup.ker_mk' N).ge
    rw [Subgroup.map_sup,hmap,sup_bot_eq]
  have hKT : K.map π ≤ T := by
    rw [hKB]
    rintro _ ⟨b,hb,rfl⟩
    apply hLT
    apply LocalNormalizer.root_in_prime_subgroup L hL
    rw [← map_pow,(show b^2 = 1 from (E.normalCore_le hb).1),map_one]
  apply hn
  have hinc := map_le_iff_le_comap.mp hKT
  change K ≤ (I.map π).comap π at hinc
  rw [comap_map_eq,QuotientGroup.ker_mk',sup_eq_left.mpr hNI] at hinc
  exact hinc

include hP hs in

theorem central_roots_le_normalClosure_of_cyclic
    (hc : IsCyclic (C.Phase i ⧸ normalClosure (C.stablePhase i : Set _))) :
    elementaryCenter (⊤ : Subgroup (C.Phase i)) 2 ≤ normalClosure (C.stablePhase i : Set _) := by
  classical
  let P := C.Phase i
  let N := normalClosure (C.stablePhase i : Set P)
  let K := C.stableTorsionKernel hP i hs
  let Q := P ⧸ K
  letI := Fintype.ofFinite Q
  let π := QuotientGroup.mk' N
  let q := QuotientGroup.mk' K
  letI : IsCyclic (P ⧸ N) := hc
  letI : CommGroup (P ⧸ N) := IsCyclic.commGroup
  let B := elementaryCenter K 2
  let A := relativeRepresentation K 2
  let U := Additive (elementaryCenter (⊤ : Subgroup P) 2)
  let T := PeriodicAutomorphismSequences.Elementary.pTorsion 2 (P ⧸ N)
  let j : B →* T := (π.comp B.subtype).codRestrict T (fun b => by
    change (π b.val)^2 = 1
    rw [←map_pow,b.property.2.2,map_one])
  let L : A →ₗ[ZMod 2] Additive T := j.toAdditive.toZModLinearMap 2
  obtain ⟨e,he⟩ := stableTorsionKernel_translation_coordinates i C hP hs
  let f : (Q → U) →ₗ[ZMod 2] Additive T := L.comp e.symm.toLinearMap
  have invariant (g : Q) (a : Q → U) : f (fun x => a (x*g)) = f a := by
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective K g
    let b := e.symm a
    have ew : e (A.ρ (q t) b) = fun x => a (x*q t) :=
      funext fun x => (he (q t) x b).trans (congrFun (e.apply_symm_apply a) _)
    change L (e.symm (fun x => a (x*q t))) = L b
    rw [← ew,e.symm_apply_apply]
    apply Additive.toMul.injective
    apply Subtype.ext
    change π (t * b.toMul.val * t⁻¹) = π b.toMul.val
    rw [map_mul,map_mul,map_inv]
    exact mul_inv_eq_iff_eq_mul.mpr (mul_comm _ _)
  obtain ⟨ℓ,hℓ⟩ := sum_factor_of_invariant f invariant
  have hqnontriv : Nontrivial Q := by
    by_contra h
    letI := not_nontrivial_iff_subsingleton.mp h
    exact C.stableTorsionKernel_ne_top hP i hs (QuotientGroup.subgroup_eq_top_of_subsingleton K inferInstance)
  have h2q : 2 ∣ Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card]
    exact ((hP i).to_quotient K).card_eq_or_dvd.resolve_left (@Finite.one_lt_card Q _ hqnontriv).ne'
  intro z hz
  have hzK := C.central_roots_le_stableTorsionKernel hP i hs hz
  let b : B := ⟨z,hzK,fun g _ => hz.2.1 g (mem_top _),hz.2.2⟩
  let a : A := Additive.ofMul b
  have fix (w : Q) : A.ρ w a = a := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective K w
    change quotientAction K 2 (q g) b = b
    apply Subtype.ext
    exact mul_inv_eq_iff_eq_mul.mpr (hz.2.1 g (mem_top _)).symm.eq
  have constant (w : Q) : e a w = e a 1 := by
    have h := he w 1 a
    rw [fix,one_mul] at h
    exact h.symm
  have hv : f (e a) = 0 := by
    rw [hℓ]
    have hsum : (∑ w : Q, e a w) = 0 := by
      simp only [constant, Finset.sum_const, Finset.card_univ]
      obtain ⟨l,hl⟩ := h2q
      rw [hl,mul_comm 2 l,mul_nsmul,ZModModule.char_nsmul_eq_zero 2]
    rw [hsum,map_zero]
  change L (e.symm (e a)) = 0 at hv
  rw [e.symm_apply_apply] at hv
  exact (QuotientGroup.eq_one_iff z).mp (congrArg (fun t : Additive T => (t.toMul : P ⧸ N)) hv)

end MannPeriodic.Cycle

noncomputable section
namespace MannTwo.CollisionCharacters
open CategoryTheory Module groupCohomology Subgroup MannOdd MannOdd.Transport MannOdd.StrictTransport
open MannOdd.RelativeCocycles MannOdd.Restriction MannPeriodic MannPeriodic.Residual
open scoped Pointwise
variable {P : Type} [Group P] [Finite P]

private abbrev k := ZMod 2

theorem realize_character (hP : IsPGroup 2 P) (hnc : ¬ IsCyclic (P ⧸ J 2 P))
    (hU : Nat.card (U 2 P) = 2) (hH : finrank k (H1 (Thompson.thompsonRep 2 P)) = 0)
    (χ : J 2 P →* Multiplicative k) (inv : ∀ g j, χ (MulAut.conjNormal g j) = χ j) :
    ∃ β : MulAut P, β^2=1 ∧ (∀ g : P, β g*g⁻¹ ∈ T 2 P) ∧
      (∀ j ∈ J 2 P, β j*j⁻¹ ∈ U 2 P) ∧ ∀ j : J 2 P, β j.val = j.val ↔ χ j = 1 := by
  classical
  let B := T 2 P
  let K := J 2 P
  let Q := P ⧸ K
  let R := cofree k Q k
  let M := Thompson.thompsonRep 2 P
  let π := QuotientGroup.mk' K
  letI : Fintype Q := Fintype.ofFinite Q
  obtain ⟨f,hf⟩ := RegularTrace.regular_model hP hU hH
  obtain ⟨d,hd,hr⟩ := MannPeriodic.Cycle.exists_scalar_lift K χ inv
  have hB : B ≤ K := elementaryCenter_le _ _
  let χB := χ.comp (Subgroup.inclusion hB)
  let addχ : M →+ k := {
    toFun a := (χB a.toMul).toAdd
    map_zero' := congrArg Multiplicative.toAdd χB.map_one
    map_add' x y := congrArg Multiplicative.toAdd (χB.map_mul x.toMul y.toMul) }
  let ℓ := (addχ.toZModLinearMap 2).comp f.hom.toLinearMap
  have hlin (g : Q) (a : Q → k) : ℓ (fun w => a (w*g)) = ℓ a := by
    obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective K g
    have hi := inv s ((Subgroup.inclusion hB) (f.hom a).toMul)
    change addχ (f.hom (R.ρ (π s) a)) = addχ (f.hom a)
    erw [Rep.hom_comm_apply]
    exact congrArg Multiplicative.toAdd hi
  obtain ⟨L,hL⟩ := MannPeriodic.Cycle.sum_factor_of_invariant (Q := Q) (k := k) ℓ hlin
  have hz (g : P) : ℓ (d g) = 0 := by
    exact (hL (d g)).trans ((congrArg L (MannPeriodic.Cycle.scalar_sum_vanishes_of_noncyclic hP K hnc d χ hd hr g)).trans (map_zero L))
  let δ (g : P) : B := (f.hom (d g)).toMul
  have hcoc (g h : P) : δ (g*h) = δ g * MulAut.conjNormal g (δ h) := by
    have he : d (g*h) = d g + (fun t => d h (t*π g)) := funext (hd g h)
    have rep := (f.hom.toLinearMap.map_add (d g) (R.ρ (π g) (d h))).trans
      (congrArg (fun m : M => f.hom (d g)+m) (Rep.hom_comm_apply f (π g) (d h)))
    exact congrArg Additive.toMul ((congrArg f.hom he).trans rep)
  have hnil (g : P) : δ (δ g).val = 1 := by
    have hzero : χ ((Subgroup.inclusion hB) (δ g)) = 1 := Multiplicative.toAdd.injective (hz g)
    have hd0 : d (δ g).val = 0 := by
      funext w
      exact (hr ((Subgroup.inclusion hB) (δ g)) w).trans (congrArg Multiplicative.toAdd hzero)
    change f.hom (d (δ g).val) = (0 : M)
    erw [hd0,map_zero]
  let b (g : P) := (δ g).val*g
  have hmul (g h : P) : b (g*h) = b g*b h := by
    change (δ (g*h)).val * (g*h) = (δ g).val*g*((δ h).val*h)
    rw [hcoc,Subgroup.coe_mul,MulAut.conjNormal_apply]; group
  have hs (g : P) : b (b g) = g := by
    rw [show b g = (δ g).val*g from rfl,hmul]
    change (δ (δ g).val).val*(δ g).val*((δ g).val*g)=g
    rw [hnil,Subgroup.coe_one,one_mul,← mul_assoc,← pow_two,(δ g).property.2.2,one_mul]
  let β : MulAut P := {
    toFun := b
    invFun := b
    left_inv := hs
    right_inv := hs
    map_mul' := hmul }
  have dis (s : P) : β s*s⁻¹ = (δ s).val := by
    change (δ s).val*s*s⁻¹=(δ s).val
    rw [mul_assoc,mul_inv_cancel,mul_one]
  refine ⟨β,?_,fun g => dis g ▸ (δ g).property,?_,?_⟩
  · ext g
    exact hs g
  · intro j hj
    let w : M.ρ.invariants := ⟨f.hom (d j),fun g => by
      erw [← Rep.hom_comm_apply]
      exact congrArg f.hom (funext fun t => (hr ⟨j,hj⟩ (t*g)).trans (hr ⟨j,hj⟩ t).symm)⟩
    exact dis j ▸ (relativeInvariantsEquiv K 2 Thompson.centralRoots_le_thompson w).property
  · intro j
    have ht : β j.val = j.val ↔ δ j.val = 1 := by
      rw [← Subtype.coe_inj,← dis,Subgroup.coe_one,mul_inv_eq_one]
    rw [ht]
    constructor
    · intro h
      have he : f.hom (d j.val) = f.hom 0 := (congrArg Additive.ofMul h).trans f.hom.toLinearMap.map_zero.symm
      have hi := congrFun (hf.injective he) (1 : Q)
      exact Multiplicative.toAdd.injective ((hr j 1).symm.trans hi)
    · intro h
      have he : d j.val = 0 := funext fun t => (hr j t).trans (congrArg Multiplicative.toAdd h)
      change f.hom (d j.val) = (0 : M)
      erw [he,map_zero]

omit [Finite P] in
private theorem commutes_inner_of_central (β : MulAut P) (j : P) (hj : β j*j⁻¹ ∈ U 2 P) :
    Commute β (MulAut.conj j) := by
  let u := β j*j⁻¹
  have hc : ∀ y, Commute u y := fun y => hj.2.1 y (mem_top _)
  change β * MulAut.conj j = MulAut.conj j * β
  ext y
  change β (j*y*j⁻¹) = j*β y*j⁻¹
  rw [map_mul,map_mul,map_inv,show β j = u*j by simp [u,mul_assoc]]
  calc
    _ = u*(j*β y*j⁻¹)*u⁻¹ := by group
    _ = _ := mul_inv_eq_iff_eq_mul.mpr (hc _).eq

theorem kills_coefficients_of_inner (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank k (H1 (Thompson.thompsonRep 2 P)) = 0)
    (A : LiftedActors 2 P) (hin : A.D ≤ (J 2 P).map MulAut.conj)
    (χ : J 2 P →* Multiplicative k) (inv : ∀ g j, χ (MulAut.conjNormal g j) = χ j) :
    ∀ j : J 2 P, j.val ∈ T 2 P → χ j = 1 := by
  obtain ⟨β,hβ,_,hjoin,he⟩ := realize_character hP hnc hU hH χ inv
  obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := P) 2
  have hm := (RegularTransfer.maximum_product hP cap hnc hU hH A E hE).1
  have hc : A.D ⊔ E.map MulAut.conj ≤ (J 2 P).map MulAut.conj := sup_le hin (map_mono (Thompson.maximum_le hE))
  have hβin : β ∈ A.D ⊔ E.map MulAut.conj := by
    apply mem_maximum_of_commuting hm hβ
    intro a ha
    obtain ⟨j,hj,rfl⟩ := hc ha
    exact commutes_inner_of_central β j (hjoin j hj)
  obtain ⟨s,hs,hsβ⟩ := hc hβin
  intro j hj
  apply (he j).mp
  rw [← hsβ]
  exact mul_inv_eq_iff_eq_mul.mpr (hj.2.1 s hs).symm.eq

private theorem inner_index (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank k (H1 (Thompson.thompsonRep 2 P)) = 0)
    (A : LiftedActors 2 P) {F : Subgroup P} (hF : F ∈ MaximumElementaryAt 2 P) :
    ((F.map MulAut.conj).subgroupOf (A.D ⊔ F.map MulAut.conj)).index = 2 := by
  let I := F.map MulAut.conj
  let H := A.D ⊔ I
  let I' := I.subgroupOf H
  have hker := card_innerImage_times_kernel F
  rw [Nat.card_congr (centerPartEquiv F hF),hU] at hker
  have hsize := (RegularTransfer.maximum_product hP cap hnc hU hH A F hF).2
  have hh := I'.index_mul_card
  rw [Nat.card_congr (subgroupOfEquivOfLe (show I ≤ H from le_sup_right)).toEquiv] at hh
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := I))
  exact hh.trans (hsize.trans (hker.symm.trans (Nat.mul_comm _ _)))

theorem inner_at_collision (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank k (H1 (Thompson.thompsonRep 2 P)) = 0)
    (A : LiftedActors 2 P) {E F : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P)
    (hF : F ∈ MaximumElementaryAt 2 P) (hne : E ≠ F)
    (heq : A.D ⊔ E.map MulAut.conj = A.D ⊔ F.map MulAut.conj) : A.D ≤ (J 2 P).map MulAut.conj := by
  let I := F.map MulAut.conj
  let H := A.D ⊔ I
  let I' := I.subgroupOf H
  have hi : I'.index = 2 := inner_index hP cap hnc hU hH A hF
  have hEF : ¬ E ≤ F := fun h => hne (eq_of_le_of_card_ge h (hE.2 F hF.1))
  obtain ⟨x,hx,hout⟩ := not_le_iff_exists_mem_notMem.mp hEF
  have ha : MulAut.conj x ∈ H := by
    change MulAut.conj x ∈ A.D ⊔ F.map MulAut.conj
    rw [← heq]
    exact mem_sup_right (mem_map_of_mem _ hx)
  let a : H := ⟨MulAut.conj x,ha⟩
  have haI : a ∉ I' := by
    rintro ⟨y,hy,hyx⟩
    apply hout
    apply mem_maximum_of_commuting hF (hE.1.1 _ hx)
    intro j hj
    apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj x j = j
    rw [show MulAut.conj x = MulAut.conj y from hyx.symm]
    exact mul_inv_eq_iff_eq_mul.mpr (hF.1.2 y hy j hj)
  let Z := (J 2 P).map MulAut.conj
  have hIZ : I ≤ Z := map_mono (Thompson.maximum_le hF)
  have hxZ : a.val ∈ Z := mem_map_of_mem _ (Thompson.maximum_le hE hx)
  intro b hb
  let b' : H := ⟨b,mem_sup_left hb⟩
  by_cases hbI : b' ∈ I'
  · exact hIZ hbI
  · have hm : a⁻¹*b' ∈ I' := (Subgroup.mul_mem_iff_of_index_two hi).mpr
      (iff_of_false (fun h => haI (I'.inv_mem_iff.mp h)) hbI)
    have he := Z.mul_mem hxZ (hIZ (show a.val⁻¹*b ∈ I from hm))
    simpa only [mul_inv_cancel_left] using! he

abbrev invariantCharacters (P : Type) [Group P] :=
  {χ : J 2 P →* Multiplicative k // ∀ g j, χ (MulAut.conjNormal g j) = χ j}

instance : Finite (invariantCharacters P) := by
  letI : Finite (J 2 P →* Multiplicative k) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact Subtype.finite

omit [Finite P] in
private theorem comparison_displacement (a b : MulAut P) (e : P) (hab : a*MulAut.conj e = b)
    (N : Subgroup P) (hfix : ∀ t ∈ N, a t = t) (g : P)
    (ha : a g*g⁻¹ ∈ N) (hb : b g*g⁻¹ ∈ N) : ⁅e,g⁆ ∈ N := by
  let t := (b g*g⁻¹)*(a g*g⁻¹)⁻¹
  have hT : t ∈ N := N.mul_mem hb (N.inv_mem ha)
  have eqv : MulAut.conj e g = t*g := by
    apply a.injective
    have h1 : a (MulAut.conj e g) = b g := congrArg (fun v : MulAut P => v g) hab
    rw [h1,map_mul,hfix t hT]
    dsimp [t]
    group
  have hc : ⁅e,g⁆ = t := by
    change MulAut.conj e g * g⁻¹ = t
    rw [eqv,mul_assoc,mul_inv_cancel,mul_one]
  exact hc ▸ hT

private theorem value_eq_of_ker {u v : Multiplicative k} (h : u = 1 ↔ v = 1) : u = v := by
  by_cases hu : u=1
  · exact hu.trans (h.mp hu).symm
  · have hv : v ≠ 1 := fun he => hu (h.mpr he)
    obtain ⟨w,_,hw⟩ := (Nat.card_eq_two_iff' (1 : Multiplicative k)).mp (Nat.card_zmod 2)
    exact (hw u hu).trans (hw v hv).symm

theorem invariant_characters_le_two_of_inner (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank k (H1 (Thompson.thompsonRep 2 P)) = 0)
    (A : LiftedActors 2 P) (hin : A.D ≤ (J 2 P).map MulAut.conj) :
    Nat.card (invariantCharacters P) ≤ 2 := by
  classical
  choose β hβ ht hu hker using fun χ : invariantCharacters P => realize_character hP hnc hU hH χ.val χ.property
  obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := P) 2
  let H := A.D ⊔ E.map MulAut.conj
  let I := (E.map MulAut.conj).subgroupOf H
  have hidx : I.index=2 := inner_index hP cap hnc hU hH A hE
  letI : I.Normal := I.normal_of_index_eq_two hidx
  have hinner : H ≤ (J 2 P).map MulAut.conj := sup_le hin (map_mono (Thompson.maximum_le hE))
  have hm := (RegularTransfer.maximum_product hP cap hnc hU hH A E hE).1
  have hinH (χ : invariantCharacters P) : β χ ∈ H := by
    apply mem_maximum_of_commuting hm (hβ χ)
    intro s hs
    obtain ⟨j,hj,rfl⟩ := hinner hs
    exact commutes_inner_of_central _ _ (hu χ j hj)
  let f (χ : invariantCharacters P) := QuotientGroup.mk' I (⟨β χ,hinH χ⟩ : H)
  have hf : Function.Injective f := by
    intro χ ψ he
    have hab : (⟨β χ,hinH χ⟩ : H)⁻¹ * ⟨β ψ,hinH ψ⟩ ∈ I := QuotientGroup.eq.mp he
    obtain ⟨e,heE,heq⟩ : (β χ)⁻¹ * β ψ ∈ E.map MulAut.conj := hab
    have hcmp : β χ * MulAut.conj e = β ψ := by rw [heq,mul_inv_cancel_left]
    have hfix (t : P) (ht' : t ∈ T 2 P) : β χ t = t := by
      obtain ⟨s,hs,heβ⟩ := hinner (hinH χ)
      rw [← heβ]
      exact mul_inv_eq_iff_eq_mul.mpr (ht'.2.1 s hs).symm.eq
    have huT : U 2 P ≤ T 2 P := fun x hx =>
      ⟨Thompson.centralRoots_le_thompson hx,fun j _ => hx.2.1 j (mem_top _),hx.2.2⟩
    have root := RegularTrace.regular_involution_mem hP cap hnc hU hH e (Thompson.maximum_le hE heE)
      (hE.1.1 _ heE)
      (fun g => comparison_displacement _ _ _ hcmp _ hfix g (ht χ g) (ht ψ g))
      (fun j hj => comparison_displacement _ _ _ hcmp _ (fun u h => hfix u (huT h))
        j (hu χ j hj) (hu ψ j hj))
    apply Subtype.ext
    apply MonoidHom.ext
    intro j
    apply value_eq_of_ker
    rw [← hker χ j,← hker ψ j]
    have hsame := congrArg (fun v : MulAut P => v j.val) hcmp
    change β χ (e*j.val*e⁻¹) = β ψ j.val at hsame
    rw [mul_inv_eq_iff_eq_mul.mpr (root.2.1 j j.property).eq] at hsame
    rw [hsame]
  have hc := Nat.card_le_card_of_injective f hf
  exact hc.trans_eq (I.index_eq_card.symm.trans hidx)

theorem characters_at_collision (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank k (H1 (Thompson.thompsonRep 2 P)) = 0)
    (A : LiftedActors 2 P) {E F : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P)
    (hF : F ∈ MaximumElementaryAt 2 P) (hne : E ≠ F)
    (heq : A.D ⊔ E.map MulAut.conj = A.D ⊔ F.map MulAut.conj) :
    Nat.card (invariantCharacters P) = 2 ∧
      ∀ χ : invariantCharacters P, ∀ j : J 2 P, j.val ∈ T 2 P → χ.val j = 1 := by
  have hin := inner_at_collision hP cap hnc hU hH A hE hF hne heq
  have hmany : ¬ Subsingleton (MaximumElementaryAt 2 P) := fun hs =>
    hne (congrArg Subtype.val (hs.elim (⟨E,hE⟩ : MaximumElementaryAt 2 P) ⟨F,hF⟩))
  obtain ⟨χ,hs,hi,_⟩ := LiftedCharacter.exists_character hP hmany
  let a : invariantCharacters P := ⟨χ,hi⟩
  let b : invariantCharacters P := ⟨1,fun _ _ => rfl⟩
  have hn : a ≠ b := by
    obtain ⟨v,hv⟩ := exists_ne (1 : Multiplicative k)
    obtain ⟨j,he⟩ := hs v
    exact fun h => hv (he.symm.trans (congrArg (fun c : invariantCharacters P => c.val j) h))
  letI : Nontrivial (invariantCharacters P) := ⟨⟨a,b,hn⟩⟩
  exact ⟨le_antisymm (invariant_characters_le_two_of_inner hP cap hnc hU hH A hin) Finite.one_lt_card,
    fun c => kills_coefficients_of_inner hP cap hnc hU hH A hin c.val c.property⟩

end MannTwo.CollisionCharacters
end

namespace MannTwo.DetectedTrace
open Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles
open MannPeriodic MannPeriodic.TwoMovingLine MannPeriodic.TwoFixedLine
open MannTwo.TraceGeometry MannTwo.MovingMaximum MannTwo.MixedTrace
open Module groupCohomology
variable {P : Type} [Group P] [Finite P]

def Moves (P : Type) [Group P] : Prop :=
  ∃ T : MaximumElementaryAt 2 P,
    ∃ x ∈ T.val, ∃ b : elementaryCenter (frattini P) 2, ¬ Commute x (b : P)

theorem moving_inputs (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (hMove : Moves P) :
    (∀ E ∈ MaximumElementaryAt 2 P, ¬ E ≤ frattini P → ¬ elementaryCenter (frattini P) 2 ≤ E) ∧
      Nat.card (crossedH1 (quotientAction (frattini P) 2)) =
        Nat.card (elementaryCenter (⊤ : Subgroup P) 2) := by
  obtain ⟨T, x, hx, b, hm⟩ := hMove
  let X := frattini P
  let π := QuotientGroup.mk' X
  let L := T.val.map π
  have hbad : ∃ y ∈ T.val, ∃ b : elementaryCenter (frattini P) 2, ¬ Commute y (b : P) :=
    ⟨x,hx,b,hm⟩
  have hfour := frattini_quotient_card_four hP hSoc cap T hbad
  have hout : ¬ T.val ≤ X := fun h => hm ((b.property.2.1 x (h hx)).symm)
  have hnc : ¬ elementaryCenter (frattini P) 2 ≤ center P :=
    fun h => hm (mem_center_iff.mp (h b.property) x)
  constructor
  · intro E hE hEO hB
    have hsame := TwoInvolutions.common_nonzero_frattini_image hfour.le hnc
      T.property.1.1 hE.1.1 hout hEO
    have membership : π x ∈ E.map π := hsame ▸ mem_map_of_mem π hx
    obtain ⟨y, hy, hyx⟩ := membership
    have hdiff : y⁻¹ * x ∈ X := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (y⁻¹ * x) = 1
      rw [map_mul, map_inv, hyx, inv_mul_cancel]
    apply hm
    have hc : Commute y (b : P) := hE.1.2 y hy b.val (hB b.property)
    simpa only [mul_inv_cancel_left] using! hc.mul_left ((b.property.2.1 _ hdiff).symm)
  · have hne : L ≠ ⊥ := by
      intro h
      exact hout (by simpa only [π, QuotientGroup.ker_mk'] using! (map_eq_bot_iff T.val).mp h)
    have hdiv := FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hSoc cap T.val T.property
    have hcard : Nat.card L = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left
      ((Subgroup.one_lt_card_iff_ne_bot L).mpr hne).ne'
    have htop : L ≠ ⊤ := by
      intro he
      rw [he, Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup (P ⧸ X)) ≃* _).toEquiv] at hcard
      exact (by decide : (2 : ℕ) ≠ 4) (hcard.symm.trans hfour)
    obtain ⟨V,hV,e,hline⟩ := LineCoordinates.exists_frattini_line_coordinates hP L hcard htop
    letI : Nontrivial V := hV
    have hd := (moving_line_coordinates hP hSoc cap T e hline hbad).2
    let A := relativeRepresentation X 2
    change finrank (ZMod 2) (H1 (MannOdd.Restriction.restrictRep e.toMonoidHom A)) =
      finrank (ZMod 2) (MannOdd.Restriction.restrictRep e.toMonoidHom A).ρ.invariants at hd
    rw [RepReindex.restrictEquiv_H1_finrank, RepReindex.restrictEquiv_fixed_finrank] at hd
    rw [card_crossedH1_eq_card_relativeH1, ← card_relative_invariants_eq_card_elementaryCenter X 2 hSoc]
    change Nat.card (H1 A) = Nat.card A.ρ.invariants
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := H1 A),
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := A.ρ.invariants), hd]

theorem moving_maxima_and_cover (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (hMove : Moves P) (E : Subgroup P) (hE : E ∈ MaximumElementaryAt 2 P) :
    movingProduct 2 (frattini P) E ∈ MaximumElementaryAt 2 (MulAut P) ∧
      ∃ F ∈ MaximumElementaryAt 2 (MulAut P), E.map MulAut.conj ≤ F := by
  obtain ⟨moves, hH1⟩ := moving_inputs hP hSoc cap hMove
  exact moving_transfers hP hSoc cap moves hH1 E hE

def ThompsonEquality (P : Type) [Group P] : Prop :=
  finrank (ZMod 2) (H1 (Thompson.thompsonRep 2 P)) =
    finrank (ZMod 2) (Thompson.thompsonRep 2 P).ρ.invariants

private def actorProduct (moving : Bool) (D : Subgroup (MulAut P)) (E : Subgroup P) :
    Subgroup (MulAut P) :=
  D ⊔ (if moving then E ⊓ frattini P else E).map MulAut.conj

private theorem detected_edge (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (kind : Nonempty (FixedLine 2 P) ∨ Moves P ∨ FrattiniTransfer 2 P) :
    ∃ m D, (∀ E ∈ MaximumElementaryAt 2 P, actorProduct m D E ∈ MaximumElementaryAt 2 (MulAut P)) ∧
      ∀ E F K : Subgroup P, E ∈ MaximumElementaryAt 2 P → F ∈ MaximumElementaryAt 2 P →
        K ⊔ (E ⊓ frattini P) = E → K ⊔ (F ⊓ frattini P) = F →
        actorProduct m D E = actorProduct m D F → E = F := by
  rcases kind with line | moves | hco
  · obtain ⟨line⟩ := line
    refine ⟨false, LineDetection.shearSubgroup hSoc, fun E hE =>
      shear_product_maximum hSoc hP cap line E hE, ?_⟩
    intro E F K hE hF hgenE hgenF he
    apply eq_of_le_of_card_ge _ (hE.2 _ hF.1)
    rw [← hgenE]
    apply sup_le (le_sup_left.trans hgenF.le)
    intro x hx
    apply fixed_line_matching hSoc hP cap line F hF hx.2 (hE.1.1 x hx.1)
    change MulAut.conj x ∈ actorProduct false (LineDetection.shearSubgroup hSoc) F
    rw [← he]
    exact mem_sup_right (mem_map_of_mem _ hx.1)
  · refine ⟨true, relativeGroup (frattini P) 2, fun E hE =>
      (moving_maxima_and_cover hP hSoc cap moves E hE).1, ?_⟩
    exact fun E F K hE hF hgenE hgenF => movingProduct_injective_on_family (frattini P)
      hE hF (le_sup_left.trans hgenE.le) (le_sup_left.trans hgenF.le) hgenE hgenF
  · obtain ⟨D,σ,hσ,hstep⟩ := hco
    refine ⟨false, D, ?_, ?_⟩
    · intro E hE
      change D ⊔ E.map MulAut.conj ∈ MaximumElementaryAt 2 (MulAut P)
      rw [← hstep ⟨E,hE⟩]
      exact (σ ⟨E,hE⟩).property
    · intro E F K hE hF _ _ he
      have h : σ ⟨E,hE⟩ = σ ⟨F,hF⟩ := Subtype.ext
        ((hstep ⟨E,hE⟩).trans (he.trans (hstep ⟨F,hF⟩).symm))
      exact congrArg Subtype.val (hσ h)

theorem at_most_one_maximum_of_transfer [Finite ι] (C : MannPeriodic.Cycle.{u,0} ι)
    (hP : ∀ i, IsPGroup 2 (C.Phase i))
    (hSoc : ∀ i, elementaryCenter (⊤ : Subgroup (C.Phase i)) 2 ≤ frattini (C.Phase i))
    (cap : ∀ i, RankCap 2 (C.Phase i))
    (kind : ∀ i, Nonempty (FixedLine 2 (C.Phase i)) ∨ Moves (C.Phase i) ∨ FrattiniTransfer 2 (C.Phase i))
    (zero : ∀ i, C.stablePhase i = ⊥)
    (i : ι) {E F : Subgroup (C.Phase i)}
    (hE : E ∈ MaximumElementaryAt 2 (C.Phase i)) (hF : F ∈ MaximumElementaryAt 2 (C.Phase i))
    (family : (E ≤ frattini (C.Phase i) ∧ F ≤ frattini (C.Phase i)) ∨
      ∃ w ∈ E, w ∈ F ∧ w ∉ frattini (C.Phase i)) : E = F := by
  classical
  choose m D preserve reflects using fun j => detected_edge (hP (C.prev j))
    (hSoc (C.prev j)) (cap (C.prev j)) (kind (C.prev j))
  let H (j : ι) := (D j).map (C.mark j).symm.toMonoidHom
  have pull (j : ι) (T : Subgroup (C.Phase (C.prev j))) :
      H j ⊔ (if m j then T ⊓ frattini (C.Phase (C.prev j)) else T).map (C.edge j) =
      (actorProduct (m j) (D j) T).map (C.mark j).symm.toMonoidHom := by
    unfold actorProduct
    rw [Subgroup.map_sup, Subgroup.map_map]
    rfl
  have localPreserve (j : ι) (T : Subgroup (C.Phase (C.prev j)))
      (hT : T ∈ MaximumElementaryAt 2 (C.Phase (C.prev j))) :=
    maximum_map (C.mark j).symm (preserve j T hT)
  have result {K : Subgroup (C.Phase i)}
      (hKE : K ⊔ (E ⊓ frattini (C.Phase i)) = E) (hKF : K ⊔ (F ⊓ frattini (C.Phase i)) = F) :
      E = F := by
    apply uniqueness_at_phase C m H hP _ _ zero i hE hF hKE hKF
    · intro j T hT
      rw [pull]
      exact localPreserve j T hT
    · intro j A B K hA hB hgenA hgenB he
      rw [pull, pull] at he
      exact reflects j A B K hA hB hgenA hgenB
        (Subgroup.map_injective (C.mark j).symm.injective he)
  rcases family with ⟨hEI,hFI⟩ | ⟨w,hwE,hwF,hwout⟩
  · exact result (K := ⊥) (by simp [inf_eq_left.mpr hEI]) (by simp [inf_eq_left.mpr hFI])
  · have hsize (T : Subgroup (C.Phase i)) (hT : T ∈ MaximumElementaryAt 2 (C.Phase i)) :=
      Nat.le_of_dvd (by decide : 0 < 2)
        (FrattiniImage.card_frattini_image_dvd_prime_of_socle_le (hP i) (hSoc i) (cap i) T hT)
    exact result (generates_over_index_two_image _ _ w hwE hwout (hsize E hE))
      (generates_over_index_two_image _ _ w hwF hwout (hsize F hF))

end MannTwo.DetectedTrace

namespace MannTwo.PhaseTrace
open Module groupCohomology Subgroup MannOdd MannOdd.Transport MannOdd.StrictTransport
open MannOdd.RelativeCocycles MannPeriodic MannPeriodic.Residual MannPeriodic.TwoFixedLine
open MannTwo.TraceGeometry MannTwo.MixedTrace MannTwo.DetectedTrace
variable {P : Type} [Group P] [Finite P]

def RegularPhase (P : Type) [Group P] : Prop :=
  (¬ Subsingleton (MaximumElementaryAt 2 P)) ∧ (¬ IsCyclic (P ⧸ J 2 P)) ∧
    Nat.card (U 2 P) = 2 ∧ finrank (ZMod 2) (H1 (Thompson.thompsonRep 2 P)) = 0

private def product (m : Bool) (D : Subgroup (MulAut P)) (E : Subgroup P) :=
  D ⊔ (if m then E ⊓ frattini P else E).map MulAut.conj

private theorem local_edge (hP : IsPGroup 2 P) (hSoc : U 2 P ≤ frattini P) (cap : RankCap 2 P)
    (kind : Nonempty (FixedLine 2 P) ∨ Moves P ∨ ThompsonEquality P ∨ RegularPhase P) :
    ∃ m D,
      (∀ E ∈ MaximumElementaryAt 2 P, product m D E ∈ MaximumElementaryAt 2 (MulAut P)) ∧
      (∀ E ∈ MaximumElementaryAt 2 P, ∃ F ∈ MaximumElementaryAt 2 (MulAut P), E.map MulAut.conj ≤ F) ∧
      ∀ E F K : Subgroup P, E ∈ MaximumElementaryAt 2 P → F ∈ MaximumElementaryAt 2 P →
        K ⊔ (E ⊓ frattini P) = E → K ⊔ (F ⊓ frattini P) = F →
        ∀ x ∈ E ⊓ traceSubgroup (J 2 P), MulAut.conj x ∈ product m D F → x ∈ F := by
  rcases kind with hline | moves | eqn | ⟨hmany,hnc,hU,hH⟩
  · obtain ⟨line⟩ := hline
    let D := LineDetection.shearSubgroup hSoc
    have hp := shear_product_maximum hSoc hP cap line
    exact ⟨false,D,hp,fun E hE => ⟨_,hp E hE,le_sup_right⟩,
      fun _ F _ hE hF _ _ x hx h => fixed_line_matching hSoc hP cap line F hF
        (traceSubgroup_le_frattini hP _ hx.2) (hE.1.1 _ hx.1) h⟩
  · have hp := moving_maxima_and_cover hP hSoc cap moves
    exact ⟨true,relativeGroup (frattini P) 2, fun E hE => (hp E hE).1,
      fun E hE => (hp E hE).2, fun E F K hE hF hgenE hgenF x hx h =>
        mem_of_inner_mem_movingProduct (frattini P) hE.1 hF (le_sup_left.trans hgenE.le)
          (le_sup_left.trans hgenF.le) hgenF ⟨hx.1,traceSubgroup_le_frattini hP _ hx.2⟩ h⟩
  · let D := relativeGroup (J 2 P) 2
    have hp (E : Subgroup P) (hE : E ∈ MaximumElementaryAt 2 P) :
        D ⊔ E.map MulAut.conj ∈ MaximumElementaryAt 2 (MulAut P) := by
      have h := EqualCohomology.relative_product_witness (J 2 P) ⟨E,hE⟩ (Thompson.maximum_le hE) eqn.ge
      exact ⟨h.1,fun K hK => (cap E hE K hK).trans h.2⟩
    refine ⟨false,D,hp,fun E hE => ⟨_,hp E hE,le_sup_right⟩,?_⟩
    intro E F K hE hF _ _ x hx h
    have hg : (⊥ : Subgroup P) ⊔ (F ⊓ J 2 P) = F := by simp [inf_eq_left.mpr (Thompson.maximum_le hF)]
    apply mem_of_inner_mem_movingProduct (J 2 P) hE.1 hF (K := ⊥) bot_le bot_le hg
      ⟨hx.1,Thompson.maximum_le hE hx.1⟩
    simpa [movingProduct,product,D,inf_eq_left.mpr (Thompson.maximum_le hF)] using! h
  · obtain ⟨A⟩ := RegularTransfer.exists_actor hP cap hmany hnc hU hH
    have hp := RegularTransfer.maximum_product hP cap hnc hU hH A
    exact ⟨false,A.D,fun E hE => (hp E hE).1,fun E hE => ⟨_,(hp E hE).1,le_sup_right⟩,
      fun _ _ _ hE hF _ _ _ hx h => RegularTransfer.trace_matching hP cap hnc hU hH A hE hF hx h⟩

universe u
variable {ι : Type u}

theorem common_trace [Finite ι] (C : MannPeriodic.Cycle.{u,0} ι)
    (hP : ∀ i, IsPGroup 2 (C.Phase i)) (hSoc : ∀ i, U 2 (C.Phase i) ≤ frattini (C.Phase i))
    (cap : ∀ i, RankCap 2 (C.Phase i))
    (kind : ∀ i, Nonempty (FixedLine 2 (C.Phase i)) ∨ Moves (C.Phase i) ∨
      ThompsonEquality (C.Phase i) ∨ RegularPhase (C.Phase i))
    (zero : ∀ i, C.stablePhase i = ⊥)
    (i : ι) {E F K : Subgroup (C.Phase i)}
    (hE : E ∈ MaximumElementaryAt 2 (C.Phase i)) (hF : F ∈ MaximumElementaryAt 2 (C.Phase i))
    (hgE : K ⊔ (E ⊓ frattini (C.Phase i)) = E) (hgF : K ⊔ (F ⊓ frattini (C.Phase i)) = F) :
    E ⊓ traceSubgroup (J 2 (C.Phase i)) = F ⊓ traceSubgroup (J 2 (C.Phase i)) := by
  classical
  choose m D hp hc hm using fun j => local_edge (hP (C.prev j)) (hSoc (C.prev j)) (cap (C.prev j)) (kind (C.prev j))
  let H (j : ι) := (D j).map (C.mark j).symm.toMonoidHom
  let I (j : ι) := traceSubgroup (J 2 (C.Phase j))
  have pull (j : ι) (S : Subgroup (C.Phase (C.prev j))) :
      H j ⊔ (if m j then S ⊓ frattini (C.Phase (C.prev j)) else S).map (C.edge j) =
      (product (m j) (D j) S).map (C.mark j).symm.toMonoidHom := by
    unfold product
    rw [Subgroup.map_sup,Subgroup.map_map]
    rfl
  have forward (j : ι) : (I (C.prev j)).map (C.edge j) ≤ I j := by
    apply map_traceSubgroup_le (hP (C.prev j)) (hP j)
    apply map_thompson_le_of_cover
    intro E hE
    obtain ⟨F,hF,hcover⟩ := hc j E hE
    refine ⟨F.map (C.mark j).symm.toMonoidHom, maximum_map _ hF, ?_⟩
    exact (show E.map (C.edge j) = (E.map MulAut.conj).map (C.mark j).symm.toMonoidHom by
      rw [Subgroup.map_map]; rfl) ▸ map_mono hcover
  apply trace_constant_at_phase C m H I hP _ _ zero i hE hF hgE hgF
  · intro j S hS
    rw [pull]
    exact maximum_map _ (hp j S hS)
  · intro j A B K hA hB hgA hgB he
    rw [pull,pull] at he
    have one {X Y : Subgroup (C.Phase (C.prev j))}
        (hX : X ∈ MaximumElementaryAt 2 (C.Phase (C.prev j)))
        (hY : Y ∈ MaximumElementaryAt 2 (C.Phase (C.prev j)))
        (hx : K ⊔ (X ⊓ frattini (C.Phase (C.prev j))) = X)
        (hy : K ⊔ (Y ⊓ frattini (C.Phase (C.prev j))) = Y)
        (hh : (product (m j) (D j) X).map (C.mark j).symm.toMonoidHom ⊓ I j ≤
          (product (m j) (D j) Y).map (C.mark j).symm.toMonoidHom ⊓ I j) :
        X ⊓ I (C.prev j) ≤ Y ⊓ I (C.prev j) := by
      intro x hxI
      have hcf : MulAut.conj x ∈ product (m j) (D j) X := by
        apply mem_sup_right
        apply mem_map_of_mem
        split
        · exact ⟨hxI.1,traceSubgroup_le_frattini (hP _) _ hxI.2⟩
        · exact hxI.1
      obtain ⟨⟨a,ha,heqa⟩,_⟩ := hh (show C.edge j x ∈
        (product (m j) (D j) X).map (C.mark j).symm.toMonoidHom ⊓ I j from
          ⟨mem_map_of_mem _ hcf, forward j (mem_map_of_mem _ hxI.2)⟩)
      have heqa' : a = MulAut.conj x := (C.mark j).symm.injective heqa
      exact ⟨hm j X Y K hX hY hx hy x hxI (heqa' ▸ ha),hxI.2⟩
    exact le_antisymm (one hA hB hgA hgB he.le) (one hB hA hgB hgA he.ge)

theorem inside_trace [Finite ι] (C : MannPeriodic.Cycle.{u,0} ι)
    (hP : ∀ i, IsPGroup 2 (C.Phase i)) (hSoc : ∀ i, U 2 (C.Phase i) ≤ frattini (C.Phase i))
    (cap : ∀ i, RankCap 2 (C.Phase i))
    (kind : ∀ i, Nonempty (FixedLine 2 (C.Phase i)) ∨ Moves (C.Phase i) ∨
      ThompsonEquality (C.Phase i) ∨ RegularPhase (C.Phase i))
    (zero : ∀ i, C.stablePhase i = ⊥) (i : ι)
    (inside : J 2 (C.Phase i) ≤ frattini (C.Phase i))
    {E : Subgroup (C.Phase i)} (hE : E ∈ MaximumElementaryAt 2 (C.Phase i)) :
    E ⊓ traceSubgroup (J 2 (C.Phase i)) = T 2 (C.Phase i) ⊓ traceSubgroup (J 2 (C.Phase i)) := by
  have gen (F : Subgroup (C.Phase i)) (hF : F ∈ MaximumElementaryAt 2 (C.Phase i)) :
      (⊥ : Subgroup _) ⊔ (F ⊓ frattini (C.Phase i)) = F := by
    simp [inf_eq_left.mpr ((Thompson.maximum_le hF).trans inside)]
  apply le_antisymm _ (inf_le_inf_right _ (elementaryCenter_le_maximum hE (Thompson.maximum_le hE)))
  intro x hx
  refine ⟨?_,hx.2⟩
  change x ∈ elementaryCenter (Thompson.thompson 2 (C.Phase i)) 2
  rw [← Thompson.intersection_eq_elementaryCenter]
  apply Subgroup.mem_sInf.mpr
  intro F hF
  exact (show x ∈ F ⊓ traceSubgroup (J 2 (C.Phase i)) from
    common_trace C hP hSoc cap kind zero i hE hF (gen E hE) (gen F hF) ▸ hx).1

end MannTwo.PhaseTrace

import FiniteAutomorphismCycles.Dihedral

/-! A nontrivial stable phase forces the dihedral case. -/

open scoped IsMulCommutative

namespace MannPeriodic.TwoCyclicIntertwiners
open Module LinearMap
variable {V U : Type*} [AddCommGroup V] [AddCommGroup U]
  [Module (ZMod 2) V] [Module (ZMod 2) U]

private theorem two_le_ker_sq [FiniteDimensional (ZMod 2) V]
    (D : End (ZMod 2) V) (hnil : IsNilpotent D) (hd : 2 ≤ finrank (ZMod 2) V) :
    2 ≤ finrank (ZMod 2) (ker (D ^ 2)) := by
  have stable (k : ℕ) (he : ker (D ^ k) = ker (D ^ k.succ)) : ker (D ^ k) = ⊤ := by
    obtain ⟨n,hn⟩ := hnil
    simpa [pow_add,hn] using! End.ker_pow_constant he n
  have pos : 0 < finrank (ZMod 2) (ker D) := by
    by_contra! hz
    have h0 : ker D = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    have p0 : ker (D ^ 0) = ⊥ := by
      rw [pow_zero]
      exact ker_id
    have he : ker (D ^ 0) = ker (D ^ 1) := by rw [p0,pow_one,h0]
    have bot_top := p0.symm.trans (stable 0 he)
    haveI := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega : 0 < finrank (ZMod 2) V)
    exact bot_ne_top bot_top
  by_contra! hsmall
  have hle : ker D ≤ ker (D ^ 2) := by
    rw [pow_two,End.mul_eq_comp]
    exact ker_le_ker_comp D D
  have eq : ker (D ^ 1) = ker (D ^ (1 : ℕ).succ) := by
    rw [pow_one]
    change ker D = ker (D ^ 2)
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  have htop : ker (D ^ 2) = ⊤ := eq.symm.trans (stable 1 eq)
  rw [htop,finrank_top] at hsmall
  omega

theorem exists_intertwiner_subspace [FiniteDimensional (ZMod 2) V]
    [FiniteDimensional (ZMod 2) U] (A : End (ZMod 2) V) (T : End (ZMod 2) U)
    (n : ℕ) (hA : A ^ 2 ^ n = 1) (hT : T ^ 2 ^ n = 1)
    (hV : 2 ≤ finrank (ZMod 2) V) (hU : 2 ≤ finrank (ZMod 2) U) :
    ∃ F : Submodule (ZMod 2) (V →ₗ[ZMod 2] U), 2 ≤ finrank (ZMod 2) F ∧
      ∀ f ∈ F, ∀ v, T (f v) = f (A v) := by
  let X := A - 1
  let Y := T - 1
  let S := range (X ^ 2)
  let B := ker (Y ^ 2)
  let W := V ⧸ S
  have hdX := two_le_ker_sq X ⟨_,MannOdd.CyclicOuterNorm.displacement_nilpotent 2 A n hA⟩ hV
  have hdB := two_le_ker_sq Y ⟨_,MannOdd.CyclicOuterNorm.displacement_nilpotent 2 T n hT⟩ hU
  have hdW : 2 ≤ finrank (ZMod 2) W := by
    have a := (X ^ 2).finrank_range_add_finrank_ker
    have b := S.finrank_quotient_add_finrank
    change finrank (ZMod 2) W + finrank (ZMod 2) (range (X ^ 2)) = _ at b
    omega
  let X' : End (ZMod 2) W := S.mapQ S X (by
    rintro _ ⟨w,rfl⟩
    exact ⟨X w,rfl⟩)
  let Y' : End (ZMod 2) B := Y.restrict (by
    intro b hb
    change Y (Y b) = 0 at hb
    change Y (Y (Y b)) = 0
    rw [hb,map_zero])
  have sqX (v : W) : X' (X' v) = 0 := by
    obtain ⟨w,rfl⟩ := S.mkQ_surjective v
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨w,rfl⟩
  have sqY (b : B) : Y' (Y' b) = 0 := Subtype.ext b.property
  let δ : End (ZMod 2) (W →ₗ[ZMod 2] B) := {
    toFun := fun f => Y'.comp f + f.comp X'
    map_add' := by intro f g; ext w; simp; abel
    map_smul' := by intro r f; ext w; simp [smul_add] }
  have hδ : range δ ≤ ker δ := by
    rintro _ ⟨f,rfl⟩
    apply LinearMap.ext
    intro w
    change Y' (Y' (f w) + f (X' w)) + (Y' (f (X' w)) + f (X' (X' w))) = 0
    rw [map_add,sqY,sqX,map_zero,zero_add,add_zero]
    simpa only [two_nsmul] using! ZModModule.char_nsmul_eq_zero 2 (Y' (f (X' w)))
  have four : 4 ≤ finrank (ZMod 2) (W →ₗ[ZMod 2] B) := by
    rw [finrank_linearMap]
    exact Nat.mul_le_mul hdW hdB
  have hker : 2 ≤ finrank (ZMod 2) (ker δ) := by
    have := Submodule.finrank_mono hδ
    have := δ.finrank_range_add_finrank_ker
    omega
  let lift : (W →ₗ[ZMod 2] B) →ₗ[ZMod 2] (V →ₗ[ZMod 2] U) := {
    toFun := fun f => B.subtype.comp (f.comp S.mkQ)
    map_add' := by intro f g; rfl
    map_smul' := by intro r f; rfl }
  have inj : Function.Injective lift := by
    intro f g h
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := S.mkQ_surjective w
    exact Subtype.ext (LinearMap.congr_fun h v)
  refine ⟨(ker δ).map lift,?_,?_⟩
  · exact hker.trans_eq ((ker δ).equivMapOfInjective lift inj).finrank_eq
  · rintro _ ⟨f,hf,rfl⟩ v
    have hzero := LinearMap.congr_fun (show δ f = 0 from hf) (S.mkQ v)
    have he : Y' (f (S.mkQ v)) = f (X' (S.mkQ v)) := by
      change Y' (f (S.mkQ v)) + f (X' (S.mkQ v)) = 0 at hzero
      have h2 := ZModModule.char_nsmul_eq_zero 2 (f (X' (S.mkQ v)))
      rw [two_nsmul] at h2
      exact add_right_cancel (hzero.trans h2.symm)
    have hl : Y ((lift f) v) = (lift f) (X v) := congrArg Subtype.val he
    change T ((lift f) v) - (lift f) v = (lift f) (A v - v) at hl
    rw [map_sub] at hl
    exact sub_left_inj.mp hl

end MannPeriodic.TwoCyclicIntertwiners

namespace MannPeriodic.Cycle
open Subgroup Module MannOdd MannOdd.RelativeCocycles PeriodicAutomorphismSequences.Elementary
open MannOdd.ScalarShears MannOdd.OuterQuotient
universe u
variable {ι : Type u} [Finite ι] (C : Cycle.{u,0} ι)
variable (hP : ∀ j, IsPGroup 2 (C.Phase j)) (i : ι) (hs : Nontrivial (C.stablePhase i))

include hP hs in

theorem four_le_central_order_of_cyclic_outer
    (hI : (C.edge i).range = normalClosure (C.stablePhase i : Set _))
    (hc : IsCyclic (C.Phase i ⧸ normalClosure (C.stablePhase i : Set _)))
    (hV : 2 ≤ finrank (ZMod 2) (Additive (modPAbelianization 2 (C.Phase (C.prev i)))))
    (hU : 2 ≤ finrank (ZMod 2) (Additive (pTorsion 2 (center (C.Phase (C.prev i)))))) :
    4 ≤ Nat.card (elementaryCenter (⊤ : Subgroup (C.Phase i)) 2) := by
  classical
  let P := C.Phase (C.prev i)
  let N := normalClosure (C.stablePhase i : Set (C.Phase i))
  let π := QuotientGroup.mk' N
  letI : IsCyclic (C.Phase i ⧸ N) := hc
  obtain ⟨q,hq⟩ := IsCyclic.exists_generator (α := C.Phase i ⧸ N)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N q
  have toCenter (s : C.Phase i)
      (hi : ∀ a ∈ (C.edge i).range, Commute a s) (hg : Commute g s) : s ∈ center (C.Phase i) := by
    apply mem_center_iff.mpr
    intro x
    obtain ⟨k,hk⟩ := hq (π x)
    have hk' : π (g ^ k) = π x := (map_zpow π g k).trans hk
    have hn : x * (g ^ k)⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
      change π (x * (g ^ k)⁻¹) = 1
      rw [map_mul,map_inv,hk',mul_inv_cancel])
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using
      ((hi _ (hI.ge hn)).mul_left (hg.zpow_left k)).eq
  let V := Additive (modPAbelianization 2 P)
  let Z := pTorsion 2 (center P)
  let D := Additive Z
  let a := C.mark i g
  obtain ⟨n,hn⟩ := (hP i) g
  have ha : a ^ 2 ^ n = 1 := by change C.mark i g ^ 2 ^ n = 1; rw [← map_pow,hn,map_one]
  obtain ⟨F,hF,hcomm⟩ := TwoCyclicIntertwiners.exists_intertwiner_subspace
    (headAction 2 P a) (torsionAction 2 P a) n (by rw [←map_pow,ha,map_one])
    (by rw [←map_pow,ha,map_one]) hV hU
  let j := includeTorsion 2 P
  let χ := modPProjection 2 P
  have hZ (z : Z) : j z ∈ center P := z.val.property
  have hs' := (C.nonempty_stablePhase_equiv i (C.prev i)).some.toEquiv.nontrivial_congr.mp hs
  have kill (z : Z) : χ (j z) = 1 := frattini_le_modP_ker
    (C.center_le_frattini_of_nontrivial_stablePhase hP _ hs' (hZ z))
  let φ (f : V →ₗ[ZMod 2] D) := MonoidHom.toAdditive.symm f.toAddMonoidHom
  let sh := CentralCharacters.shear j χ hZ kill
  let s (f : F) := (C.mark i).symm (sh (φ f.val))
  have orig (f : F) : C.mark i (s f) = sh (φ f.val) := (C.mark i).apply_symm_apply _
  have fixed (f : F) : Commute a (sh (φ f.val)) := by
    apply MulEquiv.ext
    intro y
    change a (j ((φ f.val) (χ y)) * y) = j ((φ f.val) (χ (a y))) * a y
    rw [map_mul]
    exact congrArg (fun t : P => t * a y)
      (congrArg j (congrArg Additive.toMul (hcomm f.val f.property (Additive.ofMul (χ y)))))
  have central (f : F) : s f ∈ center (C.Phase i) := by
    apply toCenter
    · rintro _ ⟨y,rfl⟩
      apply (C.mark i).injective
      rw [map_mul,map_mul,C.mark_edge,orig]
      have hc : sh (φ f.val) ∈ centralizer (innerAut P : Set _) :=
        (mem_centralizer_inner_iff _).mpr (fun v => by
          change j ((φ f.val) (χ v)) * v * v⁻¹ ∈ center P
          rw [mul_assoc,mul_inv_cancel,mul_one]
          exact hZ _)
      exact hc (MulAut.conj y) ⟨y,rfl⟩
    · apply (C.mark i).injective
      rw [map_mul,map_mul,orig]
      exact fixed f
  have ord (f : F) : s f ^ 2 = 1 := by
    apply (C.mark i).injective
    rw [map_pow,orig,map_one]
    exact CentralCharacters.shear_pow_eq_one j χ hZ kill 2 (fun z => Subtype.ext z.property) _
  let embed (f : F) : elementaryCenter (⊤ : Subgroup (C.Phase i)) 2 :=
    ⟨s f,mem_top _,fun x _ => (mem_center_iff.mp (central f) x).symm,ord f⟩
  have inj : Function.Injective embed := by
    intro f t e
    have es : sh (φ f.val) = sh (φ t.val) := (C.mark i).symm.injective (congrArg Subtype.val e)
    have eφ := CentralCharacters.shear_injective j χ hZ kill
      (Subtype.val_injective.comp Subtype.val_injective) (modPProjection_surjective 2 P) es
    exact Subtype.ext (LinearMap.ext fun v => congrArg Additive.ofMul
      (DFunLike.congr_fun eφ v.toMul))
  have cardF : Nat.card F = 2 ^ finrank (ZMod 2) F := by
    simpa only [Nat.card_zmod] using! Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
  have hh := Nat.card_le_card_of_injective embed inj
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hF).trans (cardF ▸ hh)

omit [Finite ι] in
private theorem card_central (j : ι) :
    Nat.card (elementaryCenter (⊤ : Subgroup (C.Phase j)) 2) =
      2 ^ finrank (ZMod 2) (Additive (elementaryCenter (⊤ : Subgroup (C.Phase j)) 2)) := by
  simpa only [Nat.card_zmod] using! Module.natCard_eq_pow_finrank (K := ZMod 2)
    (V := Additive (elementaryCenter (⊤ : Subgroup (C.Phase j)) 2))

include hP hs in

theorem two_le_head_rank_of_nontrivial_stablePhase :
    2 ≤ finrank (ZMod 2) (Additive (modPAbelianization 2 (C.Phase i))) := by
  by_contra! h
  have hh : finrank (ZMod 2) (Additive (modPAbelianization 2 (C.Phase i))) ≤ 1 := by omega
  letI := isCyclic_of_modP_finrank_le_one 2 (hP i) hh
  letI := IsCyclic.commGroup (α := C.Phase i)
  letI := hs
  obtain ⟨s,hne⟩ := exists_ne (1 : C.stablePhase i)
  obtain ⟨r,hr,hz⟩ := C.exists_stablePhase_retract i
  have hcentral : s.val ∈ center (C.Phase i) := mem_center_iff.mpr (fun x => mul_comm x s.val)
  exact hne ((hr s).symm.trans (hz ⟨_,hcentral⟩))

theorem stableTorsionKernel_le_edge_range :
    C.stableTorsionKernel hP i hs ≤ (C.edge i).range := by
  let P := C.Phase (C.prev i)
  let U := elementaryCenter (⊤ : Subgroup (C.Phase i)) 2
  let U' := elementaryCenter (⊤ : Subgroup P) 2
  by_contra hn
  obtain ⟨hI,hcyc⟩ := C.edge_range_eq_normalClosure_of_not_kernel_le hP i hs hn
  have small : finrank (ZMod 2) (Additive U) ≤ 1 := by
    by_contra! h
    exact hn (C.stableTorsionKernel_le_edge_range_of_noncyclic_or_two_le_central_rank hP i hs
      (Or.inr h))
  have hsmall : Nat.card U ≤ 2 := by
    calc
      _ = 2 ^ finrank (ZMod 2) (Additive U) := C.card_central i
      _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) small
      _ = 2 := by decide
  have hprev := C.central_order_drop_of_missed_stableTorsionKernel hP i hs hn
  haveI := hs
  letI : Nontrivial (C.Phase i) := (C.stablePhase i).subtype_injective.nontrivial
  obtain ⟨z,_,hz,ho⟩ := UniqueMaximum.exists_central_prime_order 2 (hP i)
    (⊤ : Subgroup (C.Phase i)) top_ne_bot
  have hzU : z ∈ U := ⟨mem_top _,fun w _ => (mem_center_iff.mp hz w).symm,ho ▸ pow_orderOf_eq_one z⟩
  have hU : 2 ≤ Nat.card U := ((Nat.card_zpowers z).trans ho).ge.trans
    (card_le_of_le (zpowers_le.mpr hzU))
  have hU' : 2 ≤ finrank (ZMod 2) (Additive (pTorsion 2 (center P))) := by
    by_contra! h
    have hcard := (Nat.card_congr (elementaryTopEquivTorsion P 2)).trans (rootsCard_eq_pow_finrank 2 (center P))
    have hone : 2 ^ finrank (ZMod 2) (Additive (pTorsion 2 (center P))) ≤ 2 ^ 1 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    change Nat.card U < Nat.card U' at hprev
    change Nat.card U' = _ at hcard
    rw [hcard] at hprev
    omega
  have hs' := (C.nonempty_stablePhase_equiv i (C.prev i)).some.toEquiv.nontrivial_congr.mp hs
  have hV := C.two_le_head_rank_of_nontrivial_stablePhase hP _ hs'
  have hf := C.four_le_central_order_of_cyclic_outer hP i hs hI hcyc hV hU'
  change 4 ≤ Nat.card U at hf
  omega

end MannPeriodic.Cycle

namespace MannPeriodic.ShearImage
open Subgroup MannOdd RelativeCocycles PeriodicAutomorphismSequences.Elementary
variable {P : Type} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]

abbrev implementers (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P) : Subgroup P :=
  (LineDetection.shearSubgroup hSoc).comap MulAut.conj

omit hp [Finite P] in
private theorem shear_fixes_frattini (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P)
    {a : MulAut P} (ha : a ∈ LineDetection.shearSubgroup hSoc) {x : P} (hx : x ∈ frattini P) :
    a x = x := by
  obtain ⟨f,rfl⟩ := ha
  change (f (QuotientGroup.mk' (frattini P) x) : P) * x = x
  have hx1 : QuotientGroup.mk' (frattini P) x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
  rw [hx1, map_one]
  exact one_mul _

theorem all_shears_fix_iff (hP : IsPGroup p P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P) (x : P) :
    (∀ a ∈ LineDetection.shearSubgroup hSoc, a x = x) ↔ x ∈ frattini P := by
  refine ⟨?_, fun h _ ha => shear_fixes_frattini hSoc ha h⟩
  intro hall
  by_contra hx
  have hx1 : x ≠ 1 := fun h => hx (h ▸ (frattini P).one_mem)
  letI : Nontrivial P := ⟨x,1,hx1⟩
  letI : Nontrivial (center P) := hP.center_nontrivial
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p
    (((hP.to_subgroup (center P)).card_eq_or_dvd).resolve_left Finite.one_lt_card.ne')
  let U := elementaryCenter (⊤ : Subgroup P) p
  let u : U := ⟨z, mem_top _, fun g _ => (mem_center_iff.mp z.property g).symm,
    congrArg Subtype.val (hz ▸ pow_orderOf_eq_one z)⟩
  have hu : orderOf u = p := (Subgroup.orderOf_coe u).symm.trans ((Subgroup.orderOf_coe z).trans hz)
  let B := Multiplicative (ZMod p)
  let j : B ≃* zpowers u := mulEquivOfPrimeCardEq (Nat.card_zmod p) ((Nat.card_zpowers u).trans hu)
  let t := (zpowers u).subtype.comp j.toMonoidHom
  have ht : Function.Injective t := Subtype.val_injective.comp j.injective
  obtain ⟨χ, hsur, hker⟩ := MannOdd.LineDetection.detecting_character hP (zpowers x)
    (fun h => hx (h (mem_zpowers x)))
  let f := t.comp (QuotientGroup.lift (frattini P) χ hker)
  let sh := CentralCharacters.shearHom U.subtype (QuotientGroup.mk' (frattini P))
    (fun u => mem_center_iff.mpr fun g => (u.property.2.1 g (mem_top g)).eq.symm)
    (fun u => (QuotientGroup.eq_one_iff _).mpr (hSoc u.property))
  have fix := hall (sh f) ⟨f,rfl⟩
  change (t (χ x) : P) * x = x at fix
  have h1 : t (χ x) = 1 := Subtype.ext (mul_right_cancel (fix.trans (one_mul x).symm))
  have hk : zpowers x ≤ χ.ker := zpowers_le.mpr (ht (h1.trans t.map_one.symm))
  obtain ⟨v, hv⟩ := hsur (Multiplicative.ofAdd (1 : ZMod p))
  have hbad := (show χ v.val = 1 from hk v.property)
  change χ v.val = Multiplicative.ofAdd (1 : ZMod p) at hv
  exact one_ne_zero (show (1 : ZMod p) = 0 from hv.symm.trans hbad)

theorem implementers_centralizer_eq (hP : IsPGroup p P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P)
    (hin : LineDetection.shearSubgroup hSoc ≤ (MulAut.conj : P →* MulAut P).range) :
    centralizer (implementers hSoc : Set P) = frattini P := by
  ext x
  constructor
  · intro hx
    apply (all_shears_fix_iff hP hSoc x).mp
    intro a ha
    obtain ⟨g,rfl⟩ := hin ha
    exact mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp hx g ha)
  · intro hx
    apply mem_centralizer_iff.mpr
    intro g hg
    exact mul_inv_eq_iff_eq_mul.mp (shear_fixes_frattini hSoc hg hx)

omit [Finite P] in

theorem noncyclic_image_of_centralizer {D : Subgroup P}
    (hc : centralizer (D : Set P) = frattini P) (hout : ¬ D ≤ frattini P) :
    ¬ IsCyclic (D.map (QuotientGroup.mk' (frattini P))) := by
  intro hi
  let π := QuotientGroup.mk' (frattini P)
  let f := D.subtype
  let g := (π.comp f).rangeRestrict
  have heq : (π.comp f).range = D.map π := by
    ext x
    exact ⟨fun ⟨d,h⟩ => ⟨d.val,d.property,h⟩, fun ⟨d,hd,h⟩ => ⟨⟨d,hd⟩,h⟩⟩
  letI : IsCyclic (π.comp f).range := heq.symm ▸ hi
  have hk : g.ker ≤ center D := by
    intro d hd
    have hphi : d.val ∈ frattini P := (QuotientGroup.eq_one_iff d.val).mp
      (congrArg Subtype.val (show g d = 1 from hd))
    apply mem_center_iff.mpr
    intro a
    have hcent : d.val ∈ centralizer (D : Set P) := hc.symm ▸ hphi
    exact Subtype.ext (mem_centralizer_iff.mp hcent a a.property)
  apply hout
  rw [← hc]
  intro x hx
  apply mem_centralizer_iff.mpr
  intro y hy
  exact congrArg Subtype.val ((g.isMulCommutative_of_isCyclic_of_ker_le_center hk).is_comm.comm ⟨y,hy⟩ ⟨x,hx⟩)

theorem top_of_four_head {D : Subgroup P}
    (hc : centralizer (D : Set P) = frattini P)
    (hv : Nat.card (P ⧸ frattini P) = 4) (hout : ¬ D ≤ frattini P) : D = ⊤ := by
  let π := QuotientGroup.mk' (frattini P)
  let E := D.map π
  have hd := E.card_subgroup_dvd_card
  rw [hv] at hd
  have hn := noncyclic_image_of_centralizer hc hout
  have he : Nat.card E = 4 := by
    by_contra h
    have small : Nat.card E ∣ 2 := by
      have hdiv := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card E ∣ 2^2 from hd)
      obtain ⟨k, hk, he⟩ := hdiv
      interval_cases k <;> simp_all
    exact hn (isCyclic_of_card_dvd_prime (p := 2) small)
  have htop : E = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by
    rw [Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup (P ⧸ frattini P)) ≃* _).toEquiv, hv, he])
  apply frattini_nongenerating
  rw [show frattini P = π.ker from (QuotientGroup.ker_mk' _).symm, ← Subgroup.comap_map_eq,
    show D.map π = ⊤ from htop, comap_top]

theorem card_shears_of_prime_socle (hP : IsPGroup p P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P)
    (hu : Nat.card (elementaryCenter (⊤ : Subgroup P) p) = p) :
    Nat.card (LineDetection.shearSubgroup hSoc) = Nat.card (P ⧸ frattini P) := by
  let U := elementaryCenter (⊤ : Subgroup P) p
  let H := P ⧸ frattini P
  let V := modPAbelianization p P
  let e := frattiniQuotientEquiv hP
  let sh := CentralCharacters.shearHom U.subtype (QuotientGroup.mk' (frattini P))
    (fun u => mem_center_iff.mpr fun g => (u.property.2.1 g (mem_top g)).eq.symm)
    (fun u => (QuotientGroup.eq_one_iff _).mpr (hSoc u.property))
  have hs : Function.Injective sh := CentralCharacters.shear_injective U.subtype
    (QuotientGroup.mk' (frattini P))
    (fun u => mem_center_iff.mpr fun g => (u.property.2.1 g (mem_top g)).eq.symm)
    (fun u => (QuotientGroup.eq_one_iff _).mpr (hSoc u.property)) Subtype.val_injective (QuotientGroup.mk'_surjective _)
  let equivHom : (H →* U) ≃ (V →* U) :=
    { toFun := fun f => f.comp e.symm.toMonoidHom
      invFun := fun f => f.comp e.toMonoidHom
      left_inv := fun f => MonoidHom.ext fun x => congrArg f (e.symm_apply_apply x)
      right_inv := fun f => MonoidHom.ext fun x => congrArg f (e.apply_symm_apply x) }
  let lin := (homAddEquiv V U).toEquiv.trans (AddMonoidHom.toZModLinearMapEquiv p).toEquiv
  have ku : (p : ℕ) ^ Module.finrank (ZMod p) (Additive U) = p ^ 1 := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive U)
    rw [Nat.card_zmod] at hc
    exact hc.symm.trans (hu.trans (pow_one p).symm)
  have uone : Module.finrank (ZMod p) (Additive U) = 1 := (Nat.pow_right_injective hp.out.one_lt) ku
  change Nat.card sh.range = Nat.card H
  calc
    Nat.card sh.range = Nat.card (V →* U) := (Nat.card_congr
      (MonoidHom.ofInjective (f := sh) hs).toEquiv).symm.trans (Nat.card_congr equivHom)
    _ = Nat.card (Additive V →ₗ[ZMod p] Additive U) := Nat.card_congr lin
    _ = Nat.card (Additive V) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Module.finrank_linearMap, uone, mul_one,
        ← Module.natCard_eq_pow_finrank]
    _ = Nat.card H := (Nat.card_congr e.toEquiv).symm

theorem card_eight_of_inner_shears (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P)
    (hin : LineDetection.shearSubgroup hSoc ≤ (MulAut.conj : P →* MulAut P).range)
    (hv : Nat.card (P ⧸ frattini P) = 4) (hz : Nat.card (center P) = 2)
    (hout : ¬ implementers hSoc ≤ frattini P) : Nat.card P = 8 := by
  have he : elementaryCenter (⊤ : Subgroup P) 2 = center P := by
    ext x
    constructor
    · intro h
      exact mem_center_iff.mpr fun g => (h.2.1 g (mem_top g)).symm
    · intro h
      let z : center P := ⟨x,h⟩
      refine ⟨mem_top _, fun g _ => (mem_center_iff.mp h g).symm, ?_⟩
      exact congrArg Subtype.val (show z ^ 2 = 1 from hz ▸ (pow_card_eq_one' : z ^ Nat.card (center P) = 1))
  have htop := top_of_four_head (implementers_centralizer_eq hP hSoc hin) hv hout
  have hmap := (Subgroup.map_comap_eq_self hin)
  change (implementers hSoc).map MulAut.conj = LineDetection.shearSubgroup hSoc at hmap
  rw [htop, ← MonoidHom.range_eq_map] at hmap
  have hs := card_shears_of_prime_socle hP hSoc (he.symm ▸ hz)
  have hall := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (MulAut.conj : P →* MulAut P).ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange MulAut.conj).toEquiv, hmap, hs, hv,
    MannOdd.OuterQuotient.ker_inner_marking, hz] at hall
  exact hall

end MannPeriodic.ShearImage

section
open Subgroup MannOdd RelativeCocycles PeriodicAutomorphismSequences.Elementary OuterQuotient
namespace MannPeriodic.OuterShears
variable {P : Type} [Group P] {p : ℕ}

theorem inner_root_is_shear [Fact p.Prime] [Finite P] (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P)
    {a : MulAut P} (hi : a ∈ innerAut P) (hc : a ∈ centralizer (innerAut P : Set _))
    (ha : a ^ p = 1) : a ∈ LineDetection.shearSubgroup hSoc := by
  let δ := centralDisplacement a hc
  have fix (w : center P) : a w.val = w.val := by
    obtain ⟨s,hs⟩ := hi
    rw [← hs]
    exact mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp w.property s)
  have act (x : P) : a x = (δ x : P) * x := by
    change a x = (a x * x⁻¹) * x
    simp
  have powers (n : ℕ) (x : P) : (a ^ n) x = (δ x : P) ^ n * x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, fix, act x,
        ← mul_assoc, ← pow_succ]
  have hkill (x : P) : (δ x : P) ^ p = 1 := by
    have e := powers p x
    rw [ha, MulAut.one_apply] at e
    exact mul_right_cancel (e.symm.trans (one_mul x).symm)
  let U := elementaryCenter (⊤ : Subgroup P) p
  let f : P →* U := ((center P).subtype.comp δ).codRestrict U fun x =>
    ⟨mem_top _, fun y _ => (mem_center_iff.mp (δ x).property y).symm, hkill x⟩
  have hΦ : frattini P ≤ f.ker := by
    intro x hx
    obtain ⟨w,hw⟩ := ScalarShears.character_on_head_kernel (p := p) f x (frattini_le_modP_ker hx)
    exact hw.trans (Subtype.ext w.property.2.2)
  refine ⟨QuotientGroup.lift (frattini P) f hΦ, ?_⟩
  exact MulEquiv.ext fun x => (act x).symm

theorem centralizer_of_indicator {G : Type} [Group G] (K : Subgroup G) [K.Normal]
    {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Nontrivial U]
    (e : relativeRepresentation K p ≃ₗ[ZMod p] ((G ⧸ K) → U))
    (act : ∀ g t v, e ((relativeRepresentation K p).ρ g v) t = e v (t*g))
    (I : Subgroup G) (hKI : K ≤ I) :
    ∃ b : elementaryCenter K p, ∀ g : G, Commute g b.val ↔ g ∈ I := by
  classical
  let π := QuotientGroup.mk' K
  let T := I.map π
  have member (g : G) : π g ∈ T ↔ g ∈ I := by
    change g ∈ (I.map π).comap π ↔ _
    rw [Subgroup.comap_map_eq, show π.ker = K from QuotientGroup.ker_mk' K, sup_eq_left.mpr hKI]
  obtain ⟨u,hu⟩ := exists_ne (0 : U)
  let f (t : G ⧸ K) : U := if t ∈ T then u else 0
  let v := e.symm f
  let b : elementaryCenter K p := Additive.toMul v
  have ev : e v = f := e.apply_symm_apply f
  have eqact (g : G) : Commute g b.val ↔ (relativeRepresentation K p).ρ (π g) v = v := by
    constructor
    · intro h
      apply Additive.toMul.injective
      exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr h.eq)
    · intro h
      have hg := congrArg (fun w : relativeRepresentation K p => (w.toMul.val : G)) h
      exact mul_inv_eq_iff_eq_mul.mp hg
  refine ⟨b, fun g => (eqact g).trans ?_⟩
  constructor
  · intro h
    have he := act (π g) 1 v
    rw [h, ev, one_mul] at he
    apply (member g).mp
    by_contra hn
    apply hu
    simpa only [f, ite_eq_left T.one_mem, ite_eq_right hn] using! he
  · intro hg
    apply e.injective
    ext t
    rw [act, ev]
    have ht : (t * π g ∈ T) ↔ t ∈ T := T.mul_mem_cancel_right ((member g).mpr hg)
    simp only [f, ht]

end MannPeriodic.OuterShears
namespace MannPeriodic.Cycle
universe u
variable {ι : Type u} [Finite ι] (C : Cycle.{u,0} ι) {p : ℕ} [hp : Fact p.Prime]

omit [Finite ι] in
private theorem inner_of_incoming {i : ι} {g : C.Phase i} (hg : g ∈ (C.edge i).range) :
    C.mark i g ∈ innerAut (C.Phase (C.prev i)) := by
  obtain ⟨x,rfl⟩ := hg
  exact ⟨x,(C.mark_edge i x).symm⟩

theorem shear_with_inner_centralizer (hP : ∀ j, IsPGroup p (C.Phase j))
    (i : ι) (hs : Nontrivial (C.stablePhase i))
    (hKI : C.stableTorsionKernel hP i hs ≤ (C.edge i).range)
    (hSoc : elementaryCenter (⊤ : Subgroup (C.Phase (C.prev i))) p ≤ frattini _) :
    LineDetection.shearSubgroup hSoc ≤ innerAut (C.Phase (C.prev i)) ∧
    ∃ a ∈ LineDetection.shearSubgroup hSoc, ∀ b : MulAut (C.Phase (C.prev i)),
      Commute b a ↔ b ∈ innerAut (C.Phase (C.prev i)) := by
  let K := C.stableTorsionKernel hP i hs
  let I := (C.edge i).range
  constructor
  · rintro a ⟨f,rfl⟩
    let T := elementaryCenter (⊤ : Subgroup (C.Phase (C.prev i))) p
    let φ := QuotientGroup.mk' (frattini (C.Phase (C.prev i)))
    have hc (t : T) : t.val ∈ center (C.Phase (C.prev i)) :=
      mem_center_iff.mpr fun x => (t.property.2.1 x (mem_top x)).eq.symm
    have hφ (t : T) : φ t = 1 := (QuotientGroup.eq_one_iff _).mpr (hSoc t.property)
    let d := CentralCharacters.shear T.subtype φ hc hφ f
    have hpow := CentralCharacters.shear_pow_eq_one T.subtype φ hc hφ p
      (fun t => Subtype.ext t.property.2.2) f
    have hd := C.central_automorphism_mem_succeeding_core hP i hs d hpow (fun x => by
      change (f (φ x) : C.Phase (C.prev i)) * x * x⁻¹ ∈ center _
      simpa only [mul_assoc,mul_inv_cancel,mul_one] using! hc (f (φ x)))
    have hle : (C.stableCentralizerTorsion hP hs i).normalCore ≤ K := le_sup_left
    have hK : (C.mark i).symm d ∈ K := hle hd
    change d ∈ innerAut _
    simpa only [MulEquiv.apply_symm_apply] using! C.inner_of_incoming (hKI hK)
  · let U := elementaryCenter (⊤ : Subgroup (C.Phase i)) p
    haveI := hs
    letI : Nontrivial (C.Phase i) := (C.stablePhase i).subtype_injective.nontrivial
    letI := (hP i).center_nontrivial
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p
      (((hP i).to_subgroup (center (C.Phase i))).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
    let w : U := ⟨z,mem_top _,fun x _ => (mem_center_iff.mp z.property x).symm,
      congrArg Subtype.val (hz ▸ pow_orderOf_eq_one z)⟩
    haveI : Nontrivial (Additive U) := ⟨Additive.ofMul w, 0, fun h => by
      have hz1 : z = 1 := Subtype.ext (congrArg (fun v : Additive U => v.toMul.val) h)
      exact hp.out.ne_one (hz.symm.trans (by simp [hz1]))⟩
    obtain ⟨e,act⟩ := stableTorsionKernel_translation_coordinates i C hP hs
    obtain ⟨b,hb⟩ := OuterShears.centralizer_of_indicator K e act I hKI
    let a := C.mark i b.val
    have hi : a ∈ innerAut _ := C.inner_of_incoming (hKI b.property.1)
    have eqcen (d : MulAut (C.Phase (C.prev i))) : Commute d a ↔ d ∈ innerAut _ := by
      have h := hb ((C.mark i).symm d)
      constructor
      · intro hc
        have cc : Commute ((C.mark i).symm d) b.val := by
          simpa only [MulEquiv.coe_toMonoidHom,a,MulEquiv.symm_apply_apply] using! hc.map ((C.mark i).symm.toMonoidHom)
        simpa only [MulEquiv.apply_symm_apply] using! C.inner_of_incoming (h.mp cc)
      · rintro ⟨x,rfl⟩
        have hI : C.edge i x ∈ I := ⟨x,rfl⟩
        have cc := ((hb _).mpr hI).map (C.mark i).toMonoidHom
        simpa only [MulEquiv.coe_toMonoidHom,mark_edge] using! cc
    have hcomm : a ∈ centralizer (innerAut (C.Phase (C.prev i)) : Set _) := by
      apply mem_centralizer_iff.mpr
      intro d hd
      exact ((eqcen d).mpr hd).eq
    have hap : a ^ p = 1 := by
      change C.mark i b.val ^ p = 1
      rw [← map_pow, b.property.2.2, map_one]
    exact ⟨a,OuterShears.inner_root_is_shear hSoc hi hcomm hap,eqcen⟩

end MannPeriodic.Cycle
end

namespace MannPeriodic.Cycle
open Subgroup Module MannOdd MannOdd.RelativeCocycles PeriodicAutomorphismSequences.Elementary MannOdd.OuterQuotient
universe u
variable {ι : Type u} [Finite ι] (C : Cycle.{u,0} ι)
variable (hP : ∀ j, IsPGroup 2 (C.Phase j)) (i : ι) (hs : Nontrivial (C.stablePhase i))
include hP hs

theorem survivingSocle_le_frattini :
    elementaryCenter (⊤ : Subgroup (C.Phase i)) 2 ≤ frattini (C.Phase i) := by
  intro z hz
  exact C.center_le_frattini_of_nontrivial_stablePhase hP i hs (mem_center_iff.mpr
    fun x => (hz.2.1 x (mem_top x)).symm.eq)

theorem surviving_shear_control :
    let M := LineDetection.shearSubgroup (C.survivingSocle_le_frattini hP i hs)
    M ≤ innerAut (C.Phase i) ∧
      ∃ a ∈ M, ∀ b : MulAut (C.Phase i), Commute b a ↔ b ∈ innerAut (C.Phase i) := by
  obtain ⟨k,rfl⟩ := C.prev.surjective i
  have hk := (C.nonempty_stablePhase_equiv (C.prev k) k).some.toEquiv.nontrivial_congr.mp hs
  exact C.shear_with_inner_centralizer hP k hk (C.stableTorsionKernel_le_edge_range hP k hk)
    (C.survivingSocle_le_frattini hP _ hs)

theorem implementers_le_frattini_of_large_regular
    (hlarge : 2 < Nat.card (C.Phase i ⧸ C.stableTorsionKernel hP i hs)) :
    ShearImage.implementers (C.survivingSocle_le_frattini hP i hs) ≤ frattini (C.Phase i) := by
  let P := C.Phase i
  let K := C.stableTorsionKernel hP i hs
  let S := C.stablePhase i
  let D := ShearImage.implementers (C.survivingSocle_le_frattini hP i hs)
  let π := QuotientGroup.mk' (frattini P)
  let φ := modPProjection 2 P
  have hDK : D ≤ K := by
    rintro x ⟨f,hf⟩
    apply mem_stableTorsionKernel_of_central_displacement i C hP hs x hlarge
    intro b _
    have he := DFunLike.congr_fun hf b
    change (f (π b) : P) * b = x * b * x⁻¹ at he
    rw [← he,mul_assoc,mul_inv_cancel,mul_one]
    exact mem_center_iff.mpr (fun y => ((f (π b)).property.2.1 y (mem_top y)).symm.eq)
  have hKS : K ≤ S ⊔ frattini P := by
    have h := map_le_iff_le_comap.mp (C.stableTorsionKernel_head_eq hP i hs).le
    rwa [comap_map_eq, ←frattini_eq_modP_ker (hP i)] at h
  have himage : D.map π ≤ S.map π := by
    rw [map_le_iff_le_comap,comap_map_eq,QuotientGroup.ker_mk']
    exact hDK.trans hKS
  letI : IsCyclic S := C.isCyclic_stablePhase 2 hP i
  letI : IsCyclic (S.map π) := isCyclic_of_surjective (π.subgroupMap S) (π.subgroupMap_surjective S)
  have hcyc : IsCyclic (D.map π) := isCyclic_of_injective (Subgroup.inclusion himage)
    (Subgroup.inclusion_injective himage)
  have hc := ShearImage.implementers_centralizer_eq (hP i) (C.survivingSocle_le_frattini hP i hs)
    (C.surviving_shear_control hP i hs).1
  by_contra hn
  exact ShearImage.noncyclic_image_of_centralizer hc hn hcyc

theorem stableTorsionKernel_index_two_of_implementers_outside
    (hout : ¬ ShearImage.implementers (C.survivingSocle_le_frattini hP i hs) ≤ frattini (C.Phase i)) :
    (C.stableTorsionKernel hP i hs).index = 2 := by
  let K := C.stableTorsionKernel hP i hs
  have small : K.index ≤ 2 := by
    by_contra! h
    exact hout (C.implementers_le_frattini_of_large_regular hP i hs h)
  have gt : 1 < K.index := Subgroup.one_lt_index_of_ne_top (C.stableTorsionKernel_ne_top hP i hs)
  exact le_antisymm small gt

theorem head_card_four_of_stableTorsionKernel_index_two
    (hindex : (C.stableTorsionKernel hP i hs).index = 2) :
    Nat.card (C.Phase i ⧸ frattini (C.Phase i)) = 4 := by
  let P := C.Phase i
  let K := C.stableTorsionKernel hP i hs
  let S := C.stablePhase i
  let φ := modPProjection 2 P
  let V := modPAbelianization 2 P
  let T := S.map φ
  have small_index : T.index ≤ 2 := by
    have hd := K.index_map_dvd (modPProjection_surjective 2 P)
    change (K.map φ).index ∣ K.index at hd
    change K.index = 2 at hindex
    rw [C.stableTorsionKernel_head_eq hP i hs,hindex] at hd
    exact Nat.le_of_dvd (by decide) hd
  letI : IsCyclic S := C.isCyclic_stablePhase 2 hP i
  letI : IsCyclic T := isCyclic_of_surjective (φ.subgroupMap S) (φ.subgroupMap_surjective S)
  obtain ⟨t,ht⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := T)
  have ht2 : t ^ 2 = 1 := Subtype.ext (modP_pow 2 P t.val)
  have small_order : Nat.card T ≤ 2 := ht ▸ Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one ht2)
  have upper : Nat.card V ≤ 4 := T.index_mul_card ▸ Nat.mul_le_mul small_index small_order
  have eq : Nat.card V = 2 ^ finrank (ZMod 2) (Additive V) := by
    simpa only [Nat.card_zmod] using! Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive V)
  have lower : 4 ≤ Nat.card V := eq ▸ Nat.pow_le_pow_right (by decide : 0 < 2)
    (C.two_le_head_rank_of_nontrivial_stablePhase hP i hs)
  exact (Nat.card_congr (frattiniQuotientEquiv (hP i)).toEquiv).trans (le_antisymm upper lower)

theorem center_outer_card_two_of_small_outer_indices
    (houter : ∀ k, (C.edge k).range.index ≤ 2) :
    Nat.card (center (C.Phase i)) = 2 ∧ (C.edge i).range.index = 2 := by
  let f (k : ι) := Nat.card (C.Phase k)
  let e (k : ι) := C.edge k
  let Z (k : ι) := center (C.Phase k)
  have hcenter (k : ι) : 2 ≤ Nat.card (Z k) := by
    letI := (C.nonempty_stablePhase_equiv i k).some.toEquiv.nontrivial_congr.mp hs
    letI : Nontrivial (C.Phase k) := (C.stablePhase k).subtype_injective.nontrivial
    letI : Nontrivial (Z k) := (hP k).center_nontrivial
    exact Finite.one_lt_card
  have prev_eq (k : ι) : Nat.card (Z (C.prev k)) * Nat.card (e k).range = f (C.prev k) := by
    have h := (e k).ker.card_mul_index
    rwa [Subgroup.index_ker,show (e k).ker = Z (C.prev k) from Subgroup.ext (C.edge_eq_one_iff k)] at h
  have step (k : ι) : f k ≤ f (C.prev k) := by
    rw [← prev_eq,show f k = (e k).range.index * Nat.card (e k).range from (e k).range.index_mul_card.symm]
    exact Nat.mul_le_mul_right _ ((houter k).trans (hcenter _))
  have same (k l : ι) : f k ≤ f l := C.all_of_predecessor_step
    (fun j => f k ≤ f j) (le_refl _) (fun j hj => hj.trans (step j)) l
  have compare (k : ι) : Nat.card (Z (C.prev k)) = (e k).range.index := by
    apply Nat.mul_right_cancel (m := Nat.card (e k).range) Nat.card_pos
    exact (prev_eq k).trans ((le_antisymm (same _ _) (same _ _)).trans (e k).range.index_mul_card.symm)
  refine ⟨?_,?_⟩
  · obtain ⟨k,rfl⟩ := C.prev.surjective i
    exact le_antisymm ((compare k).le.trans (houter k)) (hcenter _)
  · exact le_antisymm (houter i) ((hcenter _).trans (compare i).le)

theorem dihedral_of_survival_of_implementers_outside
    (hout : ∀ (j : ι) (h : Nontrivial (C.stablePhase j)),
      ¬ ShearImage.implementers (C.survivingSocle_le_frattini hP j h) ≤ frattini (C.Phase j)) :
    Nonempty (C.Phase i ≃* DihedralGroup 4) := by
  have hS (j : ι) := (C.nonempty_stablePhase_equiv i j).some.toEquiv.nontrivial_congr.mp hs
  have hK (j : ι) := C.stableTorsionKernel_index_two_of_implementers_outside hP j (hS j) (hout j (hS j))
  have hI (j : ι) : (C.edge j).range.index ≤ 2 := by
    have hd := index_dvd_of_le (C.stableTorsionKernel_le_edge_range hP j (hS j))
    rw [hK] at hd
    exact Nat.le_of_dvd (by decide) hd
  have hcenter := (C.center_outer_card_two_of_small_outer_indices hP i hs hI).1
  have hhead := C.head_card_four_of_stableTorsionKernel_index_two hP i hs (hK i)
  have he := ShearImage.card_eight_of_inner_shears (hP i) (C.survivingSocle_le_frattini hP i hs)
    (C.surviving_shear_control hP i hs).1 hhead hcenter (hout i hs)
  exact C.dihedral_of_eight_of_survival i he ((C.stablePhase i).nontrivial_iff_ne_bot.mp hs)

end MannPeriodic.Cycle

noncomputable section
namespace MannPeriodic.FrattiniOuter
open Subgroup MannOdd RelativeCocycles OuterQuotient
variable {P : Type} [Group P] {p : ℕ}

def abelianAction (L : Subgroup P) [L.Normal] [IsMulCommutative L] : P ⧸ L →* MulAut L :=
  QuotientGroup.lift L (MulAut.conjNormal (H := L)) fun x hx => by
    apply MulEquiv.ext
    intro b
    apply Subtype.ext
    change x*b.val*x⁻¹ = b.val
    have hc := congrArg Subtype.val (mul_comm (⟨x,hx⟩ : L) b)
    change x*b.val = b.val*x at hc
    rw [hc,mul_inv_cancel_right]

theorem commute_shear (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P)
    {a b : MulAut P} (hb : b ∈ LineDetection.shearSubgroup hSoc)
    (hu : ∀ z ∈ elementaryCenter (⊤ : Subgroup P) p, a z = z)
    (hv : ∀ g : P, QuotientGroup.mk' (frattini P) (a g) = QuotientGroup.mk' (frattini P) g) :
    Commute a b := by
  obtain ⟨f,rfl⟩ := hb
  apply MulEquiv.ext
  intro g
  let π := QuotientGroup.mk' (frattini P)
  change a ((f (π g) : P) * g) = (f (π (a g)) : P) * a g
  rw [map_mul, hu _ (f (π g)).property, show π (a g) = π g from hv g]

theorem all_cocycles_principal (L : Subgroup P) [L.Normal] [IsMulCommutative L]
    (hL : L ≤ frattini P) (hself : centralizer (L : Set P) ≤ L)
    (hU : elementaryCenter (⊤ : Subgroup P) p ≤ L)
    (a : MulAut P) (ha : a ∈ LineDetection.shearSubgroup (hU.trans hL))
    (hcent : ∀ b : MulAut P, Commute b a → b ∈ innerAut P) :
    Function.Surjective (principalHom (abelianAction L)) := by
  let ρ := abelianAction L
  let π := QuotientGroup.mk' L
  have hkill (l : L) : π l.val = 1 := (QuotientGroup.eq_one_iff _).mpr l.property
  have hconj (g : P) (l : L) : (ρ (π g) l : L).val = g*l.val*g⁻¹ := rfl
  let I := integrateHom ρ π L.subtype hkill hconj
  have hinj := integrateHom_injective ρ π L.subtype hkill hconj
    (QuotientGroup.mk'_surjective L) Subtype.val_injective
  intro d
  have hf (l : P) (hl : l ∈ L) : I d l = l :=
    integrate_fixes_kernel ρ π L.subtype hkill hconj d l ((QuotientGroup.eq_one_iff _).mpr hl)
  let q := QuotientGroup.mk' (frattini P)
  have hv (g : P) : q (I d g) = q g := by
    change q ((d.val (π g)).val * g) = q g
    rw [map_mul, show q (d.val (π g)).val = 1 from (QuotientGroup.eq_one_iff _).mpr
      (hL (d.val (π g)).property), one_mul]
  obtain ⟨x,hx⟩ := hcent (I d) (commute_shear (hU.trans hL) ha (fun z hz => hf z (hU hz)) hv)
  have hxl : x ∈ L := hself (mem_centralizer_iff.mpr fun l hl => by
    have h := (DFunLike.congr_fun hx l).trans (hf l hl)
    change x*l*x⁻¹=l at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm)
  let w : L := ⟨x,hxl⟩
  refine ⟨w, hinj ?_⟩
  change I (principalHom ρ w) = I d
  rw [← hx]
  apply MulEquiv.ext
  intro g
  change (w.val * (ρ (π g) w).val⁻¹) * g = x*g*x⁻¹
  rw [hconj]
  change (x * (g*x*g⁻¹)⁻¹) * g = x*g*x⁻¹
  group

theorem H1_subsingleton (L : Subgroup P) [L.Normal] [IsMulCommutative L]
    (hL : L ≤ frattini P) (hself : centralizer (L : Set P) ≤ L)
    (hU : elementaryCenter (⊤ : Subgroup P) p ≤ L)
    (a : MulAut P) (ha : a ∈ LineDetection.shearSubgroup (hU.trans hL))
    (hcent : ∀ b : MulAut P, Commute b a → b ∈ innerAut P) :
    Subsingleton (crossedH1 (abelianAction L)) := by
  apply subsingleton_of_forall_eq 1
  intro x
  obtain ⟨d,rfl⟩ := QuotientGroup.mk'_surjective (principalHom (abelianAction L)).range x
  exact (QuotientGroup.eq_one_iff d).mpr (all_cocycles_principal L hL hself hU a ha hcent d)

end MannPeriodic.FrattiniOuter
end

noncomputable section
namespace MannPeriodic.FrattiniOuter
open Subgroup MannOdd RelativeCocycles OuterQuotient
variable {P : Type} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]

omit [Finite P] in
private theorem normal_centralizer (L : Subgroup P) [L.Normal] : (centralizer (L : Set P)).Normal where
  conj_mem x hx g := mem_centralizer_iff.mpr fun y hy => by
    have h := (mem_centralizer_iff.mp hx (g⁻¹*y*g) ((inferInstance : L.Normal).conj_mem' y hy g))
    have v := congrArg (MulAut.conj g) h
    simpa [MulAut.conj_apply, mul_assoc] using! v

theorem exists_selfcentralizing (hP : IsPGroup p P) (F : Subgroup P) [F.Normal]
    [IsMulCommutative F] : ∃ L : Subgroup P,
    L.Normal ∧ IsMulCommutative L ∧ F ≤ L ∧ centralizer (L : Set P) ≤ L := by
  classical
  let family : Set (Subgroup P) := {L | F ≤ L ∧ L.Normal ∧ IsMulCommutative L}
  obtain ⟨L, hL, hmax⟩ := (Set.toFinite family).exists_maximal
    ⟨F,le_rfl,inferInstance,inferInstance⟩
  haveI : L.Normal := hL.2.1
  haveI : IsMulCommutative L := hL.2.2
  refine ⟨L,inferInstance,inferInstance,hL.1,?_⟩
  let K := centralizer (L : Set P)
  let q := QuotientGroup.mk' L
  have hLK : L ≤ K := le_centralizer_iff_isMulCommutative.mpr inferInstance
  haveI : K.Normal := normal_centralizer L
  haveI : (K.map q).Normal := (inferInstance : K.Normal).map q (QuotientGroup.mk'_surjective L)
  by_contra bad
  have hn : K.map q ≠ ⊥ := by
    intro h
    apply bad
    rintro y hy
    exact (QuotientGroup.eq_one_iff _).mp (show q y ∈ (⊥ : Subgroup (P ⧸ L)) from h ▸ mem_map_of_mem q hy)
  obtain ⟨z,hz,hzc,hzo⟩ := UniqueMaximum.exists_central_prime_order p (hP.to_quotient L) (K.map q) hn
  have hzne : z ≠ 1 := by intro h; rw [h,orderOf_one] at hzo; exact (Fact.out (p := p.Prime)).one_lt.ne hzo
  let C := zpowers z
  have hCC : C ≤ center (P ⧸ L) := zpowers_le.mpr hzc
  haveI : C.Normal := ⟨fun a ha g => by
    have eq := mem_center_iff.mp (hCC ha) g
    rwa [eq,mul_inv_cancel_right]⟩
  let H := C.comap q
  have hLH : L ≤ H := by
    intro y hy
    change q y ∈ C
    rw [show q y = 1 from (QuotientGroup.eq_one_iff _).mpr hy]
    exact C.one_mem
  have hHK : H ≤ K := by
    have h := comap_mono (f := q) (zpowers_le.mpr hz)
    change H ≤ (K.map q).comap q at h
    rwa [comap_map_eq, show q.ker = L from QuotientGroup.ker_mk' L, sup_eq_left.mpr hLK] at h
  haveI : IsCyclic C := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨⟨z, mem_zpowers z⟩, by
    apply top_unique
    rintro ⟨y,⟨n,rfl⟩⟩ _
    exact ⟨n,rfl⟩⟩
  let f : H →* C := (q.comp H.subtype).codRestrict C (fun h => h.property)
  have hf : f.ker ≤ center H := by
    intro x hx
    have hxL : x.val ∈ L := (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val (show f x = 1 from hx))
    exact mem_center_iff.mpr fun y => Subtype.ext (mem_centralizer_iff.mp (hHK y.property) x.val hxL).symm
  have haH : IsMulCommutative H := f.isMulCommutative_of_isCyclic_of_ker_le_center hf
  have e : L = H := le_antisymm hLH (hmax ⟨hL.1.trans hLH, (inferInstance : C.Normal).comap q, haH⟩ hLH)
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective L z
  have hgH : g ∈ H := show q g ∈ C from hg.symm ▸ mem_zpowers z
  exact hzne (hg.symm.trans ((QuotientGroup.eq_one_iff _).mpr (e.ge hgH)))

theorem no_section (L : Subgroup P) [L.Normal] (hsub : L ≤ frattini P) (hn : L ≠ ⊥) :
    ¬ ∃ s : P ⧸ L →* P, Function.RightInverse s (QuotientGroup.mk' L) := by
  rintro ⟨s,hs⟩
  let q := QuotientGroup.mk' L
  have htop : s.range ⊔ frattini P = ⊤ := by
    apply top_unique
    intro g _
    have hd : g*(s (q g))⁻¹ ∈ L := (QuotientGroup.eq_one_iff _).mp (by
      change q (g*(s (q g))⁻¹) = 1
      rw [map_mul,map_inv,show q (s (q g)) = q g from hs _,mul_inv_cancel])
    have mem := (s.range ⊔ frattini P).mul_mem (mem_sup_right (hsub hd)) (mem_sup_left (show s (q g) ∈ s.range from ⟨q g,rfl⟩))
    simpa using! mem
  have sr : s.range = ⊤ := frattini_nongenerating htop
  apply hn
  apply le_bot_iff.mp
  intro l hl
  obtain ⟨t,ht⟩ := MonoidHom.range_eq_top.mp sr l
  have he : t = 1 := (hs t).symm.trans ((congrArg q ht).trans ((QuotientGroup.eq_one_iff _).mpr hl))
  simp [← ht,he]

theorem exists_nonsplit_kernel [Nontrivial P] (hP : IsPGroup p P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P)
    (hin : LineDetection.shearSubgroup hSoc ≤ innerAut P)
    (hout : ShearImage.implementers hSoc ≤ frattini P)
    (a : MulAut P) (ha : a ∈ LineDetection.shearSubgroup hSoc)
    (hcent : ∀ b : MulAut P, Commute b a → b ∈ innerAut P) :
    ∃ (L : Subgroup P) (_ : L.Normal) (_ : IsMulCommutative L),
      L ≠ ⊥ ∧ L ≤ frattini P ∧ centralizer (L : Set P) = L ∧
      Subsingleton (crossedH1 (abelianAction L)) ∧
      ¬ ∃ s : P ⧸ L →* P, Function.RightInverse s (QuotientGroup.mk' L) := by
  let D := ShearImage.implementers hSoc
  let F := frattini P ⊓ centralizer (frattini P : Set P)
  haveI : F.Normal := inferInstanceAs ((frattini P ⊓ centralizer (frattini P : Set P) : Subgroup P).Normal)
  haveI : IsMulCommutative F := le_centralizer_iff_isMulCommutative.mp
    (fun x hx y hy => mem_centralizer_iff.mp hx.2 y hy.1)
  have hCD : centralizer (D : Set P) = frattini P := ShearImage.implementers_centralizer_eq hP hSoc hin
  have hDF : D ≤ F := fun x hx => ⟨hout hx, mem_centralizer_iff.mpr fun y hy =>
    (mem_centralizer_iff.mp (show y ∈ centralizer (D : Set P) from hCD.symm ▸ hy) x hx).symm⟩
  obtain ⟨L,hn,hab,hFL,hself⟩ := exists_selfcentralizing hP F
  letI := hn
  letI := hab
  have hLcent : L ≤ centralizer (L : Set P) := le_centralizer_iff_isMulCommutative.mpr hab
  have hL : L ≤ frattini P := hCD ▸ hLcent.trans (centralizer_le (hDF.trans hFL))
  have hU : elementaryCenter (⊤ : Subgroup P) p ≤ L := fun z hz => hFL
    ⟨hSoc hz, mem_centralizer_iff.mpr fun y _ => (hz.2.1 y (mem_top _)).symm⟩
  have hnon : L ≠ ⊥ := by
    obtain ⟨z,_,hz,ho⟩ := UniqueMaximum.exists_central_prime_order p hP
      (⊤ : Subgroup P) top_ne_bot
    have hzl := hU (show z ∈ elementaryCenter (⊤ : Subgroup P) p from
      ⟨mem_top _,fun y _ => (mem_center_iff.mp hz y).symm,ho ▸ pow_orderOf_eq_one z⟩)
    intro h
    have z1 : z = 1 := show z ∈ (⊥ : Subgroup P) from h ▸ hzl
    rw [z1,orderOf_one] at ho
    exact (Fact.out (p := p.Prime)).one_lt.ne ho
  exact ⟨L,hn,hab,hnon,hL,le_antisymm hself hLcent,H1_subsingleton L hL hself hU a ha hcent,
    no_section L hL hnon⟩

end MannPeriodic.FrattiniOuter
end

namespace MannPeriodic.Cycle
open Subgroup MannOdd MannOdd.RelativeCocycles MannOdd.OuterQuotient
open MannPeriodic.FrattiniOuter
universe u
variable {ι : Type u} [Finite ι] (C : Cycle.{u,0} ι)
variable (hP : ∀ j, IsPGroup 2 (C.Phase j)) (i : ι) (hs : Nontrivial (C.stablePhase i))
include hP hs

theorem dihedral_or_nonsplit_abelian_extension_of_survival :
    Nonempty (C.Phase i ≃* DihedralGroup 4) ∨
    ∃ (j : ι) (L : Subgroup (C.Phase j)) (_ : L.Normal) (_ : IsMulCommutative L),
      L ≠ ⊥ ∧ L ≤ frattini (C.Phase j) ∧ centralizer (L : Set (C.Phase j)) = L ∧
      Subsingleton (crossedH1 (abelianAction L)) ∧
      ¬ ∃ s : C.Phase j ⧸ L →* C.Phase j, Function.RightInverse s (QuotientGroup.mk' L) := by
  classical
  by_cases h : ∀ (j : ι) (h : Nontrivial (C.stablePhase j)),
      ¬ ShearImage.implementers (C.survivingSocle_le_frattini hP j h) ≤ frattini (C.Phase j)
  · exact Or.inl (C.dihedral_of_survival_of_implementers_outside hP i hs h)
  · push Not at h
    obtain ⟨j,hj,h⟩ := h
    letI := hj
    letI : Nontrivial (C.Phase j) := (C.stablePhase j).subtype_injective.nontrivial
    obtain ⟨hinner,a,ha,hcent⟩ := C.surviving_shear_control hP j hj
    refine Or.inr ⟨j,?_⟩
    exact exists_nonsplit_kernel (hP j) (C.survivingSocle_le_frattini hP j hj) hinner h a ha
      (fun b hba => (hcent b).mp hba)

theorem dihedral_of_survival_of_h1_splitting
    (split : ∀ (j : ι) (L : Subgroup (C.Phase j)) [L.Normal] [IsMulCommutative L],
      Subsingleton (crossedH1 (abelianAction L)) →
      ∃ s : C.Phase j ⧸ L →* C.Phase j, Function.RightInverse s (QuotientGroup.mk' L)) :
    Nonempty (C.Phase i ≃* DihedralGroup 4) := by
  rcases C.dihedral_or_nonsplit_abelian_extension_of_survival hP i hs with h | ⟨j,L,hn,ha,_,_,_,hz,h⟩
  · exact h
  · letI := hn
    letI := ha
    exact (h (split j L hz)).elim

end MannPeriodic.Cycle

namespace MannPeriodic.IndexTwoInduction
open Subgroup MannOdd.RelativeCocycles MannPeriodic.FrattiniOuter
variable {P : Type} [Group P]

def quotientExtension (L : Subgroup P) [L.Normal] : GroupExtension L P (P ⧸ L) where
  inl := L.subtype
  rightHom := QuotientGroup.mk' L
  inl_injective := L.subtype_injective
  range_inl_eq_ker_rightHom := L.range_subtype.trans (QuotientGroup.ker_mk' L).symm
  rightHom_surjective := QuotientGroup.mk'_surjective L

theorem quotientExtension_compatible (L : Subgroup P) [L.Normal] [IsMulCommutative L] :
    IndexTwoSplitting.Compatible (quotientExtension L) (abelianAction L) := fun _ _ => rfl

end MannPeriodic.IndexTwoInduction

namespace MannPeriodic.ConjugateCocycles
open Subgroup MannOdd.RelativeCocycles
variable {Q A : Type} [Group Q] [CommGroup A] (ρ : Q →* MulAut A) (N : Subgroup Q) [N.Normal]

private abbrev cn := MulAut.conjNormal (H := N)

abbrev res := ρ.comp N.subtype

private theorem intertwine (g : Q) (n : N) (a : A) :
    ρ g (ρ ((cn N g⁻¹ n).val) a) = ρ n.val (ρ g a) := by
  change (ρ g * ρ (g⁻¹*n.val*g⁻¹⁻¹)) a = (ρ n.val * ρ g) a
  rw [inv_inv,←map_mul,←map_mul,show g*(g⁻¹*n.val*g)=n.val*g by group]

def twist (g : Q) : cocycles (res ρ N) →* cocycles (res ρ N) where
  toFun d := ⟨fun n => ρ g (d.val (cn N g⁻¹ n)), by
    intro n m
    dsimp only
    rw [map_mul,cocycle_mul,map_mul]
    change _ * ρ g (ρ (cn N g⁻¹ n).val (d.val (cn N g⁻¹ m))) = _ * _
    rw [intertwine]
    rfl⟩
  map_one' := Subtype.ext (funext fun _ => (ρ g).map_one)
  map_mul' d e := Subtype.ext (funext fun n => (ρ g).map_mul (d.val _) (e.val _))

theorem twist_principal (g : Q) (a : A) :
    twist ρ N g (principalHom (res ρ N) a)=principalHom (res ρ N) (ρ g a) := by
  apply Subtype.ext
  funext n
  change ρ g (a*(ρ ((cn N g⁻¹ n).val) a)⁻¹)=ρ g a*(ρ n.val (ρ g a))⁻¹
  rw [map_mul,map_inv,intertwine]

def onH1 (g : Q) : crossedH1 (res ρ N) →* crossedH1 (res ρ N) :=
  QuotientGroup.map _ _ (twist ρ N g) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨ρ g a,(twist_principal ρ N g a).symm⟩)

@[instance_reducible] def action : MulAction Q (crossedH1 (res ρ N)) where
  smul := fun g => onH1 ρ N g
  one_smul := by
    intro x
    obtain ⟨d,rfl⟩ := QuotientGroup.mk'_surjective (principalHom (res ρ N)).range x
    apply congrArg (QuotientGroup.mk' (principalHom (res ρ N)).range)
    apply Subtype.ext
    funext n
    change ρ 1 (d.val ((cn N) 1⁻¹ n))=d.val n
    simp only [inv_one,map_one,MulAut.one_apply]
  mul_smul := by
    intro g h x
    obtain ⟨d,rfl⟩ := QuotientGroup.mk'_surjective (principalHom (res ρ N)).range x
    apply congrArg (QuotientGroup.mk' (principalHom (res ρ N)).range)
    apply Subtype.ext
    funext n
    change ρ (g*h) (d.val ((cn N) (g*h)⁻¹ n))=ρ g (ρ h (d.val ((cn N) h⁻¹ ((cn N) g⁻¹ n))))
    rw [map_mul,mul_inv_rev,map_mul,MulAut.mul_apply,MulAut.mul_apply]

theorem principal_of_no_fixed_class [Finite Q] [Finite A] (hQ : IsPGroup 2 Q)
    (hA : IsPGroup 2 A)
    (hf : ∀ x : crossedH1 (res ρ N), (∀g, onH1 ρ N g x=x) → x=1) :
    Function.Surjective (principalHom (res ρ N)) := by
  classical
  let H := crossedH1 (res ρ N)
  letI := action ρ N
  have h1 : (1:H) ∈ MulAction.fixedPoints Q H := fun g => (onH1 ρ N g).map_one
  have sub : Subsingleton H := by
    by_contra h
    letI : Nontrivial H := not_subsingleton_iff_nontrivial.mp h
    have p : IsPGroup 2 (N → A) := by
      obtain ⟨k,hk⟩ := hA.exists_card_eq
      apply IsPGroup.iff_card.mpr
      exact ⟨k*Nat.card N,by rw [Nat.card_fun,hk,pow_mul]⟩
    have hp : IsPGroup 2 H := (p.to_subgroup (cocycles (res ρ N))).to_quotient _
    obtain ⟨k,hk⟩ := hp.exists_card_eq
    have hkpos : k≠0 := fun hz => (Finite.one_lt_card (α := H)).ne' (by simpa [hz] using! hk)
    have hd : 2 ∣ Nat.card H := hk ▸ dvd_pow_self 2 hkpos
    obtain ⟨x,hx,hne⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point H hd h1
    exact hne (hf x hx).symm
  intro d
  exact (QuotientGroup.eq_one_iff d).mp (sub.elim (QuotientGroup.mk' (principalHom (res ρ N)).range d) 1)

end MannPeriodic.ConjugateCocycles

namespace MannPeriodic.IndexTwoRestriction
open Subgroup MannOdd.RelativeCocycles MannPeriodic.ConjugateCocycles
variable {Q A : Type} [Group Q] [CommGroup A]

private theorem semidirect_compatible (ρ : Q →* MulAut A) :
    IndexTwoSplitting.Compatible (SemidirectProduct.toGroupExtension ρ) ρ := by
  intro p a
  apply eq_mul_inv_iff_mul_eq.mpr
  apply SemidirectProduct.ext
  · change ρ p.right a * ρ 1 p.left = p.left * ρ p.right a
    rw [map_one,MulAut.one_apply,mul_comm]
  · change 1*p.right=p.right*1
    simp

theorem principal_subgroup [Finite Q] [Finite A] (ρ : Q →* MulAut A)
    (hQ : IsPGroup 2 Q) (hA : IsPGroup 2 A) (N : Subgroup Q) [N.Normal]
    (hi : N.index=2) (hp : Function.Surjective (principalHom ρ)) :
    Function.Surjective (principalHom (ρ.comp N.subtype)) := by
  classical
  apply principal_of_no_fixed_class ρ N hQ hA
  intro x hx
  let D := principalHom (res ρ N)
  let π := QuotientGroup.mk' D.range
  obtain ⟨d,rfl⟩ := QuotientGroup.mk'_surjective D.range x
  have hN : ¬ (⊤ : Subgroup Q) ≤ N := by
    intro hn
    have c := top_unique hn
    rw [c,index_top] at hi; contradiction
  obtain ⟨t,_,ht⟩ := not_le_iff_exists_mem_notMem.mp hN
  have hclass : π (twist ρ N t d) = π d := hx t
  have hdiff : twist ρ N t d * d⁻¹ ∈ D.range := (QuotientGroup.eq_one_iff _).mp (by
    change π (twist ρ N t d*d⁻¹)=1
    rw [map_mul,map_inv,hclass,mul_inv_cancel])
  obtain ⟨a,ha⟩ := hdiff
  let κ := MulAut.conjNormal (H := N) t
  have hc (n:N) : (MulAut.conjNormal (H := N) t⁻¹) (κ n)=n := by
    change ((MulAut.conjNormal (H := N) t⁻¹)*(MulAut.conjNormal (H := N) t) : MulAut N) n=n
    rw [←map_mul,inv_mul_cancel,map_one,MulAut.one_apply]
  have hrel (n:N) : ρ t (d.val n)= (a*(ρ (κ n).val a)⁻¹)*d.val (κ n) := by
    have hh := congrArg (fun e : cocycles (res ρ N) => e.val (κ n)) ha
    change a*(ρ (κ n).val a)⁻¹ = ρ t (d.val ((MulAut.conjNormal (H := N) t⁻¹) (κ n))) * (d.val (κ n))⁻¹ at hh
    rw [hc] at hh
    exact mul_inv_eq_iff_eq_mul.mp hh.symm
  let S := SemidirectProduct.toGroupExtension ρ
  let s : N →* A ⋊[ρ] Q := {
    toFun := fun n => ⟨d.val n,n.val⟩
    map_one' := SemidirectProduct.ext (cocycle_one _ d) rfl
    map_mul' := fun n m => SemidirectProduct.ext (cocycle_mul _ d n m) rfl }
  let y : A ⋊[ρ] Q := ⟨a⁻¹,t⟩
  have hnorm (n:N) : s (κ n)=y*s n*y⁻¹ := by
    apply eq_mul_inv_iff_mul_eq.mpr
    apply SemidirectProduct.ext
    · change d.val (κ n)*ρ (κ n).val a⁻¹=a⁻¹*ρ t (d.val n)
      rw [map_inv,hrel]
      simp [mul_assoc,mul_left_comm,mul_comm]
    · change (t*n.val*t⁻¹)*t=t*n.val
      exact inv_mul_cancel_right _ _
  obtain ⟨F,hF,hres⟩ := IndexTwoSplitting.extend S ρ (semidirect_compatible _) hp N hi t ht
    s (fun _ => rfl) y rfl hnorm
  let f : cocycles ρ := ⟨fun x => (F x).left,by
    intro x y
    have h := congrArg SemidirectProduct.left (F.map_mul x y)
    change (F (x*y)).left=(F x).left*ρ (F x).right (F y).left at h
    rwa [show (F x).right=x from hF x] at h⟩
  obtain ⟨c,he⟩ := hp f
  have hd : D c=d := by
    apply Subtype.ext
    funext n
    have hh := congrArg (fun u : cocycles ρ => u.val n.val) he
    change c*(ρ n.val c)⁻¹=(F n.val).left at hh
    exact hh.trans (congrArg SemidirectProduct.left (hres n))
  exact (QuotientGroup.eq_one_iff d).mpr ⟨c,hd⟩

end MannPeriodic.IndexTwoRestriction

namespace MannPeriodic
open Subgroup MannOdd.RelativeCocycles IndexTwoInduction

theorem split_extension_of_crossedH1_subsingleton {A P Q : Type}
    [CommGroup A] [Finite A] [Group P] [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) (hA : IsPGroup 2 A) (S : GroupExtension A P Q)
    (ρ : Q →* MulAut A) (act : IndexTwoSplitting.Compatible S ρ)
    (hz : Subsingleton (crossedH1 ρ)) : ∃ f : Q →* P, Function.RightInverse f S.rightHom := by
  apply split_of_restriction _ hQ S ρ act (IndexTwoNorm.all_principal ρ hz)
  intro T _ _ σ hT N _ hi hp
  exact IndexTwoRestriction.principal_subgroup σ hT hA N hi hp

namespace Cycle

theorem dihedral_of_nontrivial_stablePhase {ι : Type*} [Finite ι] (C : Cycle.{_,0} ι)
    (hP : ∀ j, IsPGroup 2 (C.Phase j)) (i : ι) (hs : Nontrivial (C.stablePhase i)) :
    Nonempty (C.Phase i ≃* DihedralGroup 4) := by
  apply C.dihedral_of_survival_of_h1_splitting hP i hs
  intro j L _ _ hz
  exact split_extension_of_crossedH1_subsingleton ((hP j).to_quotient L) ((hP j).to_subgroup L)
    (quotientExtension L) (FrattiniOuter.abelianAction L) (quotientExtension_compatible L) hz

end Cycle
end MannPeriodic

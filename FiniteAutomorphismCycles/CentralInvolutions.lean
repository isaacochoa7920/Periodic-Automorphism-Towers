import FiniteAutomorphismCycles.CocycleBasis
import FiniteAutomorphismCycles.Collisions

/-! Use central involutions and characters of the kernel to constrain equality of ranks. -/

open scoped IsMulCommutative

noncomputable section
namespace MannTwo.CollisionTrace
open Module groupCohomology Subgroup MannOdd MannOdd.Transport MannOdd.StrictTransport
open MannOdd.RelativeCocycles PeriodicAutomorphismSequences.Elementary MannTwo.TraceGeometry MannPeriodic MannPeriodic.Residual
open MannTwo.CollisionCharacters
variable {P : Type} [Group P] [Finite P]

private abbrev k := ZMod 2

def traceHead (J : Subgroup P) : Subgroup (modPAbelianization 2 J) :=
  ((traceSubgroup J).subgroupOf J).map (modPProjection 2 J)

abbrev traceQuotient (J : Subgroup P) := modPAbelianization 2 J ⧸ traceHead J

def traceProjection (J : Subgroup P) : J →* traceQuotient J :=
  (QuotientGroup.mk' (traceHead J)).comp (modPProjection 2 J)

instance (J : Subgroup P) : Module k (Additive (traceQuotient J)) :=
  AddCommGroup.zmodModule fun x => by
    change x.toMul^2=1
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (traceHead J) x.toMul
    rw [← hg,← map_pow,modP_pow,map_one]

theorem mem_trace_iff (hP : IsPGroup 2 P) (J : Subgroup P) (x : J) :
    x.val ∈ traceSubgroup J ↔ traceProjection J x = 1 := by
  have hφ : (modPProjection 2 J).ker ≤ (traceSubgroup J).subgroupOf J := by
    rw [← frattini_eq_modP_ker (hP.to_subgroup J)]
    exact fun a ha => mem_sup_left (mem_map_of_mem J.subtype ha)
  change x.val ∈ traceSubgroup J ↔ (QuotientGroup.mk' (traceHead J)) (modPProjection 2 J x) = 1
  have hm : x ∈ (traceSubgroup J).subgroupOf J ↔ x ∈ (traceHead J).comap (modPProjection 2 J) := by
    rw [traceHead,Subgroup.comap_map_eq,sup_eq_left.mpr hφ]
  exact hm.trans (QuotientGroup.eq_one_iff (N := traceHead J) (modPProjection 2 J x)).symm

omit [Finite P] in
theorem traceProjection_surjective (J : Subgroup P) : Function.Surjective (traceProjection J) :=
  (QuotientGroup.mk'_surjective _).comp (modPProjection_surjective 2 J)

theorem traceProjection_invariant (hP : IsPGroup 2 P) (J : Subgroup P) [J.Normal]
    (g : P) (j : J) : traceProjection J (MulAut.conjNormal g j) = traceProjection J j := by
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  apply (mem_trace_iff hP _ _).mp
  exact mem_sup_right (commutator_mem_commutator (mem_top g) j.property)

private def invariantOfDual (hP : IsPGroup 2 P)
    (ell : Module.Dual k (Additive (traceQuotient (J 2 P)))) : invariantCharacters P :=
  ⟨ell.toAddMonoidHom.toMultiplicative.comp (traceProjection (J 2 P)),
    fun g j => congrArg ell.toAddMonoidHom.toMultiplicative (traceProjection_invariant hP _ g j)⟩

private theorem invariantOfDual_injective (hP : IsPGroup 2 P) : Function.Injective (invariantOfDual hP) := by
  intro ell μ he
  ext x
  obtain ⟨j,hj⟩ := traceProjection_surjective (J 2 P) x.toMul
  have h := congrArg (fun a : invariantCharacters P => (a.val j).toAdd) he
  change ell (Additive.ofMul (traceProjection (J 2 P) j)) = μ (Additive.ofMul (traceProjection (J 2 P) j)) at h
  rwa [hj] at h

theorem card_traceQuotient_le (hP : IsPGroup 2 P) :
    Nat.card (traceQuotient (J 2 P)) ≤ Nat.card (invariantCharacters P) := by
  let V := Additive (traceQuotient (J 2 P))
  let e : V ≃ₗ[k] Module.Dual k V := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq.symm
  exact (Nat.card_congr e.toEquiv).le.trans
    (Nat.card_le_card_of_injective (invariantOfDual hP) (invariantOfDual_injective hP))

theorem coefficient_le_trace (hP : IsPGroup 2 P)
    (hkill : ∀ χ : invariantCharacters P, ∀ j : J 2 P, j.val ∈ T 2 P → χ.val j = 1) :
    T 2 P ≤ traceSubgroup (J 2 P) := by
  intro t ht
  let j : J 2 P := ⟨t,ht.1⟩
  apply (mem_trace_iff hP _ j).mpr
  apply Additive.ofMul.injective
  change Additive.ofMul (traceProjection (J 2 P) j) = 0
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  exact fun f => congrArg Multiplicative.toAdd (hkill (invariantOfDual hP f) j ht)

theorem maximum_order_at_collision (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank k (H1 (Thompson.thompsonRep 2 P)) = 0)
    (A : LiftedActors 2 P) {E F : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P)
    (hF : F ∈ MaximumElementaryAt 2 P) (hne : E ≠ F)
    (heq : A.D ⊔ E.map MulAut.conj = A.D ⊔ F.map MulAut.conj)
    (common : E ⊓ traceSubgroup (J 2 P) = T 2 P ⊓ traceSubgroup (J 2 P)) :
    T 2 P ≤ traceSubgroup (J 2 P) ∧ Nat.card (traceQuotient (J 2 P)) = 2 ∧
      Nat.card E = 2 * Nat.card (T 2 P) := by
  obtain ⟨hc,hkill⟩ := characters_at_collision hP cap hnc hU hH A hE hF hne heq
  have hTC := coefficient_le_trace hP hkill
  let q := (traceProjection (J 2 P)).comp (Subgroup.inclusion (Thompson.maximum_le hE))
  have htE : T 2 P ≤ E := elementaryCenter_le_maximum hE (Thompson.maximum_le hE)
  have htF : T 2 P ≤ F := elementaryCenter_le_maximum hF (Thompson.maximum_le hF)
  have hkernel : q.ker = (T 2 P).subgroupOf E := by
    ext x
    change traceProjection (J 2 P) ((Subgroup.inclusion (Thompson.maximum_le hE)) x) = 1 ↔ x.val ∈ T 2 P
    rw [← mem_trace_iff hP]
    change x.val ∈ traceSubgroup (J 2 P) ↔ x.val ∈ T 2 P
    exact ⟨fun hx => (show x.val ∈ T 2 P ⊓ traceSubgroup (J 2 P) from
      common ▸ (show x.val ∈ E ⊓ traceSubgroup (J 2 P) from ⟨x.property,hx⟩)).1,fun ht => hTC ht⟩
  have hqle := (card_traceQuotient_le hP).trans_eq hc
  have hs : Nat.card q.range ≤ Nat.card (traceQuotient (J 2 P)) :=
    Nat.card_le_card_of_injective q.range.subtype q.range.subtype_injective
  have hnt : 2 ≤ Nat.card q.range := by
    apply (one_lt_card_iff_ne_bot _).mpr
    intro hb
    have H : E ≤ T 2 P := by
      intro x hx
      have hm : q ⟨x,hx⟩ ∈ q.range := ⟨_,rfl⟩
      rw [hb] at hm
      exact (show (⟨x,hx⟩ : E) ∈ (T 2 P).subgroupOf E from hkernel ▸ (show q ⟨x,hx⟩ = 1 from hm))
    exact hne (eq_of_le_of_card_ge (H.trans htF) (hE.2 F hF.1))
  have hsz := q.ker.index_mul_card
  rw [index_ker, hkernel, Nat.card_congr (subgroupOfEquivOfLe htE).toEquiv,
    le_antisymm (hs.trans hqle) hnt] at hsz
  exact ⟨hTC,le_antisymm hqle (hnt.trans hs),hsz.symm⟩

theorem normally_generating_involution (hP : IsPGroup 2 P) (hcard : Nat.card (invariantCharacters P) = 2) :
    ∃ s : J 2 P, s.val^2=1 ∧ normalClosure ({s.val} : Set P) = J 2 P := by
  let o : invariantCharacters P := ⟨1,fun _ _ => rfl⟩
  obtain ⟨χ,hn,all⟩ := (Nat.card_eq_two_iff' o).mp hcard
  obtain ⟨E,hE,s,hs,hm⟩ :
      ∃ E ∈ MaximumElementaryAt 2 P, ∃ s : J 2 P, s.val ∈ E ∧ χ.val s ≠ 1 := by
    by_contra! nh
    have hj : J 2 P ≤ χ.val.ker.map (J 2 P).subtype := by
      apply sSup_le
      intro E hE x hx
      let s : J 2 P := ⟨x,Thompson.maximum_le hE hx⟩
      exact ⟨s,nh E hE s hx,rfl⟩
    apply hn
    apply Subtype.ext
    ext j
    obtain ⟨s,hs,hej⟩ := hj j.property
    have heq : s=j := Subtype.ext hej
    exact heq ▸ hs
  let N := normalClosure ({s.val} : Set P)
  have hN : N ≤ J 2 P := normalClosure_le_normal (Set.singleton_subset_iff.mpr s.property)
  refine ⟨s,hE.1.1 s.val hs,le_antisymm hN ?_⟩
  by_contra hbad
  obtain ⟨ψ,hsur,hi,hkill⟩ := MannPeriodic.Cycle.exists_invariant_character_of_not_le hP (J 2 P) N hbad
  let c : invariantCharacters P := ⟨ψ,hi⟩
  have hc : c ≠ o := by
    obtain ⟨u,hu⟩ := exists_ne (1 : Multiplicative k)
    obtain ⟨j,hj⟩ := hsur u
    exact fun h => hu (hj.symm.trans (congrArg (fun v : invariantCharacters P => v.val j) h))
  exact hm ((congrArg (fun v : invariantCharacters P => v.val s) (all c hc)).symm.trans
    (hkill s (subset_normalClosure (Set.mem_singleton s.val))))

theorem head_rank_le_index_of_normal_generator (J : Subgroup P) [J.Normal] (s : J)
    (hg : normalClosure ({s.val} : Set P) = J) :
    finrank k (Additive (modPAbelianization 2 J)) ≤ Nat.card (P ⧸ J) := by
  classical
  let Q := P ⧸ J
  letI : Fintype Q := Fintype.ofFinite Q
  let π := QuotientGroup.mk' J
  let f := modPProjection 2 J
  let a (q : Q) := Additive.ofMul (f (MulAut.conjNormal q.out s))
  let W := Submodule.span k (Set.range a)
  have mem (g : P) : Additive.ofMul (f (MulAut.conjNormal g s)) ∈ W := by
    let t := (π g).out
    have ht : π t = π g := Quotient.out_eq' _
    let b : J := ⟨g*t⁻¹,(QuotientGroup.eq_one_iff _).mp (show π (g*t⁻¹) = 1 by
      rw [map_mul,map_inv,ht,mul_inv_cancel])⟩
    have eqv : MulAut.conjNormal g s = b*(MulAut.conjNormal t s)*b⁻¹ := by
      apply Subtype.ext
      change g*s.val*g⁻¹ = (g*t⁻¹)*(t*s.val*t⁻¹)*(g*t⁻¹)⁻¹
      group
    have hf : f (MulAut.conjNormal g s) = f (MulAut.conjNormal t s) := by
      rw [eqv,map_mul,map_mul,map_inv,mul_comm (f b),mul_assoc,mul_inv_cancel,mul_one]
    rw [hf]
    exact Submodule.subset_span ⟨π g,rfl⟩
  let H : Subgroup J := {
    carrier := {j | Additive.ofMul (f j) ∈ W}
    one_mem' := by change Additive.ofMul (f 1) ∈ W; rw [map_one]; exact W.zero_mem
    mul_mem' := fun {x y} hx hy => by
      change Additive.ofMul (f (x*y)) ∈ W
      rw [map_mul]; exact W.add_mem hx hy
    inv_mem' := fun {x} hx => by
      change Additive.ofMul (f x⁻¹) ∈ W
      rw [map_inv]; exact W.neg_mem hx }
  have hJ : J ≤ H.map J.subtype := by
    apply hg.ge.trans
    apply (Subgroup.closure_le (H.map J.subtype)).mpr
    intro x hx
    obtain ⟨u,hus,hux⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain rfl : u = s.val := hus
    obtain ⟨b,rfl⟩ := isConj_iff.mp hux
    exact ⟨MulAut.conjNormal b s,mem b,rfl⟩
  have htop : W=⊤ := by
    apply top_unique
    intro v _
    obtain ⟨j,hj⟩ := modPProjection_surjective 2 J v.toMul
    obtain ⟨l,hl,hlj⟩ := hJ j.property
    have hlj' : l=j := Subtype.ext hlj
    change Additive.ofMul (f l) ∈ W at hl
    rw [hlj',show f j=v.toMul from hj] at hl
    exact hl
  have hdim := finrank_range_le_card (R := k) a
  change finrank k W ≤ Fintype.card Q at hdim
  rwa [htop,finrank_top,← Nat.card_eq_fintype_card] at hdim

theorem head_rank_at_collision (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank k (H1 (Thompson.thompsonRep 2 P)) = 0)
    (A : LiftedActors 2 P) {E F : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P)
    (hF : F ∈ MaximumElementaryAt 2 P) (hne : E ≠ F)
    (heq : A.D ⊔ E.map MulAut.conj = A.D ⊔ F.map MulAut.conj) :
    finrank k (Additive (modPAbelianization 2 (J 2 P))) ≤ Nat.card (P ⧸ J 2 P) := by
  obtain ⟨s,_,hg⟩ := normally_generating_involution hP (characters_at_collision hP cap hnc hU hH A hE hF hne heq).1
  exact head_rank_le_index_of_normal_generator _ s hg

end MannTwo.CollisionTrace
end

noncomputable section
namespace MannTwo.KernelCharacters
open Module CategoryTheory groupCohomology Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles
open PeriodicAutomorphismSequences.Elementary MannOdd.Restriction MannOdd.ElementaryQuotients MannPeriodic
open MannTwo.RegularCharacter MannTwo.RegularTrace
universe u
variable {k H Q : Type u} [Field k] [Group H] [Group Q]

theorem lift_kernel_character (π : H →* Q) (hs : Function.Surjective π)
    (χ : π.ker →* Multiplicative k) :
    ∃ z : cocycles₁ (quotientFunctions (k := k) π),
      ∀ x : π.ker, (z x.val) 1 = (χ x).toAdd := by
  classical
  let s (q : Q) := (hs q).choose
  have hq (q : Q) : π (s q)=q := (hs q).choose_spec
  let b (g : H) (q : Q) : π.ker := ⟨s q*g*(s (q*π g))⁻¹,by
    change π (s q*g*(s (q*π g))⁻¹) = 1
    rw [map_mul,map_mul,map_inv,hq,hq,mul_inv_cancel]⟩
  let f (g : H) (q : Q) := (χ (b g q)).toAdd
  have hf (g h : H) (q : Q) : f (g*h) q = f h (q*π g)+f g q := by
    have eqv : b (g*h) q = b g q*b h (q*π g) := by
      apply Subtype.ext
      change s q*(g*h)*(s (q*π (g*h)))⁻¹ = (s q*g*(s (q*π g))⁻¹)*(s (q*π g)*h*(s (q*π g*π h))⁻¹)
      rw [map_mul,← mul_assoc]
      group
    change (χ (b (g*h) q)).toAdd=_
    rw [eqv,χ.map_mul]
    exact add_comm _ _
  let R := quotientFunctions (k := k) π
  let z : cocycles₁ R := ⟨f,(mem_cocycles₁_iff _).mpr (fun g h => funext (hf g h))⟩
  refine ⟨z,?_⟩
  intro x
  let s1 : π.ker := ⟨s 1,hq 1⟩
  have heq : b x.val 1 = s1*x*s1⁻¹ := by
    apply Subtype.ext
    change s 1*x.val*(s (1*π x.val))⁻¹=s 1*x.val*(s 1)⁻¹
    rw [show π x.val = 1 from x.property, one_mul]
  change (χ (b x.val 1)).toAdd = _
  apply congrArg Multiplicative.toAdd
  rw [heq,χ.map_mul,χ.map_mul,χ.map_inv,mul_comm (χ s1),mul_assoc,mul_inv_cancel,mul_one]

theorem kernel_character_card_le_H1 (π : H →* Q) (hs : Function.Surjective π)
    (N : Rep k H) [Finite H] [Finite N] (i : quotientFunctions (k := k) π ⟶ N)
    (hi : Function.Bijective i.hom) : Nat.card (π.ker →* Multiplicative k) ≤ Nat.card (H1 N) := by
  classical
  letI : Finite (H1 N) := Finite.of_surjective (H1π N) ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  choose z hz using lift_kernel_character (k := k) π hs
  let lift (χ : π.ker →* Multiplicative k) : cocycles₁ N :=
    ⟨fun g => i.hom ((z χ) g), (mem_cocycles₁_iff _).mpr fun g h => by
      exact (congrArg i.hom ((mem_cocycles₁_iff _).mp (z χ).property g h)).trans
        ((i.hom.toLinearMap.map_add _ _).trans (congrArg (fun a : N => a+i.hom (z χ g))
          (Rep.hom_comm_apply i g (z χ h))))⟩
  apply Nat.card_le_card_of_injective (fun χ => H1π N (lift χ))
  intro χ ψ he
  change H1π N (lift χ) = H1π N (lift ψ) at he
  have hz0 : H1π N (lift χ-lift ψ)=0 := by rw [map_sub,he,sub_self]
  obtain ⟨a,ha⟩ := (H1π_eq_zero_iff _).mp hz0
  obtain ⟨v,rfl⟩ := hi.surjective a
  ext j
  have hj : N.ρ j.val (i.hom v) = i.hom v := by
    rw [← Rep.hom_comm_apply]
    apply congrArg i.hom
    change (cofree k Q k).ρ (π j.val) v = v
    rw [show π j.val = 1 from j.property, map_one,one_apply_eq_self]
  have H := congrFun ha j.val
  change N.ρ j.val (i.hom v)-i.hom v = i.hom (z χ j.val)-i.hom (z ψ j.val) at H
  rw [hj,sub_self] at H
  have eqv := congrFun (hi.injective (sub_eq_zero.mp H.symm)) (1 : Q)
  exact Multiplicative.toAdd.injective ((hz χ j).symm.trans (eqv.trans (hz ψ j)))

private abbrev F := ZMod 2

private theorem head_card_le_characters (G : Type) [Group G] [Finite G] :
    Nat.card (modPAbelianization 2 G) ≤ Nat.card (G →* Multiplicative F) := by
  let V := Additive (modPAbelianization 2 G)
  let e : V ≃ₗ[F] Module.Dual F V := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq.symm
  let f (ell : Module.Dual F V) : G →* Multiplicative F :=
    ell.toAddMonoidHom.toMultiplicative.comp (modPProjection 2 G)
  have hf : Function.Injective f := by
    intro ell v he
    ext x
    obtain ⟨a,ha⟩ := modPProjection_surjective 2 G x.toMul
    have hh := congrArg (fun ψ : G →* Multiplicative F => (ψ a).toAdd) he
    change ell (Additive.ofMul (modPProjection 2 G a)) = v (Additive.ofMul (modPProjection 2 G a)) at hh
    rwa [ha] at hh
  letI : Finite (G →* Multiplicative F) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact (Nat.card_congr e.toEquiv).le.trans (Nat.card_le_card_of_injective f hf)

variable {P : Type} [Group P] [Finite P]

theorem relative_generator_rank_le_two (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hU : Nat.card (Residual.U 2 P) = 2)
    (hH : finrank F (H1 (Thompson.thompsonRep 2 P)) = 0)
    (E : Subgroup P) (hE : E ∈ MaximumElementaryAt 2 P) (hsz : Nat.card E = 2 * Nat.card (Residual.T 2 P)) :
    finrank F (relativeGenerators 2 (Residual.J 2 P) (Residual.T 2 P)) ≤ 2 := by
  let J := Residual.J 2 P
  let T := Residual.T 2 P
  let q := QuotientGroup.mk' T
  have ht : T ≤ J := elementaryCenter_le _ _
  let π := nextQuotient ht
  let N := relativeRepresentation T 2
  have hTT : elementaryCenter T 2=T := le_antisymm (elementaryCenter_le _ _) (fun t ht' =>
    ⟨ht',fun y hy => ht'.2.1 y hy.1,ht'.2.2⟩)
  obtain ⟨f,hf⟩ := regular_model hP hU hH
  let i : quotientFunctions (k := F) π ⟶ N := inflHom π f ≫ includeCoefficient ht hTT.ge
  have hi : Function.Bijective i.hom := by
    refine ⟨(Subgroup.inclusion_injective hTT.ge).comp hf.injective,?_⟩
    intro x
    let v : T := ⟨x.toMul.val,hTT.le x.toMul.property⟩
    obtain ⟨w,hw⟩ := hf.surjective (Additive.ofMul v)
    refine ⟨w,?_⟩
    change Additive.ofMul ((Subgroup.inclusion hTT.ge) (f.hom w).toMul) = x
    rw [hw]
    rfl
  have hk : π.ker = J.map q := by
    ext z
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective T z
    change QuotientGroup.mk' J g = 1 ↔ q g ∈ J.map q
    constructor
    · exact fun h => mem_map_of_mem q ((QuotientGroup.eq_one_iff g).mp h)
    · rintro ⟨a,ha,hag⟩
      apply (QuotientGroup.eq_one_iff _).mpr
      have hga : a⁻¹*g ∈ T := by
        apply (QuotientGroup.eq_one_iff _).mp
        change q (a⁻¹*g) = 1
        rw [map_mul,map_inv,hag,inv_mul_cancel]
      simpa only [mul_inv_cancel_left] using! J.mul_mem ha (ht hga)
  have hbound := (head_card_le_characters π.ker).trans
    (kernel_character_card_le_H1 π (nextQuotient_surjective ht) N i hi)
  rw [hk] at hbound
  have hEA : IsElementaryAt 2 T :=
    ⟨fun t h => h.2.2,fun x hx y hy => (hx.2.1 y hy.1).eq⟩
  have hcap : SmallDefect.ActorCapacity 2 P := fun S K hK => cap S.val S.property K hK
  have hc := SmallDefect.relative_cohomology_order_bound 2 hcap T T le_rfl hTT.le hEA ⟨E,hE⟩
  change Nat.card T * Nat.card (H1 N) ≤ Nat.card E * Nat.card (Residual.U 2 P) at hc
  rw [hsz,hU] at hc
  have hc4 : Nat.card (H1 N) ≤ 4 := Nat.le_of_mul_le_mul_left (by
    calc
      Nat.card T * Nat.card (H1 N) ≤ (2 * Nat.card T)*2 := hc
      _ = Nat.card T * 4 := by omega) Nat.card_pos
  have hpow := Module.natCard_eq_pow_finrank (K := F) (V := Additive (modPAbelianization 2 (J.map q)))
  rw [Nat.card_zmod] at hpow
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  change (2 : ℕ)^finrank F (Additive (modPAbelianization 2 (J.map q))) ≤ 2^2
  exact (hpow.symm.le.trans hbound).trans hc4

end MannTwo.KernelCharacters
end

namespace MannPeriodic.TwoCentralInvolutions
open Subgroup Module MannOdd MannOdd.RelativeCocycles PeriodicAutomorphismSequences.Elementary
universe u
variable {J : Type u} [Group J] [Finite J] (T : Subgroup J)
  (hT : T ≤ center J) (hT2 : ∀ t ∈ T, t ^ 2 = 1)
  {x y : J} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
  (hgen : closure (insert x (insert y (T : Set J))) = ⊤)
include hT hT2 hx hy hgen

theorem frattini_le_rotation : frattini J ≤ zpowers (x*y) := by
  let r := x*y
  let R := zpowers r
  have hx' : x⁻¹=x := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using! hx)
  have hy' : y⁻¹=y := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using! hy)
  have norm (g : J) (h : MulAut.conj g r = r⁻¹) : g ∈ (Subgroup.normalizer R) := by
    have hm : R.map (MulAut.conj g).toMonoidHom = R := by
      change (zpowers r).map (MulAut.conj g).toMonoidHom = zpowers r
      rw [MonoidHom.map_zpowers,show (MulAut.conj g).toMonoidHom r = r⁻¹ from h,zpowers_inv]
    intro w
    constructor
    · exact fun hw => hm ▸ mem_map_of_mem (MulAut.conj g).toMonoidHom hw
    · intro hw
      obtain ⟨a,ha,he⟩ := hm.ge hw
      exact (MulAut.conj g).injective he ▸ ha
  letI : R.Normal := normalizer_eq_top_iff.mp (top_unique (hgen ▸ (closure_le _).mpr (by
    rintro t (ht|ht|ht)
    · subst t
      apply norm
      change x*(x*y)*x⁻¹ = (x*y)⁻¹
      rw [←mul_assoc,←pow_two,hx,one_mul,mul_inv_rev,hy']
    · subst t
      apply norm
      change y*(x*y)*y⁻¹ = (x*y)⁻¹
      calc
        _ = y*x := by group
        _ = _ := by rw [mul_inv_rev,hy',hx']
    · intro b
      rw [show t*b*t⁻¹ = b from mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp (hT ht) b).symm] )))
  let Q := J ⧸ R
  let π := QuotientGroup.mk' R
  have sur := QuotientGroup.mk'_surjective R
  have eqxy : π x = π y := by
    have hr : π (x*y) = 1 := (QuotientGroup.eq_one_iff _).mpr (mem_zpowers r)
    rw [map_mul] at hr
    exact ((map_inv π x).symm.trans (congrArg π hx')).symm.trans (inv_eq_of_mul_eq_one_right hr)
  have Tcentral (t : J) (ht : t ∈ T) : π t ∈ center Q := by
    apply mem_center_iff.mpr
    intro q
    obtain ⟨b,rfl⟩ := sur q
    exact (show Commute b t from mem_center_iff.mp (hT ht) b).map π
  have xcentral : π x ∈ center Q := by
    let Z := (centralizer ({π x} : Set Q)).comap π
    have hor : (⊤ : Subgroup J) ≤ Z := hgen ▸ (closure_le _).mpr (by
      rintro t (ht|ht|ht)
      · subst t
        exact mem_centralizer_iff.mpr (by intro g hg; rw [Set.mem_singleton_iff.mp hg])
      · subst t
        change π y ∈ centralizer ({π x} : Set Q)
        rw [←eqxy]
        exact mem_centralizer_iff.mpr (by intro g hg; rw [Set.mem_singleton_iff.mp hg])
      · exact mem_centralizer_iff.mpr (fun b _ => mem_center_iff.mp (Tcentral t ht) b))
    apply mem_center_iff.mpr
    intro q
    obtain ⟨g,rfl⟩ := sur q
    exact (mem_centralizer_iff.mp (show π g ∈ centralizer ({π x} : Set Q) from hor (mem_top g))
      _ (Set.mem_singleton _)).symm
  let B := elementaryCenter (⊤ : Subgroup Q) 2
  have mem (z : J) (hz : π z ∈ center Q) (h2 : z ^ 2 = 1) : π z ∈ B :=
    ⟨mem_top _,fun g _ => (mem_center_iff.mp hz g).symm,by rw [←map_pow,h2,map_one]⟩
  have hall : (⊤ : Subgroup J) ≤ B.comap π := hgen ▸ (closure_le _).mpr (by
    rintro g (rfl|rfl|hg)
    · exact mem _ xcentral hx
    · exact mem _ (eqxy ▸ xcentral) hy
    · exact mem _ (Tcentral _ hg) (hT2 _ hg))
  have every (q : Q) : q ∈ B := by
    obtain ⟨a,rfl⟩ := sur q
    exact hall (mem_top a)
  letI : CommGroup Q := { (inferInstance : Group Q) with
    mul_comm := fun a b => ((every a).2.1 b (mem_top b)).eq }
  letI : Module (ZMod 2) (Additive Q) := AddCommGroup.zmodModule (fun z =>
    show z.toMul^2=1 from (every z.toMul).2.2)
  have h := frattini_le_comap_frattini_of_surjective sur
  rwa [elementary_frattini_eq_bot (p := 2) Q,MonoidHom.comap_bot,QuotientGroup.ker_mk'] at h

theorem card_inf_frattini_le_two : Nat.card (T ⊓ frattini J : Subgroup J) ≤ 2 := by
  let C := T ⊓ frattini J
  let R := zpowers (x*y)
  letI : IsCyclic R := R.isCyclic_iff_exists_zpowers_eq.mpr ⟨_,rfl⟩
  letI : IsCyclic C := Subgroup.isCyclic_of_le (show C ≤ R from
    inf_le_right.trans (frattini_le_rotation T hT hT2 hx hy hgen))
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  have h2 : g ^ 2 = 1 := Subtype.ext (hT2 _ g.property.1)
  exact hg ▸ Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h2)

theorem card_head_bound [T.Normal] :
    Nat.card T * Nat.card ((J ⧸ T) ⧸ frattini (J ⧸ T)) ≤ 2 * Nat.card (J ⧸ frattini J) := by
  let Φ := frattini J
  let W := T ⊔ Φ
  let π := QuotientGroup.mk' T
  let f := (QuotientGroup.mk' (frattini (J ⧸ T))).comp π
  have fs : Function.Surjective f := (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective T)
  have hWF : W ≤ f.ker := by
    apply sup_le
    · intro a ha
      change (QuotientGroup.mk' _) (π a) = 1
      rw [show π a = 1 from (QuotientGroup.eq_one_iff _).mpr ha,map_one]
    · intro a ha
      exact (QuotientGroup.eq_one_iff _).mpr
        (frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective T) ha)
  have small : Nat.card ((J ⧸ T) ⧸ frattini (J ⧸ T)) ≤ W.index := by
    have e : f.ker.index = Nat.card ((J ⧸ T) ⧸ frattini (J ⧸ T)) := by
      rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr fs,Subgroup.card_top]
    exact e ▸ Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (index_dvd_of_le hWF)
  have eq := card_sup_mul_card_inf T Φ (show T ≤ (Subgroup.normalizer Φ) from le_normalizer_of_normal)
  have bound := card_inf_frattini_le_two T hT hT2 hx hy hgen
  apply Nat.le_of_mul_le_mul_right (c := Nat.card Φ) _ Nat.card_pos
  change _ ≤ 2 * Φ.index * Nat.card Φ
  calc
    _ = (Nat.card T * Nat.card Φ) * Nat.card ((J ⧸ T) ⧸ frattini (J ⧸ T)) := by ring
    _ = (Nat.card W * Nat.card (T ⊓ Φ : Subgroup J)) * Nat.card ((J ⧸ T) ⧸ frattini (J ⧸ T)) := by rw [←eq]
    _ ≤ (Nat.card W * 2) * W.index := Nat.mul_le_mul (Nat.mul_le_mul_left _ bound) small
    _ = 2 * Φ.index * Nat.card Φ := by rw [mul_assoc 2,Φ.index_mul_card,←W.index_mul_card]; ring

theorem generator_rank_bound [T.Normal] (hJ : IsPGroup 2 J) (r : ℕ) (hr : Nat.card T = 2 ^ r) :
    r + finrank (ZMod 2) (Additive (modPAbelianization 2 (J ⧸ T))) ≤
      1 + finrank (ZMod 2) (Additive (modPAbelianization 2 J)) := by
  have head (G : Type u) [Group G] [Finite G] (h : IsPGroup 2 G) :
      Nat.card (G ⧸ frattini G) = 2 ^ finrank (ZMod 2) (Additive (modPAbelianization 2 G)) :=
    (Nat.card_congr (frattiniQuotientEquiv h).toEquiv).trans (by
      simpa only [Nat.card_zmod] using! Module.natCard_eq_pow_finrank (K := ZMod 2)
        (V := Additive (modPAbelianization 2 G)))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa only [pow_add,pow_one,←hr,←head J hJ,←head (J ⧸ T) (hJ.to_quotient T)] using
    card_head_bound T hT hT2 hx hy hgen

end MannPeriodic.TwoCentralInvolutions

namespace MannPeriodic.TwoCentralInvolutions
open Subgroup Module MannOdd MannOdd.RelativeCocycles MannOdd.ElementaryQuotients
open MannOdd.Thompson MannOdd.Transport

theorem thompson_two_generators {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (hd : finrank (ZMod 2) (relativeGenerators 2 (thompson 2 P) (elementaryCenter (thompson 2 P) 2)) = 2) :
    let J := thompson 2 P
    let T := elementaryCenter J 2
    ∃ (x y : J), x^2=1 ∧ y^2=1 ∧ closure (insert x (insert y (T.subgroupOf J : Set J))) = ⊤ := by
  classical
  let J := thompson 2 P
  let T := elementaryCenter J 2
  let V := relativeGenerators 2 J T
  let π := generatorProjection 2 J T
  letI : FiniteDimensional (ZMod 2) V := inferInstanceAs
    (FiniteDimensional (ZMod 2) (Additive (PeriodicAutomorphismSequences.Elementary.modPAbelianization 2 (J.map (QuotientGroup.mk' T)))))
  obtain ⟨b,hb⟩ := exists_basis_from_maxima π (generatorProjection_surjective 2 J T)
  choose z E hE hz hv using hb
  let e : Fin (finrank (ZMod 2) V) ≃ Fin 2 := finCongr hd
  let g (i : Fin 2) := z (e.symm i)
  have gen := SmallDefect.basis_lifts_generate 2 (b.reindex e) (MulEquiv.refl (Multiplicative V))
    (fun i => π (g i)) (fun i => by rw [Basis.reindex_apply]; exact hv (e.symm i))
  have root (i : Fin 2) : g i ^ 2 = 1 := Subtype.ext ((hE (e.symm i)).1.1 _ (hz (e.symm i)))
  let R := closure (insert (g 0) (insert (g 1) (T.subgroupOf J : Set J)))
  have gcc (i : Fin 2) : g i ∈ R := by fin_cases i <;> apply Subgroup.subset_closure <;> simp
  refine ⟨g 0,g 1,root 0,root 1,?_⟩
  have hR : R.map π = ⊤ := top_unique (gen ▸ (closure_le _).mpr (by
    rintro _ ⟨i,rfl⟩
    exact mem_map_of_mem π (gcc i)))
  let X := R.map J.subtype
  have hback : X.subgroupOf J = R := Subgroup.comap_map_eq_self_of_injective J.subtype_injective _
  have hle : X ≤ J := fun _ ⟨a,_,h⟩ => h ▸ a.property
  have hTX : T ≤ X := fun a ha => ⟨⟨a,ha.1⟩,Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha)),rfl⟩
  change R = ⊤
  apply Classical.byContradiction
  intro hn
  have hne : X ≠ J := fun h => hn (hback.symm.trans (h ▸ J.subgroupOf_self))
  exact generatorProjection_proper hP J T X hTX (lt_of_le_of_ne hle hne) (hback ▸ hR)

end MannPeriodic.TwoCentralInvolutions

noncomputable section
namespace MannTwo.CollisionEnd
open Module CategoryTheory groupCohomology Subgroup MannOdd MannOdd.Transport MannOdd.StrictTransport
open MannOdd.RelativeCocycles MannOdd.Restriction PeriodicAutomorphismSequences.Elementary MannOdd.ElementaryQuotients
open MannPeriodic MannPeriodic.Residual MannTwo.TraceGeometry MannTwo.CollisionTrace
open MannTwo.DetectedTrace MannTwo.PhaseTrace MannPeriodic.TwoFixedLine
variable {P : Type} [Group P] [Finite P]

private abbrev k := ZMod 2

private theorem head_rank_le_of_surjective {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    (f : A →* B) (hf : Function.Surjective f) :
    finrank k (Additive (modPAbelianization 2 B)) ≤ finrank k (Additive (modPAbelianization 2 A)) := by
  let L := (ScalarShears.mapHead 2 f).toAdditive.toZModLinearMap 2
  have hs : Function.Surjective L := by
    intro x
    obtain ⟨b,hb⟩ := modPProjection_surjective 2 B x.toMul
    obtain ⟨a,ha⟩ := hf b
    refine ⟨Additive.ofMul (modPProjection 2 A a),?_⟩
    exact congrArg Additive.ofMul ((ScalarShears.mapHead_projection 2 f a).trans
      ((congrArg (modPProjection 2 B) ha).trans hb))
  have H := LinearMap.finrank_range_le L
  rwa [LinearMap.range_eq_top.mpr hs,finrank_top] at H

theorem relative_rank_le_quotient (J T : Subgroup P) [J.Normal] [T.Normal] :
    finrank k (relativeGenerators 2 J T) ≤ finrank k (Additive (modPAbelianization 2 (J ⧸ T.subgroupOf J))) := by
  let q := QuotientGroup.mk' T
  let g := q.subgroupMap J
  have hk : T.subgroupOf J ≤ g.ker := by
    intro j hj
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff j.val).mpr hj
  let h := QuotientGroup.lift (T.subgroupOf J) g hk
  apply head_rank_le_of_surjective h
  intro y
  obtain ⟨j,hj⟩ := q.subgroupMap_surjective J y
  exact ⟨QuotientGroup.mk' (T.subgroupOf J) j,hj⟩

theorem regular_coefficient_card (hP : IsPGroup 2 P) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank k (H1 (Thompson.thompsonRep 2 P)) = 0) :
    Nat.card (T 2 P) = 2 ^ Nat.card (P ⧸ J 2 P) := by
  obtain ⟨i,hi⟩ := RegularTrace.regular_model hP hU hH
  have hc := (Nat.card_congr (Equiv.ofBijective i.hom hi)).symm
  change Nat.card (T 2 P) = Nat.card ((P ⧸ J 2 P) → k) at hc
  simpa only [Nat.card_fun,Nat.card_zmod] using! hc

theorem no_collision (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank k (H1 (Thompson.thompsonRep 2 P)) = 0)
    (A : LiftedActors 2 P) {E F : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P)
    (hF : F ∈ MaximumElementaryAt 2 P)
    (heq : A.D ⊔ E.map MulAut.conj = A.D ⊔ F.map MulAut.conj)
    (common : E ⊓ traceSubgroup (J 2 P) = T 2 P ⊓ traceSubgroup (J 2 P)) : E = F := by
  by_contra hne
  let J₀ := J 2 P
  let T₀ := T 2 P
  let S := T₀.subgroupOf J₀
  have hmany : ¬ Subsingleton (MaximumElementaryAt 2 P) := fun hs =>
    hne (congrArg Subtype.val (hs.elim (⟨E,hE⟩ : MaximumElementaryAt 2 P) ⟨F,hF⟩))
  obtain ⟨_,_,hcard⟩ := maximum_order_at_collision hP cap hnc hU hH A hE hF hne heq common
  have lo := two_le_thompson_generator_rank hP hmany
  have hi := KernelCharacters.relative_generator_rank_le_two hP cap hU hH E hE hcard
  obtain ⟨x,y,hx,hy,hgen⟩ := TwoCentralInvolutions.thompson_two_generators hP (le_antisymm hi lo)
  have ht : T₀ ≤ J₀ := elementaryCenter_le _ _
  have hS : S ≤ center J₀ := fun t h => mem_center_iff.mpr (fun a => Subtype.ext
    (show a.val*t.val=t.val*a.val from (h.2.1 a a.property).symm))
  have hS2 : ∀ t ∈ S, t^2=1 := fun t h => Subtype.ext h.2.2
  have hs : Nat.card S = 2 ^ Nat.card (P ⧸ J₀) := (Nat.card_congr
    (subgroupOfEquivOfLe ht).toEquiv).trans (regular_coefficient_card hP hU hH)
  have b := TwoCentralInvolutions.generator_rank_bound S hS hS2 hx hy hgen (hP.to_subgroup J₀) _ hs
  have z := head_rank_at_collision hP cap hnc hU hH A hE hF hne heq
  have h2 := lo.trans (relative_rank_le_quotient J₀ T₀)
  change Nat.card (P ⧸ J₀) + finrank k (Additive (modPAbelianization 2 (J₀ ⧸ S))) ≤
    1 + finrank k (Additive (modPAbelianization 2 J₀)) at b
  change 2 ≤ finrank k (Additive (modPAbelianization 2 (J₀ ⧸ S))) at h2
  change finrank k (Additive (modPAbelianization 2 J₀)) ≤ Nat.card (P ⧸ J₀) at z
  omega

theorem regular_transfer (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hmany : ¬ Subsingleton (MaximumElementaryAt 2 P)) (hnc : ¬ IsCyclic (P ⧸ J 2 P))
    (hU : Nat.card (U 2 P) = 2) (hH : finrank k (H1 (Thompson.thompsonRep 2 P)) = 0)
    (common : ∀ E ∈ MaximumElementaryAt 2 P,
      E ⊓ traceSubgroup (J 2 P) = T 2 P ⊓ traceSubgroup (J 2 P)) : FrattiniTransfer 2 P := by
  obtain ⟨A⟩ := RegularTransfer.exists_actor hP cap hmany hnc hU hH
  let σ (E : MaximumElementaryAt 2 P) : MaximumElementaryAt 2 (MulAut P) :=
    ⟨A.D ⊔ E.val.map MulAut.conj,(RegularTransfer.maximum_product hP cap hnc hU hH A _ E.property).1⟩
  refine ⟨A.D,σ,?_,fun _ => rfl⟩
  intro E F he
  exact Subtype.ext (no_collision hP cap hnc hU hH A E.property F.property (congrArg Subtype.val he)
    (common _ E.property))

universe u
variable {ι : Type u}

theorem at_most_one_maximum [Finite ι] (C : MannPeriodic.Cycle.{u,0} ι)
    (hP : ∀ i, IsPGroup 2 (C.Phase i)) (hSoc : ∀ i, U 2 (C.Phase i) ≤ frattini (C.Phase i))
    (cap : ∀ i, RankCap 2 (C.Phase i))
    (kind : ∀ i, Nonempty (FixedLine 2 (C.Phase i)) ∨ Moves (C.Phase i) ∨
      ThompsonEquality (C.Phase i) ∨ (RegularPhase (C.Phase i) ∧ J 2 (C.Phase i) ≤ frattini (C.Phase i)))
    (zero : ∀ i, C.stablePhase i = ⊥)
    (i : ι) {E F : Subgroup (C.Phase i)}
    (hE : E ∈ MaximumElementaryAt 2 (C.Phase i)) (hF : F ∈ MaximumElementaryAt 2 (C.Phase i))
    (family : (E ≤ frattini (C.Phase i) ∧ F ≤ frattini (C.Phase i)) ∨
      ∃ w ∈ E, w ∈ F ∧ w ∉ frattini (C.Phase i)) : E=F := by
  have htype (j : ι) : Nonempty (FixedLine 2 (C.Phase j)) ∨ Moves (C.Phase j) ∨
      ThompsonEquality (C.Phase j) ∨ RegularPhase (C.Phase j) := by
    rcases kind j with hf | hm | hc | ⟨hr,_⟩
    · exact Or.inl hf
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hr))
  apply DetectedTrace.at_most_one_maximum_of_transfer C hP hSoc cap _ zero i hE hF family
  intro j
  rcases kind j with hf | hm | he | ⟨⟨many,ncyc,hu,hh⟩,hinside⟩
  · exact Or.inl hf
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr (EqualCohomology.thompson_transfer_of_eq (cap j) he))
  · exact Or.inr (Or.inr (regular_transfer (hP j) (cap j) many ncyc hu hh
      (fun S hS => inside_trace C hP hSoc cap htype zero j hinside hS)))

end MannTwo.CollisionEnd
end

noncomputable section
namespace MannPeriodic.TwoScalarActors
open Module groupCohomology Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles
open MannOdd.StrictTransport MannPeriodic.Residual
variable {P : Type} [Group P] [Finite P]

private abbrev k := ZMod 2

private abbrev M (P : Type) [Group P] := Thompson.thompsonRep 2 P

def ScalarLifts (χ : J 2 P →* Multiplicative k) : Prop :=
  ∀ z : (M P).ρ.invariants, ∃ d : P → M P,
    (∀ x y,d (x*y) = d x+(M P).ρ (QuotientGroup.mk' (J 2 P) x) (d y)) ∧
    ∀ j : J 2 P, d j.val=(χ j).toAdd • (z : M P)

omit [Finite P] in
private theorem self_socle : elementaryCenter (T 2 P) 2 = T 2 P :=
  le_antisymm (elementaryCenter_le _ _) fun _ hx => ⟨hx,fun _ hy => hx.2.1 _ hy.1,hx.2.2⟩

omit [Finite P] in
private theorem realize (χ : J 2 P →* Multiplicative k)
    (hk : ∀ j : J 2 P, j.val ∈ T 2 P → χ j=1) (lifts : ScalarLifts χ) (z : (M P).ρ.invariants) :
    ∃ β ∈ relativeGroup (T 2 P) 2,
      ∀ j : J 2 P, β j.val*j.val⁻¹=(((χ j).toAdd • (z : M P)).toMul : T 2 P).val := by
  obtain ⟨d,hd,hr⟩ := lifts z
  let δ (g : P) : T 2 P := (d g).toMul
  have hc (g h : P) : δ (g*h) = δ g*MulAut.conjNormal g (δ h) := congrArg Additive.toMul (hd g h)
  have kill (t : T 2 P) : δ t.val=1 := by
    let j : J 2 P := ⟨t.val,t.property.1⟩
    apply Additive.ofMul.injective
    change d j.val=0
    rw [hr j,hk j t.property]
    exact zero_smul k _
  let b (g:P) := (δ g).val*g
  have hmul (g h:P) : b (g*h)=b g*b h := by
    change (δ (g*h)).val*(g*h)=(δ g).val*g*((δ h).val*h)
    rw [hc,Subgroup.coe_mul,MulAut.conjNormal_apply]
    group
  have hs (g:P) : b (b g)=g := by
    rw [show b g=(δ g).val*g from rfl,hmul]
    change (δ (δ g).val).val*(δ g).val*((δ g).val*g)=g
    rw [kill,Subgroup.coe_one,one_mul,←mul_assoc,←pow_two,(δ g).property.2.2,one_mul]
  let β : MulAut P := {toFun := b,invFun := b,left_inv := hs,right_inv := hs,map_mul' := hmul}
  have dis (g:P) : β g*g⁻¹=(δ g).val := mul_inv_cancel_right _ _
  refine ⟨β,(mem_relativeGroup_iff _ _ _).mpr ⟨?_,?_⟩,?_⟩
  · intro t ht
    change (δ t).val*t=t
    rw [kill ⟨t,ht⟩,Subgroup.coe_one,one_mul]
  · intro g
    rw [self_socle,dis]; exact (δ g).property
  · intro j
    rw [dis]; exact congrArg (fun a : M P => (a.toMul : T 2 P).val) (hr j)

omit [Finite P] in
private theorem commutes_inner (a : MulAut P) (g : P) (h : a g*g⁻¹ ∈ U 2 P) :
    Commute a (MulAut.conj g) := by
  apply DFunLike.ext
  intro y
  change a (g*y*g⁻¹)=g*a y*g⁻¹
  rw [map_mul,map_mul,map_inv]
  let u := a g*g⁻¹
  have hcen : Commute u (g*a y*g⁻¹) := h.2.1 _ (mem_top _)
  rw [show a g=u*g from (inv_mul_cancel_right _ _).symm]
  calc
    _ = u*(g*a y*g⁻¹)*u⁻¹ := by group
    _ = _ := mul_inv_eq_iff_eq_mul.mpr hcen.eq

theorem order_of_all_lifts (χ : J 2 P →* Multiplicative k) (hsur : Function.Surjective χ)
    (hk : ∀ j : J 2 P, j.val ∈ T 2 P → χ j=1) (lifts : ScalarLifts χ) :
    ∃ (E : MaximumElementaryAt 2 P) (K : Subgroup (MulAut P)), IsElementaryAt 2 K ∧
      Nat.card E.val * Nat.card (H1 (M P)) ≤ Nat.card K := by
  classical
  have det : ∃ (E : MaximumElementaryAt 2 P) (x : E.val), χ ((inclusion (Thompson.maximum_le E.property)) x) ≠ 1 := by
    by_contra! hh
    have hin : J 2 P ≤ χ.ker.map (J 2 P).subtype := sSup_le fun F hF x hx =>
      ⟨⟨x,Thompson.maximum_le hF hx⟩,hh ⟨F,hF⟩ ⟨x,hx⟩,rfl⟩
    obtain ⟨j,hj⟩ := hsur (Multiplicative.ofAdd 1)
    obtain ⟨v,hv,he⟩ := hin j.property
    have eq : v=j := Subtype.ext he
    have hh' : χ j=1 := eq ▸ hv
    exact (one_ne_zero : (1:k)≠0) (congrArg Multiplicative.toAdd (hj.symm.trans hh'))
  obtain ⟨E,x,hcx⟩ := det
  let x' : J 2 P := inclusion (Thompson.maximum_le E.property) x
  have hc1 : (χ x').toAdd=(1:k) := by
    have binary (c:k) : c=0 ∨ c=1 := by fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl
    exact (binary _).resolve_left fun hz => hcx (Multiplicative.toAdd.injective hz)
  let F := relativeGroup (J 2 P) 2
  let F₁ := relativeGroup (T 2 P) 2
  let I := E.val.map (MulAut.conj : P →* MulAut P)
  let L := F₁ ⊓ centralizer (I : Set (MulAut P))
  let H := F ⊔ I
  let K := L ⊔ I
  have F₁e := RankDropGeometry.elementary_relative (p:=2) (T 2 P)
  have Le : IsElementaryAt 2 L := ⟨fun a ha => F₁e.1 _ ha.1,fun a ha b hb => F₁e.2 _ ha.1 _ hb.1⟩
  have Ke : IsElementaryAt 2 K := elementary_sup_of_commuting Le (elementary_map _ E.property.1)
    (fun a ha b hb => (Subgroup.mem_centralizer_iff.mp ha.2 b hb).symm)
  have f₁ : F ≤ F₁ := by
    intro a ha
    obtain ⟨h,d⟩ := (mem_relativeGroup_iff _ _ a).mp ha
    apply (mem_relativeGroup_iff _ _ a).mpr
    exact ⟨fun b hb => h _ hb.1,fun g => (self_socle (P:=P)).symm ▸ d g⟩
  have hcF : ∀ a∈F, ∀ b∈I, Commute a b := by
    rintro a ha _ ⟨b,hb,rfl⟩
    exact relativeGroup_commute_inner (J 2 P) 2 ha (Thompson.maximum_le E.property hb)
  have hFK : F ≤ L := fun a ha => ⟨f₁ ha,mem_centralizer_iff.mpr (fun b hb => (hcF a ha b hb).symm)⟩
  have hHK : H ≤ K := sup_le_sup_right hFK I
  have hfix : H ≤ MulAction.stabilizer (MulAut P) x.val := sup_le
    (fun a ha => ((mem_relativeGroup_iff _ _ a).mp ha).1 _ (Thompson.maximum_le E.property x.property))
    (by
      rintro _ ⟨b,hb,rfl⟩
      change b*x.val*b⁻¹=x.val
      exact mul_inv_eq_iff_eq_mul.mpr (E.property.1.2 _ hb _ x.property))
  choose α hα hres using realize χ hk lifts
  have hαL (z : (M P).ρ.invariants) : α z ∈ L := by
    refine ⟨hα z,mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨b,hb,rfl⟩
    let j : J 2 P := ⟨b,Thompson.maximum_le E.property hb⟩
    apply (commutes_inner _ _ ?_).symm
    rw [hres z j]
    let v : (M P).ρ.invariants := (χ j).toAdd • z
    exact ((relativeInvariantsEquiv (J 2 P) 2 Thompson.centralRoots_le_thompson) v).property
  have detz (z : (M P).ρ.invariants) : α z x.val=(z.val.toMul : T 2 P).val*x.val := by
    apply mul_inv_eq_iff_eq_mul.mp
    have h := hres z x'
    rw [hc1,one_smul] at h
    exact h
  let map : (M P).ρ.invariants × H → K := fun v =>
    ⟨α v.1 * v.2.val,K.mul_mem (mem_sup_left (hαL _)) (hHK v.2.property)⟩
  have inj : Function.Injective map := by
    rintro ⟨u,a⟩ ⟨v,b⟩ he
    have eq : α u*a.val = α v*b.val := congrArg Subtype.val he
    have hv := DFunLike.congr_fun eq x.val
    change α u (a.val x.val)=α v (b.val x.val) at hv
    rw [show a.val x.val=x.val from hfix a.property,show b.val x.val=x.val from hfix b.property,
      detz,detz] at hv
    have huv : u=v := Subtype.ext (Additive.toMul.injective (Subtype.ext (mul_right_cancel hv)))
    subst v
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
  have bd := Nat.card_le_card_of_injective map inj
  rw [Nat.card_prod,Nat.card_congr (relativeInvariantsEquiv (J 2 P) 2 Thompson.centralRoots_le_thompson)] at bd
  have cnt := card_relative_sup_innerImage (J 2 P) E.val 2 (Thompson.maximum_le E.property)
    (elementaryCenter_le_maximum E.property (Thompson.maximum_le E.property)) E.property.1.1
  rw [Nat.card_congr (centerPartEquiv E.val E.property),card_crossedH1_eq_card_relativeH1] at cnt
  exact ⟨E,K,Ke,cnt.symm.le.trans ((Nat.mul_comm _ _).le.trans bd)⟩

theorem no_positive_H1_of_all_lifts (hP : IsPGroup 2 P) (hmany : ¬Subsingleton (MaximumElementaryAt 2 P))
    (cap : RankCap 2 P) (h1 : 0 < finrank k (H1 (M P)))
    (lifts : ∀ χ : J 2 P →* Multiplicative k, (∀ g (j : J 2 P),χ (MulAut.conjNormal g j)=χ j) →
      ScalarLifts χ) : False := by
  obtain ⟨χ,sur,inv,kill⟩ := LiftedCharacter.exists_character hP hmany
  obtain ⟨E,K,hK,hL⟩ := order_of_all_lifts χ sur kill (lifts χ inv)
  have hcap := cap E.val E.property K hK
  have hcard : 1 < Nat.card (H1 (M P)) := by
    rw [Module.natCard_eq_pow_finrank (K:=k),Nat.card_zmod]
    exact one_lt_pow₀ (by decide) h1.ne'
  exact (not_lt_of_ge (hL.trans hcap)) ((Nat.lt_mul_iff_one_lt_right Nat.card_pos).mpr hcard)

end MannPeriodic.TwoScalarActors
end

namespace MannPeriodic.TwoSyzygy
open CategoryTheory Module groupCohomology MannOdd.Restriction
noncomputable section
variable {k Q : Type} [Field k] [Group Q] [Fintype Q]

private theorem scalar_data {B : Rep k Q} [FiniteDimensional k B] (z : cocycles₁ B)
    (hz : Submodule.span k (Set.range fun g => z g) = ⊤) (hd : finrank k B + 1 = Nat.card Q)
    (β : cocycles₂ (Rep.trivial k Q k)) (hβ : β (1,1) = 0) :
    ∃ d : Q → B →ₗ[k] k, (∀ g h, d g (z h) = β (g,h)) ∧
      ∀ g h x, d (g*h) x = d g (B.ρ h x) + d h x := by
  classical
  obtain ⟨b,hb⟩ := cocycle_basis z hz hd
  let d (g : Q) := b.constr k (fun h => β (g,h.val))
  have de (g h : Q) : d g (z h) = β (g,h) := by
    by_cases h1 : h = 1
    · subst h
      rw [cocycles₁_map_one,map_zero,cocycles₂_map_one_snd,hβ]
      exact (map_zero _).symm
    · rw [← hb ⟨h,h1⟩]
      exact b.constr_basis k _ _
  refine ⟨d,de, fun g h x => ?_⟩
  have eq : d (g*h) = (d g).comp (B.ρ h) + d h := by
    apply b.ext
    intro t
    rw [hb,LinearMap.add_apply,LinearMap.comp_apply]
    have zh : B.ρ h (z t.val) = z (h*t.val) - z h :=
      eq_sub_of_add_eq ((mem_cocycles₁_iff _).mp z.property h t.val).symm
    rw [zh, map_sub,de,de,de,de]
    have e := (mem_cocycles₂_iff _).mp β.property g h t.val
    change β (g*h,t.val) + β (g,h) = β (h,t.val) + β (g,h*t.val) at e
    rw [eq_sub_of_add_eq e]
    abel
  exact DFunLike.congr_fun eq x

private def delta {X : Type} [AddCommGroup X] [Module k X] : X →ₗ[k] (Q → X) :=
  by classical exact LinearMap.single k (fun _ : Q => X) (1 : Q)

private theorem translate_delta_sum {X : Type} [AddCommGroup X] [Module k X] (v : cofree k Q X) :
    ∑ x : Q, (cofree k Q X).ρ x⁻¹ (delta (k := k) (Q := Q) (v x)) = v := by
  classical
  funext y
  change (∑ x : Q, (fun t : Q => (delta (k := k) (Q := Q) (v x)) (t*x⁻¹))) y = v y
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single y]
  · simp [delta]
  · intro b _ hby
    have ne : y*b⁻¹ ≠ 1 := fun e => hby (mul_inv_eq_one.mp e).symm
    simp [delta,Pi.single_eq_of_ne ne]
  · simp

set_option backward.isDefEq.respectTransparency false in
private theorem free_primitive {X : Type} [AddCommGroup X] [Module k X] {B : Rep k Q}
    (p : cofree k Q X ⟶ B) (d : Q → B →ₗ[k] k)
    (hd : ∀ g h x, d (g*h) x = d g (B.ρ h x) + d h x) :
    ∃ L : cofree k Q X →ₗ[k] k, ∀ g v, L ((cofree k Q X).ρ g v) = d g (p.hom v) + L v := by
  classical
  let F := cofree k Q X
  let L : F →ₗ[k] k := ∑ x : Q, (d x⁻¹).comp (p.hom.toLinearMap.comp ((delta (k := k) (Q := Q)).comp (LinearMap.proj x)))
  have eval (v : F) : L v = ∑ x : Q, d x⁻¹ (p.hom (delta (k := k) (Q := Q) (v x))) := by
    simp only [L,LinearMap.sum_apply,LinearMap.comp_apply]
    rfl
  refine ⟨L,fun g v => ?_⟩
  rw [eval,eval]
  change ∑ x : Q, d x⁻¹ (p.hom (delta (k := k) (Q := Q) (v (x*g)))) = _
  let f (x : Q) := d (g*x⁻¹) (p.hom (delta (k := k) (Q := Q) (v x)))
  calc
    _ = ∑ x : Q, f (x*g) := by simp [f]
    _ = ∑ x : Q, f x := Function.Bijective.sum_comp (Group.mulRight_bijective g) f
    _ = (∑ x : Q, d g (B.ρ x⁻¹ (p.hom (delta (k := k) (Q := Q) (v x))))) + ∑ x : Q, d x⁻¹ (p.hom (delta (k := k) (Q := Q) (v x))) := by
      simp only [f,hd,Finset.sum_add_distrib]
    _ = _ := by
      simp_rw [← Rep.hom_comm_apply,← map_sum,translate_delta_sum]

theorem universal_two_class {X : Type} [AddCommGroup X] [Module k X]
    {A B : Rep k Q} [FiniteDimensional k B] (i : A ⟶ cofree k Q X) (hi : Function.Injective i.hom)
    (p : cofree k Q X ⟶ B) (hp : Function.Surjective p.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker p.hom.toLinearMap)
    (z : cocycles₁ B) (hz : Submodule.span k (Set.range (fun g => z g)) = ⊤)
    (hd : finrank k B + 1 = Nat.card Q) :
    ∃ e : cocycles₂ A, ∀ β : cocycles₂ (Rep.trivial k Q k), β (1,1) = 0 →
      ∃ f : A ⟶ Rep.trivial k Q k, H2π _ β = groupCohomology.map (MonoidHom.id Q) f 2 (H2π A e) := by
  classical
  let F := cofree k Q X
  choose v pv using (fun g => hp (z g))
  have lift (g h : Q) : F.ρ g (v h) - v (g*h) + v g ∈ LinearMap.range i.hom.toLinearMap := by
    rw [hex,LinearMap.mem_ker]
    change p.hom (F.ρ g (v h) - v (g*h) + v g) = 0
    have zh : z (g*h) = B.ρ g (z h) + z g := (mem_cocycles₁_iff _).mp z.property g h
    rw [map_add,map_sub,Rep.hom_comm_apply,pv,pv,pv,zh]
    abel
  choose w iw using lift
  have iw' (g h : Q) : i.hom (w g h) = F.ρ g (v h) - v (g*h) + v g := iw g h
  let e : cocycles₂ A := ⟨fun gh => w gh.1 gh.2, (mem_cocycles₂_iff _).mpr (fun g h t => by
    apply hi
    change i.hom (w (g*h) t + w g h) = i.hom (A.ρ g (w h t) + w g (h*t))
    simp only [map_add, Rep.hom_comm_apply, iw', map_sub, map_mul,mul_apply_eq_comp]
    rw [mul_assoc]
    abel)⟩
  refine ⟨e,fun β hβ => ?_⟩
  obtain ⟨d,de,dadd⟩ := scalar_data z hz hd β hβ
  obtain ⟨L,hL⟩ := free_primitive p d dadd
  have pi0 (x : A) : p.hom (i.hom x) = 0 :=
    show i.hom x ∈ LinearMap.ker p.hom.toLinearMap from hex ▸ (show i.hom x ∈ LinearMap.range i.hom.toLinearMap from ⟨x,rfl⟩)
  let f : A ⟶ Rep.trivial k Q k := {
    hom'.toLinearMap := (L.comp i.hom.toLinearMap)
    hom'.isIntertwining' := fun g => by
      ext x
      change L (i.hom (A.ρ g x)) = L (i.hom x)
      rw [Rep.hom_comm_apply,hL,pi0,map_zero,zero_add] }
  refine ⟨f,?_⟩
  refine Eq.trans (b := H2π _ (mapCocycles₂ (MonoidHom.id Q) f e)) ?_
    (H2π_comp_map_apply (MonoidHom.id Q) f e).symm
  apply eq_of_sub_eq_zero
  rw [← map_sub]
  apply (H2π_eq_zero_iff _).mpr
  refine ⟨fun g => -L (v g), funext fun (gh : Q × Q) => ?_⟩
  rcases gh with ⟨g,h⟩
  change -L (v h) - -L (v (g*h)) + -L (v g) = β (g,h) - L (i.hom (w g h))
  rw [iw',map_add,map_sub,hL,pv,de]
  abel

end
end MannPeriodic.TwoSyzygy

namespace MannPeriodic.TwoScalarLifts
open CategoryTheory Module groupCohomology MannOdd MannOdd.Restriction
open MannOdd.RelativeCocycles MannPeriodic.Residual
noncomputable section

abbrev k := ZMod 2

variable {Q : Type} [Group Q] [Finite Q]

private def scalarInclusion (A : Rep k Q) (v : A.ρ.invariants) : Rep.trivial k Q k ⟶ A where
  hom'.toLinearMap := ((LinearMap.id (R := k) (M := k)).smulRight v.val)
  hom'.isIntertwining' g := by

    apply LinearMap.ext
    intro a
    change a • v.val = A.ρ g (a • v.val)
    rw [map_smul,v.property]

private theorem projection_kills (hQ : IsPGroup 2 Q) (hnc : ¬ IsCyclic Q) (A : Rep k Q)
    [FiniteDimensional k A] (h1 : finrank k (H1 A) = 1) (f : A ⟶ Rep.trivial k Q k)
    (v : A.ρ.invariants) : f.hom v.val = 0 := by
  classical
  letI : FiniteDimensional k (H1 A) := FiniteDimensional.of_finrank_eq_succ h1
  letI : Finite (H1 A) := Module.finite_of_finite k
  by_contra n
  let s := scalarInclusion A v
  let lift (χ : cocycles₁ (Rep.trivial k Q k)) : cocycles₁ A :=
    mapCocycles₁ (MonoidHom.id Q) s χ
  have inj : Function.Injective (fun χ => H1π A (lift χ)) := by
    intro χ ψ he
    change H1π A (lift χ) = H1π A (lift ψ) at he
    have hz : H1π A (lift χ - lift ψ) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨b,hb⟩ := (H1π_eq_zero_iff _).mp hz
    apply cocycles₁_ext
    intro g
    have hx := congrArg f.hom (congrFun hb g)
    change f.hom (A.ρ g b - b) = f.hom (χ g • v.val - ψ g • v.val) at hx
    rw [map_sub,Rep.hom_comm_apply,map_sub,map_smul,map_smul] at hx
    change f.hom b - f.hom b = χ g * f.hom v.val - ψ g * f.hom v.val at hx
    rw [sub_self] at hx
    exact mul_right_cancel₀ n (sub_eq_zero.mp hx.symm)
  have h := (MannTwo.RegularCharacter.four_le_character_card hQ hnc).trans (Nat.card_le_card_of_injective _ inj)
  change 4 ≤ Nat.card (H1 A) at h
  rw [Module.natCard_eq_pow_finrank (K := k), Nat.card_zmod,h1,pow_one] at h
  omega

private theorem square_zero_dim_one {V : Type} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (d : V →ₗ[k] V) (h : finrank k V ≤ 1)
    (sq : ∀ x, d (d x) = 0) (x : V) : d x = 0 := by
  by_contra ne
  letI : Nontrivial V := ⟨⟨d x,0,ne⟩⟩
  have pos : 0 < finrank k V := finrank_pos_iff.mpr inferInstance
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_ne_zero' (d x) ne).mp (show finrank k V = 1 by omega) x
  have eq := congrArg d hr
  rw [map_smul,sq,smul_zero] at eq
  exact ne eq.symm

private theorem scalar_boundaries (hQ : IsPGroup 2 Q) (hnc : ¬ IsCyclic Q) (A : Rep k Q)
    [FiniteDimensional k A] [FiniteDimensional k (H2 A)] (h1 : finrank k (H1 A) = 1)
    (h2 : finrank k (H2 A) ≤ 1) (e : cocycles₂ A)
    (univ : ∀ β : cocycles₂ (Rep.trivial k Q k), β (1,1) = 0 →
      ∃ f : A ⟶ Rep.trivial k Q k, H2π _ β = groupCohomology.map (MonoidHom.id Q) f 2 (H2π A e))
    (v : A.ρ.invariants) (β : cocycles₂ (Rep.trivial k Q k)) (hb : β (1,1) = 0) :
    (fun g : Q × Q => β g • v.val) ∈ coboundaries₂ A := by
  obtain ⟨f,hf⟩ := univ β hb
  let s := scalarInclusion A v
  let j := f ≫ s
  let D := (groupCohomology.map (MonoidHom.id Q) j 2).hom
  have hfv := projection_kills hQ hnc A h1 f v
  have rep (x : cocycles₂ A) : D (H2π A x) = H2π A (mapCocycles₂ (MonoidHom.id Q) j x) :=
    H2π_comp_map_apply _ _ _
  have square (x : H2 A) : D (D x) = 0 := by
    obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective (H2π A)).mp inferInstance x
    rw [rep,rep]
    have zero : mapCocycles₂ (MonoidHom.id Q) j (mapCocycles₂ (MonoidHom.id Q) j a) = 0 := by
      apply cocycles₂_ext
      intro g h
      change f.hom (f.hom (a (g,h)) • v.val) • v.val = 0
      rw [map_smul,hfv,smul_zero,zero_smul]
    rw [zero,map_zero]
  have hz : H2π A (mapCocycles₂ (MonoidHom.id Q) s β) = 0 := by
    calc
      _ = groupCohomology.map (MonoidHom.id Q) s 2 (H2π _ β) := (H2π_comp_map_apply _ _ _).symm
      _ = D (H2π A e) := by
        rw [hf]
        exact congrArg (fun m : H2 A ⟶ H2 A => m (H2π A e)) (groupCohomology.map_id_comp f s 2).symm
      _ = 0 := square_zero_dim_one D h2 square _
  exact (H2π_eq_zero_iff _).mp hz

theorem q_add_one_boundaries (hQ : IsPGroup 2 Q) (hnc : ¬ IsCyclic Q) (A : Rep k Q)
    [FiniteDimensional k A] (hu : finrank k A.ρ.invariants = 2)
    (h1 : finrank k (H1 A) = 1) (ht : finrank k A = Nat.card Q + 1) (v : A.ρ.invariants)
    (β : cocycles₂ (Rep.trivial k Q k)) (hβ : β (1,1) = 0) :
    (fun g : Q × Q => β g • v.val) ∈ coboundaries₂ A := by
  classical
  letI := Fintype.ofFinite Q
  letI : FiniteDimensional k (H2 A) := Module.Finite.of_surjective (H2π A).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  letI : Nontrivial Q := not_subsingleton_iff_nontrivial.mp fun h => hnc inferInstance
  have h2 := (SmallDefect.small_module_second_le_first hQ A Finite.one_lt_card
    (by rw [h1,hu]; decide) ht.le).2.2.trans_eq h1
  let F := cofree k Q A.ρ.invariants
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (Q → A.ρ.invariants))
  have dim : finrank k F = Nat.card Q * 2 := by
    change finrank k (Q → A.ρ.invariants) = Nat.card Q * 2
    simp [Module.finrank_pi_fintype,hu,Nat.card_eq_fintype_card]
  obtain ⟨i,hi⟩ := exists_cofree_embedding hQ A
  let B := quotientRange i
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap))
  have hB : finrank k B + 1 = Nat.card Q := by
    have hh := (LinearMap.range i.hom.toLinearMap).finrank_quotient_add_finrank
    change finrank k B + finrank k (LinearMap.range i.hom.toLinearMap) = finrank k F at hh
    rw [LinearMap.finrank_range_of_inj hi,ht,dim] at hh
    omega
  have fix : finrank k B.ρ.invariants = 1 := by
    have hh := fixedEuler (B := F) (C := B) i (quotientRangeMap i) hi
      (quotientRangeMap_surjective i) (quotientRangeMap_exact i) cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := Q) (X := A.ρ.invariants)).finrank_eq,h1,hu] at hh
    omega
  obtain ⟨z,hz⟩ := TwoNormalFirstCase.spanning_of_codimension_one hQ B hB fix
  obtain ⟨e,he⟩ := TwoSyzygy.universal_two_class i hi (quotientRangeMap i)
    (quotientRangeMap_surjective i) (quotientRangeMap_exact i) z hz hB
  exact scalar_boundaries hQ hnc A h1 h2 e he v β hβ

theorem all_on_thompson {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hu : finrank k (Thompson.thompsonRep 2 P).ρ.invariants = 2)
    (h1 : finrank k (H1 (Thompson.thompsonRep 2 P)) = 1)
    (ht : finrank k (Thompson.thompsonRep 2 P) = Nat.card (P ⧸ J 2 P) + 1)
    {χ : J 2 P →* Multiplicative k} (hχ : ∀ g (j : J 2 P), χ (MulAut.conjNormal g j) = χ j)
    (z : (Thompson.thompsonRep 2 P).ρ.invariants) :
    ∃ d : P → Thompson.thompsonRep 2 P,
      (∀ x y, d (x*y) = d x + (Thompson.thompsonRep 2 P).ρ ((QuotientGroup.mk' (J 2 P)) x) (d y)) ∧
      ∀ j : J 2 P, d j.val = (χ j).toAdd • (z : Thompson.thompsonRep 2 P) := by
  let J₀ := J 2 P
  let M := Thompson.thompsonRep 2 P
  let π := QuotientGroup.mk' J₀
  let e : π.ker ≃* J₀ := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' _)
  let χ' := χ.comp e.toMonoidHom
  have inv (x : P) (y : π.ker) : χ' (MulAut.conjNormal x y) = χ' y := hχ x (e y)
  obtain ⟨d,hd,hj⟩ := Transgression.lift_prescribed_of_scalar_boundaries π (QuotientGroup.mk'_surjective _)
    χ' inv M z (q_add_one_boundaries (hP.to_quotient J₀) hnc M hu h1 ht z)
  exact ⟨d,hd,fun j => hj (e.symm j)⟩

end
end MannPeriodic.TwoScalarLifts

namespace MannPeriodic.TwoScalarExclusion
open Module groupCohomology Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles
open MannPeriodic.Residual
variable {P : Type} [Group P] [Finite P]

theorem equality_or_regular (hP : IsPGroup 2 P) (hmany : ¬ Subsingleton (MaximumElementaryAt 2 P))
    (cap : RankCap 2 P) (hnc : ¬ IsCyclic (P ⧸ J 2 P)) :
    MannTwo.DetectedTrace.ThompsonEquality P ∨
      Nat.card (U 2 P)=2 ∧ finrank (ZMod 2) (H1 (Thompson.thompsonRep 2 P))=0 := by
  let A := Thompson.thompsonRep 2 P
  let Q := P ⧸ J 2 P
  let q := Nat.card Q
  have hle := EqualCohomology.thompson_h1_le cap
  rcases hle.eq_or_lt with eq | hd
  · exact Or.inl eq
  right
  have hq : 3 ≤ q := by
    by_contra! h
    have c : q=1 ∨ q=2 := by have hpos : 0<q := Nat.card_pos; omega
    rcases c with h | h
    · letI : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp h).1
      exact hnc (inferInstance : IsCyclic Q)
    · exact hnc (isCyclic_of_prime_card (p:=2) h)
  obtain ⟨_,ht,hu,_⟩ := SmallDefect.thompson_positive_defect hP (fun E K hK => cap E.val E.property K hK)
    hmany hq hd
  have low := CokernelBounds.first_cohomology_lower (hP.to_quotient (J 2 P)) A hd.le
  change q*(finrank (ZMod 2) A.ρ.invariants - finrank (ZMod 2) (H1 A)) + finrank (ZMod 2) (H1 A) ≤ _ at low
  change finrank (ZMod 2) A ≤ q+1 at ht
  change finrank (ZMod 2) A.ρ.invariants=finrank (ZMod 2) (H1 A)+1 at hu
  rw [hu,show finrank (ZMod 2) (H1 A)+1-finrank (ZMod 2) (H1 A)=1 by omega,Nat.mul_one] at low
  have hz : finrank (ZMod 2) (H1 A)=0 := by
    by_contra hn
    have h1 : finrank (ZMod 2) (H1 A)=1 := by omega
    have hdim : finrank (ZMod 2) A = q+1 := by omega
    exact TwoScalarActors.no_positive_H1_of_all_lifts hP hmany cap (by change 0<finrank (ZMod 2) (H1 A); omega)
      (fun _ inv z => TwoScalarLifts.all_on_thompson hP hnc (hu.trans (by rw [h1])) h1 hdim inv z)
  refine ⟨?_,hz⟩
  have cnt := card_relative_invariants_eq_card_elementaryCenter (J 2 P) 2 Thompson.centralRoots_le_thompson
  change Nat.card A.ρ.invariants = Nat.card (U 2 P) at cnt
  rw [←cnt,Module.natCard_eq_pow_finrank (K:=ZMod 2),Nat.card_zmod,hu,hz]; rfl

theorem inside_equality_or_regular (hP : IsPGroup 2 P) (hna : commutator P≠⊥)
    (hmany : ¬ Subsingleton (MaximumElementaryAt 2 P)) (cap : RankCap 2 P)
    (inside : J 2 P ≤ frattini P) :
    MannTwo.DetectedTrace.ThompsonEquality P ∨
      Nat.card (U 2 P)=2 ∧ finrank (ZMod 2) (H1 (Thompson.thompsonRep 2 P))=0 := by
  apply equality_or_regular hP hmany cap
  intro hc
  letI := Thompson.cyclic_of_frattini_quotient _ inside hc
  letI := IsCyclic.commGroup (α:=P)
  exact hna (commutator_eq_bot_iff_le_centralizer.mpr (fun x _ => mem_centralizer_iff.mpr (fun y _ => mul_comm y x)))

end MannPeriodic.TwoScalarExclusion

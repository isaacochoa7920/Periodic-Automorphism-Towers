import FiniteAutomorphismCycles.UniqueMaximum

/-! Compare first cohomology under reindexing and bound fixed vectors via the augmentation ideal. -/

open scoped IsMulCommutative

noncomputable section
open CategoryTheory Module groupCohomology
open MannOdd.Restriction
namespace MannOdd.RepReindex
universe u
variable {k G H : Type u} [Field k] [Group G] [Group H]
variable (e : G ≃* H) (A : Rep k G) (B : Rep k H) (f : A ≃ₗ[k] B)
variable (equivariance : ∀ g v, f (A.ρ g v) = B.ρ (e g) (f v))

include equivariance in
private theorem inverse_equivariance (h : H) (v : B) :
    f.symm (B.ρ h v) = A.ρ (e.symm h) (f.symm v) := by
  apply f.injective
  rw [f.apply_symm_apply, equivariance, e.apply_symm_apply, f.apply_symm_apply]

private def mapCochain (z : cocycles₁ A) : cocycles₁ B :=
  ⟨fun h => f (z (e.symm h)), by
    apply (mem_cocycles₁_iff _).2
    intro g h
    have he : z (e.symm g * e.symm h) = A.ρ (e.symm g) (z (e.symm h)) + z (e.symm g) :=
      (mem_cocycles₁_iff _).1 z.2 _ _
    rw [map_mul, he, map_add, equivariance, e.apply_symm_apply]⟩

def cocycleEquiv : cocycles₁ A ≃ₗ[k] cocycles₁ B where
  toFun := mapCochain e A B f equivariance
  invFun := mapCochain e.symm B A f.symm (inverse_equivariance e A B f equivariance)
  left_inv z := by
    apply cocycles₁_ext
    intro g
    change f.symm (f (z (e.symm (e g)))) = z g
    rw [e.symm_apply_apply, f.symm_apply_apply]
  right_inv z := by
    apply cocycles₁_ext
    intro h
    change f (f.symm (z (e (e.symm h)))) = z h
    rw [e.apply_symm_apply, f.apply_symm_apply]
  map_add' _ _ := cocycles₁_ext fun h => map_add f _ _
  map_smul' _ _ := cocycles₁_ext fun h => map_smul f _ _

def fixedEquiv : A.ρ.invariants ≃ₗ[k] B.ρ.invariants where
  toFun a := ⟨f a.1, fun h => by
    have he := equivariance (e.symm h) a.1
    rw [e.apply_symm_apply, a.2] at he
    exact he.symm⟩
  invFun b := ⟨f.symm b.1, fun g => by
    have he := inverse_equivariance e A B f equivariance (e g) b.1
    rw [e.symm_apply_apply, b.2] at he
    exact he.symm⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (map_smul f _ _)

include equivariance in
theorem H1_finrank_eq [Finite G] [Finite H] [FiniteDimensional k A] [FiniteDimensional k B] :
    finrank k (H1 A) = finrank k (H1 B) := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite H
  have ha := cocycleDimension A
  have hb := cocycleDimension B
  rw [(cocycleEquiv e A B f equivariance).finrank_eq, (fixedEquiv e A B f equivariance).finrank_eq,
    f.finrank_eq] at ha
  omega

theorem restrictEquiv_H1_finrank [Finite G] [Finite H] [FiniteDimensional k B] :
    finrank k (H1 (restrictRep e.toMonoidHom B)) = finrank k (H1 B) := by
  haveI : FiniteDimensional k (restrictRep e.toMonoidHom B) := ‹FiniteDimensional k B›
  exact H1_finrank_eq e _ B (LinearEquiv.refl _ _) (fun _ _ => rfl)

theorem restrictEquiv_fixed_finrank :
    finrank k (restrictRep e.toMonoidHom B).ρ.invariants = finrank k B.ρ.invariants :=
  (fixedEquiv e (restrictRep e.toMonoidHom B) B (LinearEquiv.refl _ _) (fun _ _ => rfl)).finrank_eq

end MannOdd.RepReindex
end

namespace MannOdd.LocalCocycles
open Subgroup Restriction LineLifting Module groupCohomology
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [Finite Q]

theorem independent_line_H1_zero (hQ : IsPGroup p Q)
    (A : Rep (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (hbound : finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants)
    (C : Subgroup Q) (hC : Nat.card C = p) (hz : C ≤ center Q) (ht : ∀ c ∈ C, A.ρ c = 1)
    (a : Q) (ha : orderOf a = p) (haC : a ∉ C) :
    finrank (ZMod p) (H1 (restrictRep (zpowers a).subtype A)) = 0 := by
  let H := zpowers a
  let l : Line p ≃* C := mulEquivOfPrimeCardEq (Nat.card_zmod p) hC
  let j := C.subtype.comp l.toMonoidHom
  have hj : Function.Injective j := Subtype.val_injective.comp l.injective
  have hjr : j.range = C := by
    ext x
    constructor
    · rintro ⟨c,rfl⟩
      exact (l c).property
    · intro hx
      obtain ⟨c,hc⟩ := l.surjective ⟨x,hx⟩
      exact ⟨c,congrArg Subtype.val hc⟩
  have comm (c : Line p) (b : H) : Commute (j c) (H.subtype b) :=
    (mem_center_iff.mp (hz (l c).property) (b : Q)).symm
  let f := j.noncommCoprod H.subtype comm
  have inj : Function.Injective f := by
    apply (MonoidHom.noncommCoprod_injective _ _ _).mpr
    refine ⟨hj, Subtype.val_injective, ?_⟩
    rw [hjr, H.range_subtype]
    letI : Fact (Nat.card H).Prime := ⟨((Nat.card_zpowers a).trans ha).symm ▸ hp.out⟩
    have ht' : C.subgroupOf H ≠ ⊤ := by
      intro h
      apply haC
      exact (show (⟨a, mem_zpowers a⟩ : H) ∈ C.subgroupOf H from h ▸ mem_top _)
    have hb := (C.subgroupOf H).eq_bot_or_eq_top_of_prime_card.resolve_right ht'
    apply disjoint_iff_inf_le.mpr
    rintro x ⟨hxc,hxh⟩
    have h : (⟨x,hxh⟩ : H) ∈ C.subgroupOf H := hxc
    rw [hb] at h
    exact congrArg Subtype.val (show (⟨x,hxh⟩ : H) = 1 from h)
  let D := f.range
  let e : Line p × H ≃* D := MonoidHom.ofInjective inj
  let B := restrictRep H.subtype A
  let L := inflateLine B
  let R := restrictRep D.subtype A
  haveI : FiniteDimensional (ZMod p) B := inferInstanceAs (FiniteDimensional (ZMod p) A)
  haveI : FiniteDimensional (ZMod p) L := inferInstanceAs (FiniteDimensional (ZMod p) A)
  haveI : FiniteDimensional (ZMod p) R := inferInstanceAs (FiniteDimensional (ZMod p) A)
  let i : L ≃ₗ[ZMod p] R := LinearEquiv.refl (ZMod p) A
  have he (t : Line p × H) (v : L) : i (L.ρ t v) = R.ρ (e t) (i v) := by
    change A.ρ (t.2 : Q) v = A.ρ ((j t.1) * (t.2 : Q)) v
    rw [map_mul, ht (j t.1) (l t.1).property, one_mul]
  have hr := subgroupRestrictionInequality hQ D A
  have hh : finrank (ZMod p) (H1 R) ≤ finrank (ZMod p) R.ρ.invariants :=
    Nat.le_of_add_le_add_right ((Nat.add_le_add_left (Nat.mul_le_mul_left D.index hbound) _).trans hr)
  rw [← RepReindex.H1_finrank_eq e L R i he, ← (RepReindex.fixedEquiv e L R i he).finrank_eq,
    product_H1_finrank B, (inflatedFixed B).finrank_eq] at hh
  change finrank (ZMod p) (H1 B) = 0
  omega

theorem augmentation_of_lifted_lines (hodd : 2 < p) (hQ : IsPGroup p Q)
    (A : Rep (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (hbound : finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants)
    (C : Subgroup Q) (hC : Nat.card C = p) (hz : C ≤ center Q) (ht : ∀ c ∈ C, A.ρ c = 1)
    (hex : ∀ x : Q, ∃ a : Q, orderOf a = p ∧ a ∉ C ∧ ∃ c ∈ C, a*x = c*(x*a)) :
    A.ρ.invariants ≤ augmentationSubmodule A ∧
      ∀ d : cocycles₁ A, ∀ x, d x ∈ augmentationSubmodule A := by
  have hzero := independent_line_H1_zero hQ A hbound C hC hz ht
  constructor
  · obtain ⟨a,ha,hac,_⟩ := hex 1
    intro v hv
    apply quadratic_vector_mem hodd A a ha (hzero a ha hac)
    change (A.ρ a - 1) (A.ρ a v - v) = 0
    rw [hv a, sub_self, map_zero]
  · intro d x
    obtain ⟨a,ha,hac,c,hc,hcx⟩ := hex x
    exact cocycle_value_mem hodd A d x a c ha (hzero a ha hac) hcx
      (mem_center_iff.mp (hz hc) a) (ht c hc)

end MannOdd.LocalCocycles

namespace MannOdd.NonfaithfulAugmentation
open MannOdd.LocalCocycles MannOdd.RelativeCocycles MannOdd.Transport
  Subgroup Module groupCohomology
variable {p : ℕ} [hp : Fact p.Prime] {Q P : Type} [Group Q] [Group P]

theorem augmentation_of_nonfaithful_kernel [Finite Q] (hodd : 2 < p) (hQ : IsPGroup p Q)
    (hn : ¬IsCyclic Q) (A : Rep (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (hbound : finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants)
    (C : Subgroup Q) (hC : Nat.card C = p) (hz : C ≤ center Q) (ht : ∀ c ∈ C, A.ρ c = 1) :
    A.ρ.invariants ≤ augmentationSubmodule A ∧
      ∀ d : cocycles₁ A, ∀ x, d x ∈ augmentationSubmodule A := by
  apply augmentation_of_lifted_lines hodd hQ A hbound C hC hz ht
  intro x
  obtain ⟨a, ha, hac, hcomm⟩ :=
    MannOdd.LocalNormalizer.order_p_commuting_mod_central hodd hQ hn C hz hC x
  exact ⟨a, ha, hac, a * x * a⁻¹ * x⁻¹, hcomm, by group⟩

end MannOdd.NonfaithfulAugmentation

namespace MannOdd.NonfaithfulConclusion
open CategoryTheory Module groupCohomology Subgroup RelativeCocycles Transport
  ExtensionFactors
variable {p : ℕ} {P : Type} [Group P]

noncomputable def elementaryExtension (W : Subgroup P) [W.Normal] (p : ℕ)
    (hW : IsElementaryAt p W) :
    GroupExtension (Multiplicative (relativeRepresentation W p)) P (P ⧸ W) where
  inl := (elementaryCenter W p).subtype
  rightHom := QuotientGroup.mk' W
  inl_injective := Subtype.val_injective
  rightHom_surjective := QuotientGroup.mk'_surjective W
  range_inl_eq_ker_rightHom := by
    erw [QuotientGroup.ker_mk', Subgroup.range_subtype]
    apply le_antisymm (elementaryCenter_le W p)
    intro x hx
    exact ⟨hx, fun y hy => hW.2 x hx y hy, hW.1 x hx⟩

theorem elementaryExtension_compatible (W : Subgroup P) [W.Normal] (p : ℕ) [Fact p.Prime]
    (hW : IsElementaryAt p W) : CompatibleAction (A := relativeRepresentation W p)
      (elementaryExtension W p hW) := by
  intro g v
  rfl

theorem one_add_bijective {A : Type} [AddCommGroup A] {k : Type} [Field k] [Module k A]
    (b : A →ₗ[k] A) (hs : ∀ a, b (b a) = 0) : Function.Bijective (fun a => a + b a) := by
  let r (a : A) := a - b a
  have hleft : Function.LeftInverse r (fun a => a + b a) := by
    intro a
    simp [r, map_add, hs]
  have hright : Function.RightInverse r (fun a => a + b a) := by
    intro a
    simp [r, map_sub, hs]
  exact ⟨hleft.injective, hright.surjective⟩

theorem coefficient_nontrivial [Finite P] [Nontrivial P] [Fact p.Prime] (hP : IsPGroup p P)
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt p P) :
    Nontrivial (relativeRepresentation W p) := by
  let A := relativeRepresentation W p
  letI : Nontrivial (center P) := hP.center_nontrivial
  have hU : 1 < Nat.card (elementaryCenter (⊤ : Subgroup P) p) := by
    rw [Nat.card_congr (ScalarShears.elementaryTopEquivTorsion P p)]
    exact TwoRoots.card_gt_one_of_nontrivial_pgroup (hP.to_subgroup (center P))
  have hle : elementaryCenter (⊤ : Subgroup P) p ≤ W :=
    StrictTransport.elementaryCenter_le_maximum hW le_top
  rw [← card_relative_invariants_eq_card_elementaryCenter W p hle] at hU
  exact Finite.one_lt_card_iff_nontrivial.mp (hU.trans_le (Nat.card_le_card_of_injective
    (fun v : A.ρ.invariants => (v : A)) Subtype.val_injective))

end MannOdd.NonfaithfulConclusion

/-! ## Periodic nilpotent groups

The marked cyclic action of full automorphism groups. -/

namespace MannPeriodic.UniqueStep
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.UniqueMaximum
open MannOdd.ExtensionFactors MannOdd.NonfaithfulConclusion MannOdd.Restriction
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P]

def ActorBound (p : ℕ) (W : Subgroup P) : Prop :=
  ∀ E : Subgroup (MulAut P), IsElementaryAt p E → Nat.card E ≤ Nat.card W

omit hp in
private theorem card_h1_le [Finite P] (W : Subgroup P) [W.Normal]
    (hW : W ∈ MaximumElementaryAt p P) (hcap : ActorBound p W) :
    Nat.card (crossedH1 (quotientAction W p)) ≤ Nat.card (elementaryCenter (⊤ : Subgroup P) p) := by
  have hd := hcap (relativeGroup W p)
    ⟨fun _ ha ↦ relativeGroup_pow_eq_one W p ha, fun _ ha _ hb ↦ (relativeGroup_commute W p ha hb).eq⟩
  have h := Nat.mul_le_mul_right (Nat.card (elementaryCenter (⊤ : Subgroup P) p)) hd
  rw [card_relative_times_center W hW] at h
  exact Nat.le_of_mul_le_mul_left h Nat.card_pos

private theorem card_ranks [Finite P] (W : Subgroup P) [W.Normal]
    (hW : W ∈ MaximumElementaryAt p P) :
    Nat.card (crossedH1 (quotientAction W p)) = p ^ finrank (ZMod p) (H1 (relativeRepresentation W p)) ∧
    Nat.card (elementaryCenter (⊤ : Subgroup P) p) = p ^ finrank (ZMod p) (relativeRepresentation W p).ρ.invariants := by
  letI := Fintype.ofFinite (P ⧸ W)
  constructor
  · rw [card_crossedH1_eq_card_relativeH1, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  · rw [← card_relative_invariants_eq_card_elementaryCenter W p
      (StrictTransport.elementaryCenter_le_maximum hW le_top), Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_zmod]

private theorem rank_h1_le [Finite P] (W : Subgroup P) [W.Normal]
    (hW : W ∈ MaximumElementaryAt p P) (hcap : ActorBound p W) :
    finrank (ZMod p) (H1 (relativeRepresentation W p)) ≤
      finrank (ZMod p) (relativeRepresentation W p).ρ.invariants := by
  have h := card_h1_le W hW hcap
  rw [(card_ranks W hW).1, (card_ranks W hW).2] at h
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h

theorem noncyclic [Finite P] [Nontrivial P] (hodd : 2 < p) (hP : IsPGroup p P)
    (hAut : IsPGroup p (MulAut P)) (W : Subgroup P) [W.Normal] (hW : IsElementaryAt p W) :
    ¬ IsCyclic (P ⧸ W) := by
  intro _
  obtain ⟨a, ha⟩ := CyclicKernel.exists_involution_of_cyclic_quotient p hodd hP W hW
  have he : a = 1 := eq_one_of_sq_eq_one (by omega) hAut (ha ▸ pow_orderOf_eq_one a)
  rw [he, orderOf_one] at ha
  omega

theorem selfcentralizing [Finite P] [Nontrivial P] (hodd : 2 < p) (hP : IsPGroup p P)
    (hAut : IsPGroup p (MulAut P)) (W : Subgroup P) [W.Normal]
    (hW : W ∈ MaximumElementaryAt p P) (hcap : ActorBound p W) :
    centralizer (W : Set P) ≤ W := by
  classical
  by_contra hnc
  let A := relativeRepresentation W p
  let S := elementaryExtension W p hW.1
  let act := elementaryExtension_compatible W p hW.1
  let s := normalizedSection S
  letI := Fintype.ofFinite (P ⧸ W)
  have hk : (quotientAction W p).ker ≠ ⊥ := by
    intro hbot
    apply hnc
    intro x hx
    have h : (QuotientGroup.mk' W) x ∈ (quotientAction W p).ker := by
      apply DFunLike.ext
      intro w
      apply Subtype.ext
      change x * w.val * x⁻¹ = w.val
      rw [← (Subgroup.mem_centralizer_iff.mp hx w.val w.property.1)]
      simp [mul_assoc]
    rw [hbot] at h
    exact (QuotientGroup.eq_one_iff x).mp h
  obtain ⟨z, hzk, hcen, ho⟩ := exists_central_prime_order p (hP.to_quotient W) _ hk
  have htriv (q : P ⧸ W) (hq : q ∈ zpowers z) : A.ρ q = 1 := by
    have he : quotientAction W p q = 1 := (zpowers_le.mpr hzk) hq
    apply LinearMap.ext
    intro v
    change quotientAction W p q v.toMul = v.toMul
    rw [he]; rfl
  have hz := htriv z (mem_zpowers z)
  have leH := rank_h1_le W hW hcap
  have eqH := le_antisymm leH (le_of_not_gt (fun hgt ↦
    (nonquadratic_of_positive_defect (hP.to_quotient W) hodd A hgt z ho) (by rw [hz, sub_self, zero_pow (by decide : 2 ≠ 0)])))
  have ⟨hsoc, hcoc⟩ := NonfaithfulAugmentation.augmentation_of_nonfaithful_kernel hodd (hP.to_quotient W)
    (noncyclic hodd hP hAut W hW.1) A leH (zpowers z) ((Nat.card_zpowers z).trans ho)
    (zpowers_le.mpr hcen) htriv
  letI : Nontrivial A := coefficient_nontrivial hP W hW
  obtain ⟨b, hb, _, haug, hsquare, hkill⟩ := SquareZero.exists_square_zero_map
    (hP.to_quotient W) A hsoc hcoc
  have hclass := CyclicFactor.pushFactor_class_zero S (hP.to_quotient W) act s b
    (fun v hv ↦ haug (hsoc hv)) leH z hcen ho hz
  obtain ⟨β, hquot, hres⟩ := lift_of_zero_factor_class S act s (normalizedSection_one S)
    b hclass (one_add_bijective b.hom.toLinearMap hsquare)
  let t : Monoid.End (elementaryCenter W p) := MonoidHom.toAdditive.symm b.hom.toLinearMap.toAddMonoidHom
  have hnon : ∃ w, t w ≠ 1 := by
    by_contra! hall
    exact hb (LinearMap.ext fun w ↦ hall w.toMul)
  have hdisp (g : P) : β g * g⁻¹ ∈ elementaryCenter W p := by
    have hw : β g * g⁻¹ ∈ W := by
      apply (QuotientGroup.eq_one_iff _).mp
      change (QuotientGroup.mk' W) (β g * g⁻¹) = 1
      rw [map_mul, map_inv, show (QuotientGroup.mk' W) (β g) = (QuotientGroup.mk' W) g from hquot g,
        mul_inv_cancel]
    exact ⟨hw, fun y hy ↦ hW.1.2 _ hw _ hy, hW.1.1 _ hw⟩
  obtain ⟨he, hlt⟩ := ElementaryEnlargement.enlargement p hp.out hodd W t
    (fun w ↦ hsquare (Additive.ofMul w)) hnon
    (fun d g ↦ hkill (nativeCocycle (quotientAction W p) p d) g) β hdisp hres
  have heq : Nat.card (crossedH1 (quotientAction W p)) = Nat.card (elementaryCenter (⊤ : Subgroup P) p) := by
    rw [(card_ranks W hW).1, (card_ranks W hW).2, eqH]
  have hc := card_relative_times_center W hW
  rw [heq] at hc
  have hs := Nat.eq_of_mul_eq_mul_right Nat.card_pos hc
  exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le ((hcap _ he).trans hs.symm.le))

private theorem split_line_boundary {Q E : Type} [Group Q] [Group E] {A : Rep (ZMod p) Q}
    (S : GroupExtension (Multiplicative A) E Q) (act : CompatibleAction S) (s : S.Section)
    (b : A ⟶ A) (x : E) (z : Q) (hx : S.rightHom x = z) (ho : orderOf x = orderOf z) :
    (fun q : zpowers z × zpowers z ↦ (pushFactor S act s b).val (q.1.val,q.2.val))
      ∈ coboundaries₂ (restrictRep (zpowers z).subtype A) := by
  classical
  let n (a : zpowers z) : ℤ := a.2.choose
  have hn (a : zpowers z) : z ^ n a = a.val := a.2.choose_spec
  let t (a : zpowers z) := x ^ n a
  have ht (a : zpowers z) : S.rightHom (t a) = a.val := by
    rw [show t a = x ^ n a from rfl, map_zpow, hx, hn]
  have hm (a c : zpowers z) : t (a*c) = t a * t c := by
    change x ^ n (a*c) = x ^ n a * x ^ n c
    rw [← zpow_add, zpow_eq_zpow_iff_modEq, ho, ← zpow_eq_zpow_iff_modEq, zpow_add, hn, hn, hn]
    rfl
  let primitive (a : zpowers z) := -b.hom (coordinate S s (t a))
  refine ⟨primitive, ?_⟩
  funext q
  rcases q with ⟨a,c⟩
  have h := congrArg b.hom (coordinate_mul S act s (t a) (t c))
  rw [ht, ht, ← hm, map_add, map_add, Rep.hom_comm_apply] at h
  change A.ρ a.val (-b.hom (coordinate S s (t c))) - (-b.hom (coordinate S s (t (a*c)))) +
    (-b.hom (coordinate S s (t a))) = b.hom (factor S s a.val c.val)
  rw [map_neg, h]
  abel

theorem quadratic_root_mem [Finite P] [Nontrivial P] (hodd : 2 < p) (hP : IsPGroup p P)
    (hAut : IsPGroup p (MulAut P)) (W : Subgroup P) [W.Normal]
    (hW : W ∈ MaximumElementaryAt p P) (hcap : ActorBound p W)
    (x : P) (hxp : x ^ p = 1) (hq : QuadraticAt W x) : x ∈ W := by
  classical
  by_contra hx
  let A := relativeRepresentation W p
  let S := elementaryExtension W p hW.1
  let act := elementaryExtension_compatible W p hW.1
  let s := normalizedSection S
  let z := (QuotientGroup.mk' W) x
  letI := Fintype.ofFinite (P ⧸ W)
  have ho : orderOf z = p := by
    apply orderOf_eq_prime
    · change ((QuotientGroup.mk' W) x) ^ p = 1
      rw [← map_pow, hxp, map_one]
    · exact fun h ↦ hx ((QuotientGroup.eq_one_iff x).mp h)
  have hxo : orderOf x = p := orderOf_eq_prime hxp (fun h ↦ hx (h ▸ W.one_mem))
  have hsq := action_square_zero_of_quadratic W p x hq
  have hn : cyclicNorm A z = 0 := by
    rw [cyclicNorm, ho]
    exact normSum_eq_zero_of_quadratic hodd A z hsq
  have hi := DegreeTwoDetection.cyclic_H2restriction_injective (hP.to_quotient W) A
    (rank_h1_le W hW hcap) z hn
  let b : A ⟶ A := -(𝟙 A + 𝟙 A)
  have hlin (v : A) : v + b.hom v = -v := by
    change v + -(v+v) = -v
    abel
  have hbij : Function.Bijective (fun v : A ↦ v + b.hom v) := by
    rw [show (fun v : A ↦ v + b.hom v) = fun v : A ↦ -v from funext hlin]
    exact (show Function.Involutive (fun v : A ↦ -v) from neg_neg).bijective
  have hboundary := split_line_boundary S act s b x z rfl (hxo.trans ho.symm)
  have hz : H2π A (pushFactor S act s b) = 0 := hi
    ((DegreeTwoDetection.H2restriction_π_eq_zero_of_coboundary A _ _ hboundary).trans (map_zero _).symm)
  obtain ⟨β, _, hr⟩ := lift_of_zero_factor_class S act s (normalizedSection_one S) b hz hbij
  have hr' (v : A) : β (inlA S v) = inlA S (-v) := (hr v).trans (congrArg (inlA S) (hlin v))
  have htwo (v : A) : (β ^ 2) (inlA S v) = inlA S v := by
    rw [pow_two, MulAut.mul_apply, hr', hr', neg_neg]
  have hev (m : ℕ) (v : A) : (β ^ (2*m)) (inlA S v) = inlA S v := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, MulAut.mul_apply, htwo, ih]
  obtain ⟨n, hβ⟩ := hAut β
  obtain ⟨m, hm⟩ := (hp.out.odd_of_ne_two (by omega)).pow (n := n)
  letI : Nontrivial A := coefficient_nontrivial hP W hW
  obtain ⟨v, hv⟩ := exists_ne (0 : A)
  have hfix := DFunLike.congr_fun hβ (inlA S v)
  rw [hm, pow_succ', MulAut.mul_apply, hev, hr', MulAut.one_apply] at hfix
  have hvv : (-v : A) = v := S.inl_injective hfix
  have htwo0 : (2 : ZMod p) • v = 0 := by
    rw [two_smul]
    exact (congrArg (fun y : A ↦ y + v) hvv).symm.trans (neg_add_cancel v)
  have h2 : (2 : ZMod p) ≠ 0 := fun h ↦ (Nat.not_dvd_of_pos_of_lt (by decide) hodd)
    ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  exact hv ((smul_eq_zero.mp htwo0).resolve_left h2)

theorem normal_elementary_contained [Finite P] [Nontrivial P] (hodd : 2 < p) (hP : IsPGroup p P)
    (hAut : IsPGroup p (MulAut P)) (W : Subgroup P) [W.Normal]
    (hW : W ∈ MaximumElementaryAt p P) (hcap : ActorBound p W)
    (N : Subgroup P) [hN : N.Normal] (hE : IsElementaryAt p N) : N ≤ W := by
  intro x hx
  apply quadratic_root_mem hodd hP hAut W hW hcap x (hE.1 x hx)
  intro w _
  have hd := N.mul_mem hx (hN.conj_mem x⁻¹ (N.inv_mem hx) w)
  exact hE.2 x hx _ (by simpa [mul_assoc] using! hd)

theorem inner_preimage [Finite P] [Nontrivial P] [Nontrivial (MulAut P)]
    (hodd : 2 < p) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hAA : IsPGroup p (MulAut (MulAut P))) (W : Subgroup P) [W.Normal]
    (hW : W ∈ MaximumElementaryAt p P) (huW : Subsingleton (MaximumElementaryAt p P))
    (V : Subgroup (MulAut P)) [V.Normal] (hV : V ∈ MaximumElementaryAt p (MulAut P))
    (huV : Subsingleton (MaximumElementaryAt p (MulAut P))) (heq : Nat.card W = Nat.card V)
    (hcapV : ActorBound p V) :
    V.comap MulAut.conj = W ∧ ¬ IsCyclic (P ⧸ W) := by
  classical
  letI := Fintype.ofFinite (P ⧸ W)
  have hcap : ActorBound p W := fun E hE ↦ (hV.2 E hE).trans heq.symm.le
  have hsc := selfcentralizing hodd hP hA W hW hcap
  have hZ : center P ≤ W := fun x hx ↦ hsc (Subgroup.mem_centralizer_iff.mpr
    (fun w _ ↦ Subgroup.mem_center_iff.mp hx w))
  have hchar := characteristic_of_unique W hW huW
  letI : (W.map (MulAut.conj : P →* MulAut P)).Normal :=
    ⟨by
      rintro _ ⟨x,hx,rfl⟩ a
      refine ⟨a x, Subgroup.characteristic_iff_le_comap.mp hchar a hx, ?_⟩
      ext g
      simp⟩
  have hWV : W.map MulAut.conj ≤ V := normal_elementary_contained hodd hA hAA V hV hcapV
    _ (elementary_map _ hW.1)
  refine ⟨le_antisymm ?_ (fun _ hx ↦ hWV (Subgroup.mem_map_of_mem _ hx)), noncyclic hodd hP hA W hW.1⟩
  intro x hx
  change MulAut.conj x ∈ V at hx
  let A := relativeRepresentation W p
  rcases lt_or_eq_of_le (rank_h1_le W hW hcap) with hlt | hEq
  · by_contra hnot
    have hxp : x ^ p ∈ W := by
      apply hZ
      apply (OuterQuotient.ker_inner_marking (G := P)).le
      change MulAut.conj (x^p) = 1
      rw [map_pow, hV.1.1 _ hx]
    have hq : QuadraticAt W x := by
      intro w hw
      have hc := hV.1.2 _ hx _ (hWV (Subgroup.mem_map_of_mem _ hw))
      have hk : x * w * x⁻¹ * w⁻¹ ∈ (MulAut.conj : P →* MulAut P).ker := by
        change MulAut.conj (x * w * x⁻¹ * w⁻¹) = 1
        simp only [map_mul, map_inv]
        rw [hc]
        group
      exact Subgroup.mem_center_iff.mp ((OuterQuotient.ker_inner_marking (G := P)).le hk) x
    have ho : orderOf (QuotientGroup.mk' W x) = p := by
      apply orderOf_eq_prime
      · rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr hxp
      · exact fun he ↦ hnot ((QuotientGroup.eq_one_iff x).mp he)
    exact nonquadratic_of_positive_defect (hP.to_quotient W) hodd A hlt _ ho
      (action_square_zero_of_quadratic W p x hq)
  · have heH : Nat.card (crossedH1 (quotientAction W p)) = Nat.card (elementaryCenter (⊤ : Subgroup P) p) := by
      rw [(card_ranks W hW).1, (card_ranks W hW).2, hEq]
    have hc := card_relative_times_center W hW
    rw [heH] at hc
    have hd := Nat.eq_of_mul_eq_mul_right Nat.card_pos hc
    have hD : relativeGroup W p ∈ MaximumElementaryAt p (MulAut P) :=
      ⟨⟨fun _ ha ↦ relativeGroup_pow_eq_one W p ha, fun _ ha _ hb ↦ (relativeGroup_commute W p ha hb).eq⟩,
        fun E hE ↦ (hcap E hE).trans hd.symm.le⟩
    have hDV : V = relativeGroup W p :=
      congrArg Subtype.val (huV.elim (⟨V,hV⟩ : MaximumElementaryAt p (MulAut P)) ⟨_,hD⟩)
    rw [hDV] at hx
    apply hsc
    apply Subgroup.mem_centralizer_iff.mpr
    intro w hw
    exact (mul_inv_eq_iff_eq_mul.mp (((mem_relativeGroup_iff W p _).mp hx).1 w hw)).symm

end MannPeriodic.UniqueStep

namespace MannOdd.Copresentation
open Module Submodule
open scoped BigOperators
variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

abbrev AugIdeal (ε : R →ₐ[k] k) := ↥(RingHom.ker ε.toRingHom)

def productSpan (ε : R →ₐ[k] k) : Submodule k (AugIdeal ε) :=
  Submodule.span k (Set.range fun pair : AugIdeal ε × AugIdeal ε =>
    (pair.1 : R) • pair.2)

abbrev Indecomposables (ε : R →ₐ[k] k) := AugIdeal ε ⧸ productSpan ε

theorem projection_smul (ε : R →ₐ[k] k) (r : R) (x : AugIdeal ε) :
    (productSpan ε).mkQ (r • x) = ε r • (productSpan ε).mkQ x := by
  rw [← map_smul]
  apply (Submodule.Quotient.eq _).2
  let s : AugIdeal ε := ⟨r - algebraMap k R (ε r), by
    apply RingHom.mem_ker.mpr
    simp⟩
  have hdiff : r • x - ε r • x = (s : R) • x := by
    apply Subtype.ext
    change r * (x : R) - ε r • (x : R) = (r - algebraMap k R (ε r)) * (x : R)
    rw [Algebra.smul_def, sub_mul]
  rw [hdiff]
  exact Submodule.subset_span ⟨(s, x), rfl⟩

private noncomputable def projectAll (ε : R →ₐ[k] k) (h : Nat) :
    (Fin h → AugIdeal ε) →ₗ[k] (Fin h → Indecomposables ε) :=
  LinearMap.pi fun i => (productSpan ε).mkQ.comp (LinearMap.proj i)

theorem generators_of_ideal_copies (ε : R →ₐ[k] k) {u h : Nat}
    [FiniteDimensional k (Indecomposables ε)]
    (f : (Fin u → R) →ₗ[R] (Fin h → AugIdeal ε)) (hf : Function.Surjective f) :
    h * Module.finrank k (Indecomposables ε) ≤ u := by
  classical
  let basis := Pi.basisFun R (Fin u)
  let π := projectAll ε h
  let gs (i : Fin u) := π (f (basis i))
  have hπ : Function.Surjective π := by
    intro y
    choose z hz using fun j => (productSpan ε).mkQ_surjective (y j)
    exact ⟨z, funext hz⟩
  have hspan : Submodule.span k (Set.range gs) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨z, rfl⟩ := hπ y
    obtain ⟨a, rfl⟩ := hf z
    have hsum : (∑ i, ε (a i) • gs i) = π (f a) := by
      calc
        (∑ i, ε (a i) • gs i) = ∑ i, π (f (a i • basis i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul]
          funext j
          exact (projection_smul ε (a i) (f (basis i) j)).symm
        _ = π (f (∑ i, a i • basis i)) := by simp only [map_sum]
        _ = π (f a) := by
          congr 2
          simpa [basis] using! (Pi.basisFun R (Fin u)).sum_repr a
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdim := finrank_le_of_span_eq_top hspan
  simpa [Module.finrank_pi_fintype] using! hdim

private noncomputable def augmentAll (ε : R →ₐ[k] k) (h : Nat) :
    (Fin h → R) →ₗ[k] (Fin h → k) :=
  LinearMap.pi fun i => ε.toLinearMap.comp (LinearMap.proj i)

theorem kernel_dimension [FiniteDimensional k R] {u h : Nat} (hu : h ≤ u)
    (f : (Fin u → R) →ₗ[R] (Fin h → R)) :
    Module.finrank k (LinearMap.ker (f.restrictScalars k)) =
      Module.finrank k R * (u - h) +
        Module.finrank k ((Fin h → R) ⧸ LinearMap.range (f.restrictScalars k)) := by
  have hr := (f.restrictScalars k).finrank_range_add_finrank_ker
  have hc := (LinearMap.range (f.restrictScalars k)).finrank_quotient_add_finrank
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hr hc
  have hm := congrArg (fun n : Nat => n * Module.finrank k R) (Nat.sub_add_cancel hu)
  simp only [Nat.add_mul] at hm
  rw [Nat.mul_comm (Module.finrank k R)]
  omega

theorem target_le_cokernel (ε : R →ₐ[k] k) {u h : Nat} [FiniteDimensional k R]
    (f : (Fin u → R) →ₗ[R] (Fin h → R)) (minimal : ∀ x i, ε (f x i) = 0) :
    h ≤ Module.finrank k ((Fin h → R) ⧸ LinearMap.range (f.restrictScalars k)) := by
  let aug := augmentAll ε h
  let S := LinearMap.range (f.restrictScalars k)
  have hS : S ≤ LinearMap.ker aug := by
    rintro z ⟨x, rfl⟩
    exact funext (minimal x)
  let g := S.liftQ aug hS
  have hg : Function.Surjective g := by
    intro b
    refine ⟨S.mkQ (fun i => algebraMap k R (b i)), ?_⟩
    exact funext fun i => ε.commutes (b i)
  have dim := g.finrank_range_le
  rwa [LinearMap.range_eq_top.mpr hg, finrank_top, Module.finrank_pi,
    Fintype.card_fin] at dim

theorem range_eq_augmentation_ker (ε : R →ₐ[k] k) {u h : Nat}
    [FiniteDimensional k R] (f : (Fin u → R) →ₗ[R] (Fin h → R))
    (minimal : ∀ x i, ε (f x i) = 0)
    (hcok : Module.finrank k ((Fin h → R) ⧸ LinearMap.range (f.restrictScalars k)) = h) :
    LinearMap.range (f.restrictScalars k) =
      LinearMap.ker (LinearMap.pi fun i : Fin h => ε.toLinearMap.comp (LinearMap.proj i)) := by
  let aug := augmentAll ε h
  change LinearMap.range (f.restrictScalars k) = LinearMap.ker aug
  have contained : LinearMap.range (f.restrictScalars k) ≤ LinearMap.ker aug := by
    rintro z ⟨x, rfl⟩
    exact funext (minimal x)
  have haug : Function.Surjective aug := by
    intro b
    exact ⟨fun i => algebraMap k R (b i), funext fun i => ε.commutes (b i)⟩
  have hk := aug.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr haug, finrank_top, Module.finrank_pi,
    Fintype.card_fin] at hk
  have hr := (LinearMap.range (f.restrictScalars k)).finrank_quotient_add_finrank
  exact Submodule.eq_of_le_of_finrank_eq contained (by omega)

theorem generators_of_minimal_matrix (ε : R →ₐ[k] k) {u h : Nat}
    [FiniteDimensional k R] [FiniteDimensional k (Indecomposables ε)]
    (f : (Fin u → R) →ₗ[R] (Fin h → R))
    (minimal : ∀ x i, ε (f x i) = 0)
    (hcok : Module.finrank k ((Fin h → R) ⧸ LinearMap.range (f.restrictScalars k)) = h) :
    h * Module.finrank k (Indecomposables ε) ≤ u := by
  let g : (Fin u → R) →ₗ[R] (Fin h → AugIdeal ε) :=
    LinearMap.pi fun i =>
      ((LinearMap.proj i).comp f).codRestrict (RingHom.ker ε.toRingHom) (fun x => minimal x i)
  apply generators_of_ideal_copies ε g
  intro y
  let z : Fin h → R := fun i => (y i : R)
  have hx : z ∈ LinearMap.range (f.restrictScalars k) := by
    rw [range_eq_augmentation_ker ε f minimal hcok]
    exact funext fun i => (y i).property
  obtain ⟨x, hx⟩ := hx
  refine ⟨x, funext fun i => Subtype.ext ?_⟩
  exact congrFun hx i

section GroupAlgebra
variable {Q E : Type*} [Group Q] [AddCommGroup E] [Module k E]

noncomputable def augmentation (k Q : Type*) [Field k] [Group Q] :
    MonoidAlgebra k Q →ₐ[k] k := MonoidAlgebra.lift k k Q 1

@[simp] theorem augmentation_groupElement (g : Q) :
    augmentation k Q (MonoidAlgebra.of k Q g) = 1 :=
  MonoidAlgebra.lift_of _ _

noncomputable def groupNorm (k Q : Type*) [Field k] [Group Q] [Finite Q] :
    MonoidAlgebra k Q :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun _ => 1))

theorem norm_mul_coefficient [Finite Q] (x : MonoidAlgebra k Q) (g : Q) :
    (groupNorm k Q * x).coeff g = augmentation k Q x := by
  induction x using MonoidAlgebra.induction_on with
  | of s =>
    rw [augmentation_groupElement]
    exact (MonoidAlgebra.coeff_mul_single_apply (groupNorm k Q) 1 s g).trans (one_mul _)
  | add a b ha hb =>
    rw [mul_add, map_add, MonoidAlgebra.coeff_add, add_apply, ha, hb]
  | smul s a ha =>
    rw [mul_smul_comm, map_smul, MonoidAlgebra.coeff_smul, smul_apply, ha]

theorem augmentation_zero_of_norm_kernel [Finite Q] {u h : Nat}
    (f : (Fin u → MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (Fin h → MonoidAlgebra k Q))
    (hn : ∀ x, f (groupNorm k Q • x) = 0) :
    ∀ x i, augmentation k Q (f x i) = 0 := by
  intro x i
  rw [← norm_mul_coefficient (f x i) (1 : Q)]
  have hzero := hn x
  rw [map_smul] at hzero
  exact congrArg (fun v : Fin h → MonoidAlgebra k Q => (v i).coeff 1) hzero

noncomputable def characterLinear (χ : Q →* Multiplicative E) :
    MonoidAlgebra k Q →ₗ[k] E :=
  (Finsupp.linearCombination k fun g => (χ g).toAdd).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp] theorem characterLinear_groupElement (χ : Q →* Multiplicative E) (g : Q) :
    characterLinear (k := k) χ (MonoidAlgebra.of k Q g) = (χ g).toAdd := by
  change (Finsupp.linearCombination k fun h => (χ h).toAdd) (Finsupp.single g 1) = _
  simp

theorem characterLinear_mul (χ : Q →* Multiplicative E) (x y : MonoidAlgebra k Q) :
    characterLinear χ (x * y) =
      augmentation k Q x • characterLinear χ y +
      augmentation k Q y • characterLinear χ x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    induction y using MonoidAlgebra.induction_on with
    | of j =>
      rw [← (MonoidAlgebra.of k Q).map_mul, characterLinear_groupElement, χ.map_mul]
      simp only [characterLinear_groupElement, augmentation_groupElement,
        one_smul]
      exact add_comm (χ g).toAdd (χ j).toAdd
    | add a b ha hb =>
      simp only [mul_add, map_add, ha, hb, smul_add, add_smul]
      abel
    | smul s a ha =>
      simp only [mul_smul_comm, map_smul, ha, smul_add, smul_smul, smul_eq_mul]
      rw [mul_comm (augmentation k Q (MonoidAlgebra.of k Q g)) s]
  | add a b ha hb =>
    simp only [add_mul, map_add, ha, hb, smul_add, add_smul]
    abel
  | smul s a ha =>
    simp only [smul_mul_assoc, map_smul, ha, smul_add, smul_smul, smul_eq_mul]
    rw [mul_comm (augmentation k Q y) s]

noncomputable def cotangentCharacter (χ : Q →* Multiplicative E) :
    Indecomposables (augmentation k Q) →ₗ[k] E :=
  let ε := augmentation k Q
  let f := (characterLinear (k := k) χ).domRestrict ((RingHom.ker ε.toRingHom).restrictScalars k)
  (productSpan ε).liftQ f (by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩, rfl⟩
    change characterLinear χ ((a : MonoidAlgebra k Q) * (b : MonoidAlgebra k Q)) = 0
    rw [characterLinear_mul, show augmentation k Q a = 0 from a.property,
      show augmentation k Q b = 0 from b.property, zero_smul, zero_smul, zero_add])

theorem cotangentCharacter_surjective (χ : Q →* Multiplicative E)
    (hχ : Function.Surjective χ) :
    Function.Surjective (cotangentCharacter (k := k) χ) := by
  intro y
  obtain ⟨g, hg⟩ := hχ (Multiplicative.ofAdd y)
  let a : AugIdeal (augmentation k Q) :=
    ⟨MonoidAlgebra.of k Q g - MonoidAlgebra.of k Q 1,
      RingHom.mem_ker.mpr (by
        change augmentation k Q (MonoidAlgebra.of k Q g - MonoidAlgebra.of k Q 1) = 0
        rw [map_sub, augmentation_groupElement, augmentation_groupElement, sub_self])⟩
  refine ⟨(productSpan (augmentation k Q)).mkQ a, ?_⟩
  change characterLinear χ (MonoidAlgebra.of k Q g - MonoidAlgebra.of k Q 1) = y
  rw [map_sub, characterLinear_groupElement, characterLinear_groupElement, hg, map_one]
  exact sub_zero y

theorem quotient_dim_le_indecomposables (χ : Q →* Multiplicative E)
    (hχ : Function.Surjective χ) [FiniteDimensional k (Indecomposables (augmentation k Q))] :
    Module.finrank k E ≤ Module.finrank k (Indecomposables (augmentation k Q)) := by
  have h := (cotangentCharacter (k := k) χ).finrank_range_le
  rwa [LinearMap.range_eq_top.mpr (cotangentCharacter_surjective χ hχ),
    finrank_top] at h

theorem groupAlgebra_generator_bound
    (χ : Q →* Multiplicative E) (hχ : Function.Surjective χ)
    [FiniteDimensional k (MonoidAlgebra k Q)]
    [FiniteDimensional k (Indecomposables (augmentation k Q))]
    {u h : Nat}
    (f : (Fin u → MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (Fin h → MonoidAlgebra k Q))
    (minimal : ∀ x i, augmentation k Q (f x i) = 0)
    (hcok : Module.finrank k ((Fin h → MonoidAlgebra k Q) ⧸
        LinearMap.range (f.restrictScalars k)) = h) :
    h * Module.finrank k E ≤ u :=
  (Nat.mul_le_mul_left h (quotient_dim_le_indecomposables χ hχ)).trans
    (generators_of_minimal_matrix (augmentation k Q) f minimal hcok)

theorem free_ranks_of_small_kernel {p : Nat} [Fact p.Prime] [Finite Q]
    (hpQ : IsPGroup p Q) (hnc : ¬ IsCyclic Q) {u h : Nat} (hd : h < u)
    (f : (Fin u → MonoidAlgebra (ZMod p) Q) →ₗ[MonoidAlgebra (ZMod p) Q]
      (Fin h → MonoidAlgebra (ZMod p) Q))
    (hn : ∀ x, f (groupNorm (ZMod p) Q • x) = 0)
    (ht : Module.finrank (ZMod p) (LinearMap.ker (f.restrictScalars (ZMod p))) ≤
      Nat.card Q + 2) :
    u - h = 1 ∧
      Module.finrank (ZMod p) ((Fin h → MonoidAlgebra (ZMod p) Q) ⧸
        LinearMap.range (f.restrictScalars (ZMod p))) ≤ 2 ∧ h ≤ 1 ∧ u ≤ 2 := by
  let k := ZMod p
  let R := MonoidAlgebra k Q
  let E := Additive (PeriodicAutomorphismSequences.Elementary.modPAbelianization p Q)
  let ε := augmentation k Q
  letI : Fintype Q := Fintype.ofFinite Q
  letI : FiniteDimensional k R := by
    exact Module.Finite.of_injective (MonoidAlgebra.coeffLinearEquiv k (S := k) (M := Q)).toLinearMap
      (MonoidAlgebra.coeffLinearEquiv k).injective
  letI : FiniteDimensional k (AugIdeal ε) :=
    Module.Finite.of_injective (((RingHom.ker ε.toRingHom).restrictScalars k).subtype) Subtype.val_injective
  have hR : Module.finrank k R = Nat.card Q := by
    rw [(MonoidAlgebra.coeffLinearEquiv k (S := k) (M := Q)).finrank_eq]
    rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
  have hq : 2 < Nat.card Q := by
    by_contra! small
    have pos : 0 < Nat.card Q := Nat.card_pos
    rcases (show Nat.card Q = 1 ∨ Nat.card Q = 2 by omega) with hs | hs
    · letI := (Nat.card_eq_one_iff_unique.mp hs).1
      exact hnc inferInstance
    · exact hnc (isCyclic_of_prime_card hs)
  have hE : 2 ≤ Module.finrank k E := by
    by_contra! small
    exact hnc (PeriodicAutomorphismSequences.Elementary.isCyclic_of_modP_finrank_le_one p hpQ
      (Nat.le_of_lt_succ small))
  have hexact := kernel_dimension (k := k) hd.le f
  rw [hR] at hexact
  have minimal := augmentation_zero_of_norm_kernel f hn
  apply MannOdd.Dimension.center_rank_le_two hq hE hd hexact ht (target_le_cokernel ε f minimal)
  exact groupAlgebra_generator_bound (E := E) (PeriodicAutomorphismSequences.Elementary.modPProjection p Q)
    (PeriodicAutomorphismSequences.Elementary.modPProjection_surjective p Q) f minimal

end GroupAlgebra
section Cofree
open CategoryTheory MannOdd.Restriction
variable {k Q X Y : Type} [Field k] [Group Q] [Finite Q]
  [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]

noncomputable def cofreeCoordinates :
    cofree k Q X ≃ₗ[k] (Fin (Module.finrank k X) → MonoidAlgebra k Q) where
  toFun x i := MonoidAlgebra.ofCoeff <| Finsupp.equivFunOnFinite.symm
    (fun g : Q => (Module.finBasis k X).equivFun (x g⁻¹) i)
  invFun a g := (Module.finBasis k X).equivFun.symm (fun i => (a i).coeff g⁻¹)
  left_inv x := by
    funext g
    change (Module.finBasis k X).equivFun.symm
      (fun i => (Module.finBasis k X).equivFun (x g⁻¹⁻¹) i) = x g
    rw [inv_inv]
    exact (Module.finBasis k X).equivFun.symm_apply_apply (x g)
  right_inv a := by
    funext i
    apply MonoidAlgebra.coeff_injective; apply Finsupp.ext
    intro g
    change (Module.finBasis k X).equivFun
      ((Module.finBasis k X).equivFun.symm (fun j => (a j).coeff g⁻¹⁻¹)) i = _
    rw [inv_inv, LinearEquiv.apply_symm_apply]
  map_add' a b := by
    funext i
    apply MonoidAlgebra.coeff_injective; apply Finsupp.ext
    intro g
    exact congrFun (map_add (Module.finBasis k X).equivFun (a g⁻¹) (b g⁻¹)) i
  map_smul' r a := by
    funext i
    apply MonoidAlgebra.coeff_injective; apply Finsupp.ext
    intro g
    exact congrFun (map_smul (Module.finBasis k X).equivFun r (a g⁻¹)) i

theorem cofreeCoordinates_action (g : Q) (x : cofree k Q X) :
    cofreeCoordinates ((cofree k Q X).ρ g x) =
      MonoidAlgebra.of k Q g • cofreeCoordinates x := by
  funext i
  apply MonoidAlgebra.coeff_injective; apply Finsupp.ext
  intro s
  calc
    _ = (Module.finBasis k X).equivFun (x (s⁻¹ * g)) i := rfl
    _ = 1 * (cofreeCoordinates x i).coeff (g⁻¹ * s) := by
      change _ = 1 * (Module.finBasis k X).equivFun (x (g⁻¹ * s)⁻¹) i
      simp
    _ = _ := (MonoidAlgebra.coeff_single_mul_apply (cofreeCoordinates x i) 1 g s).symm

theorem cofreeCoordinates_norm_invariants
    (a : Fin (Module.finrank k X) → MonoidAlgebra k Q) :
    (cofreeCoordinates (k := k) (Q := Q) (X := X)).symm (groupNorm k Q • a) ∈
      (cofree k Q X).ρ.invariants := by
  intro g
  funext s
  change (Module.finBasis k X).equivFun.symm (fun i => (groupNorm k Q * a i).coeff (s * g)⁻¹) =
    (Module.finBasis k X).equivFun.symm (fun i => (groupNorm k Q * a i).coeff s⁻¹)
  simp only [norm_mul_coefficient]

noncomputable def cofreeMatrix (φ : cofree k Q X ⟶ cofree k Q Y) :
    (Fin (Module.finrank k X) → MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q]
      (Fin (Module.finrank k Y) → MonoidAlgebra k Q) := by
  let a := cofreeCoordinates (k := k) (Q := Q) (X := X)
  let b := cofreeCoordinates (k := k) (Q := Q) (X := Y)
  let ψ := b.toLinearMap.comp (φ.hom.toLinearMap.comp a.symm.toLinearMap)
  refine { toFun := ψ, map_add' := ψ.map_add, map_smul' := ?_ }
  intro r v
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    have hregular : a.symm (MonoidAlgebra.of k Q g • v) =
        (cofree k Q X).ρ g (a.symm v) := by
      apply a.injective
      rw [a.apply_symm_apply, cofreeCoordinates_action, a.apply_symm_apply]
    change b (φ.hom (a.symm (MonoidAlgebra.of k Q g • v))) =
      MonoidAlgebra.of k Q g • b (φ.hom (a.symm v))
    rw [hregular, Rep.hom_comm_apply, cofreeCoordinates_action]
  | add r s hr hs =>
    change ψ ((r + s) • v) = (r + s) • ψ v
    simp only [add_smul, map_add, hr, hs, RingHom.id_apply]
  | smul s r hr =>
    change ψ ((s • r) • v) = (s • r) • ψ v
    simp only [smul_assoc, map_smul, hr, RingHom.id_apply]

theorem cofree_invariants_le_range (A : Rep k Q) [FiniteDimensional k A]
    (i : A ⟶ cofree k Q A.ρ.invariants) (hi : Function.Injective i.hom) :
    (cofree k Q A.ρ.invariants).ρ.invariants ≤ LinearMap.range i.hom.toLinearMap := by
  let b := cofree k Q A.ρ.invariants
  letI : FiniteDimensional k b := by
    change FiniteDimensional k (Q → A.ρ.invariants)
    infer_instance
  let fi : A.ρ.invariants →ₗ[k] b.ρ.invariants := ((Rep.invariantsFunctor k Q).map i).hom
  have hfi : Function.Injective fi := fun x y h =>
    Subtype.ext (hi (congrArg Subtype.val h))
  have hdim : Module.finrank k A.ρ.invariants = Module.finrank k b.ρ.invariants :=
    (cofreeFixed (k := k) (Q := Q) (X := A.ρ.invariants)).finrank_eq.symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hfi
  intro x hx
  obtain ⟨a, ha⟩ := hsurj ⟨x, hx⟩
  exact ⟨a.1, congrArg Subtype.val ha⟩

theorem small_module_fixed_rank {p : Nat} [Fact p.Prime]
    (hpQ : IsPGroup p Q) (hnc : ¬ IsCyclic Q)
    (A : Rep (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (hd : Module.finrank (ZMod p) (groupCohomology.H1 A) <
      Module.finrank (ZMod p) A.ρ.invariants)
    (ht : Module.finrank (ZMod p) A ≤ Nat.card Q + 2) :
    Module.finrank (ZMod p) A.ρ.invariants -
      Module.finrank (ZMod p) (groupCohomology.H1 A) = 1 ∧
      Module.finrank (ZMod p) (groupCohomology.H1 A) ≤ 1 ∧
      Module.finrank (ZMod p) A.ρ.invariants ≤ 2 := by
  classical
  let k := ZMod p
  letI : Fintype Q := Fintype.ofFinite Q
  let B := cofree k Q A.ρ.invariants
  letI : FiniteDimensional k B := by
    change FiniteDimensional k (Q → A.ρ.invariants)
    infer_instance
  obtain ⟨i, hi⟩ := exists_cofree_embedding hpQ A
  let C := quotientRange i
  letI : FiniteDimensional k C := by
    change FiniteDimensional k (B ⧸ LinearMap.range i.hom.toLinearMap)
    infer_instance
  let q : B ⟶ C := quotientRangeMap i
  have hq : Function.Surjective q.hom := quotientRangeMap_surjective i
  have hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap := quotientRangeMap_exact i
  have hC : Module.finrank k C.ρ.invariants = Module.finrank k (groupCohomology.H1 A) := by
    have e := fixedEuler (B := B) (C := C) i q hi hq hex cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := Q) (X := A.ρ.invariants)).finrank_eq] at e
    exact Nat.add_left_cancel (e.symm.trans (Nat.add_comm _ _))
  obtain ⟨j, hj⟩ := exists_cofree_embedding hpQ C
  let a := cofreeCoordinates (k := k) (Q := Q) (X := A.ρ.invariants)
  let b := cofreeCoordinates (k := k) (Q := Q) (X := C.ρ.invariants)
  let f := cofreeMatrix (q ≫ j)
  have f_apply (v) : f v = b (j.hom (q.hom (a.symm v))) := rfl
  have mem_ker (v) : v ∈ LinearMap.ker (f.restrictScalars k) ↔
      a.symm v ∈ LinearMap.range i.hom.toLinearMap := by
    rw [hex]
    change f v = 0 ↔ q.hom (a.symm v) = 0
    rw [f_apply, ← b.map_zero, b.injective.eq_iff, ← map_zero j.hom, hj.eq_iff]
  let inc := a.toLinearMap.comp i.hom.toLinearMap
  have hker : LinearMap.ker (f.restrictScalars k) = LinearMap.range inc := by
    ext v
    rw [mem_ker]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, (congrArg a hz).trans (a.apply_symm_apply v)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, (a.symm_apply_apply (i.hom z)).symm⟩
  have hn : ∀ v, f (groupNorm k Q • v) = 0 := by
    intro v
    apply (mem_ker _).mpr
    exact cofree_invariants_le_range A i hi (cofreeCoordinates_norm_invariants v)
  have hti : Module.finrank k (LinearMap.ker (f.restrictScalars k)) ≤ Nat.card Q + 2 := by
    rw [hker, LinearMap.finrank_range_of_inj (f := inc) (a.injective.comp hi)]
    exact ht
  have hdi : Module.finrank k C.ρ.invariants < Module.finrank k A.ρ.invariants := by
    rwa [hC]
  obtain ⟨defect, _, boundH, boundU⟩ := free_ranks_of_small_kernel hpQ hnc hdi f hn hti
  rw [hC] at defect boundH
  exact ⟨defect, boundH, boundU⟩

end Cofree
end MannOdd.Copresentation

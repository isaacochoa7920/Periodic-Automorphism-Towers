import FiniteAutomorphismCycles.UniqueTwo

/-! Exclude the remaining noncyclic case by strict growth and conclude the nilpotent classification. -/

open scoped IsMulCommutative

open scoped commutatorElement

namespace MannPeriodic.TwoLargeQuotient
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction MannOdd.LocalCocycles
local notation "k" => ZMod 2
variable {P : Type} [Group P] [Finite P]

private def subgroupOfSpace (W : Subgroup P) [W.Normal]
    (S : Submodule k (relativeRepresentation W 2)) : Subgroup P where
  carrier := {x | ∃ v : relativeRepresentation W 2, v ∈ S ∧ v.toMul.val = x}
  one_mem' := ⟨0,S.zero_mem,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨v+w,S.add_mem hv hw,rfl⟩
  inv_mem' := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨-v,S.neg_mem hv,rfl⟩

private theorem subgroup_space_data (W : Subgroup P) [W.Normal]
    (hW : IsElementaryAt 2 W) (S : Submodule k (relativeRepresentation W 2))
    (stable : ∀ (g : P ⧸ W) (v : relativeRepresentation W 2), v ∈ S →
      (relativeRepresentation W 2).ρ g v ∈ S) :
    let X := subgroupOfSpace W S
    ∃ _ : X.Normal, X ≤ W ∧ finrank k (relativeRepresentation X 2) = finrank k S := by
  classical
  let X := subgroupOfSpace W S
  letI : X.Normal := ⟨by
    rintro _ ⟨v,hv,rfl⟩ g
    exact ⟨_,stable (QuotientGroup.mk' W g) v hv,rfl⟩⟩
  have hx : X ≤ W := by
    rintro _ ⟨v,_,rfl⟩
    exact v.toMul.property.1
  have he : IsElementaryAt 2 X := ⟨fun x h => hW.1 x (hx h),fun x h y l => hW.2 x (hx h) y (hx l)⟩
  let i (s : S) : X := ⟨s.val.toMul.val,s.val,s.property,rfl⟩
  have hi : Function.Bijective i := by
    refine ⟨fun a b e => Subtype.ext (Additive.toMul.injective (Subtype.ext (congrArg (fun x : X => (x : P)) e))),?_⟩
    rintro ⟨x,v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,rfl⟩
  refine ⟨inferInstance,hx,?_⟩
  apply Nat.pow_right_injective (by decide : 1<2)
  change 2 ^ finrank k (relativeRepresentation X 2) = 2 ^ finrank k S
  rw [← RankDropGeometry.card_coefficient X he,← Nat.card_congr (Equiv.ofBijective i hi)]
  simpa only [Nat.card_zmod] using! Module.natCard_eq_pow_finrank (K := k) (V := S)

private theorem equal_at_codim_two (hP : IsPGroup 2 P) (W : Subgroup P) [W.Normal]
    (hW : IsElementaryAt 2 W) (V : Subgroup (MulAut P)) (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (hu : Subsingleton (MaximumElementaryAt 2 (MulAut P))) (equal : Nat.card V = Nat.card W)
    (large : Nat.card (P ⧸ W)+2 < finrank k (relativeRepresentation W 2))
    (X : Subgroup P) [X.Normal] (hx : X ≤ W)
    (dim : finrank k (relativeRepresentation X 2)+2=finrank k (relativeRepresentation W 2)) :
    relativeGroup X 2 = V := by
  by_contra ne
  exact (not_le_of_gt large) (TwoUniqueProper.proper_relative_dimension_bound hP W X hW hx 2
    (by decide) dim ((TwoUniqueProper.proper_relative_order X V hV hu ne).trans_eq equal))

private theorem quotient_killing_vector {Q : Type} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) (A : Rep.{0} k Q) [FiniteDimensional k A]
    (hbig : 3 ≤ finrank k (A ⧸ augmentationSubmodule A)) (v : A) :
    ∃ S : Submodule k A, v ∈ S ∧ finrank k S + 2 = finrank k A ∧
      ∀ (g : Q) (w : A), w ∈ S → A.ρ g w ∈ S := by
  classical
  let I := augmentationSubmodule A
  let L := Submodule.span k {I.mkQ v}
  let T := Rep.trivial k Q ((A ⧸ I) ⧸ L)
  letI : FiniteDimensional k T := inferInstanceAs (FiniteDimensional k ((A ⧸ I) ⧸ L))
  have hL := L.finrank_quotient_add_finrank
  have hline : finrank k L ≤ 1 := by
    by_cases h : I.mkQ v=0
    · change finrank k (Submodule.span k {I.mkQ v}) ≤ 1
      rw [h,Submodule.span_zero_singleton,finrank_bot]
      decide
    · exact (finrank_span_singleton h).le
  obtain ⟨B,f,hf,hB,hd⟩ := ElementaryQuotients.exists_equivariant_quotient hQ T 2
    (show 2 ≤ finrank k ((A ⧸ I) ⧸ L) by change 3 ≤ finrank k (A ⧸ I) at hbig; omega)
  letI : FiniteDimensional k B := hB
  let l : A →ₗ[k] B := f.hom.toLinearMap.comp (L.mkQ.comp I.mkQ)
  have hl := hf.comp (L.mkQ_surjective.comp I.mkQ_surjective)
  have zero : L.mkQ (I.mkQ v)=0 := (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton _))
  refine ⟨LinearMap.ker l,show f.hom (L.mkQ (I.mkQ v))=0 by rw [zero]; exact map_zero _,?_,?_⟩
  · have h := l.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective l from hl),finrank_top,hd] at h
    omega
  · intro g w hw
    have same : I.mkQ (A.ρ g w) = I.mkQ w := (Submodule.Quotient.eq I).mpr (displacement_mem A g w)
    exact (congrArg (fun a => f.hom (L.mkQ a)) same).trans hw

theorem top_eq_two (hP : IsPGroup 2 P) (W : Subgroup P) [W.Normal]
    (hW : IsElementaryAt 2 W) (V : Subgroup (MulAut P)) (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (hu : Subsingleton (MaximumElementaryAt 2 (MulAut P))) (equal : Nat.card V = Nat.card W)
    (large : Nat.card (P ⧸ W)+2 < finrank k (relativeRepresentation W 2))
    (hd : finrank k (H1 (relativeRepresentation W 2)) < finrank k (relativeRepresentation W 2).ρ.invariants) :
    finrank k ((relativeRepresentation W 2) ⧸ augmentationSubmodule (relativeRepresentation W 2)) = 2 := by
  classical
  let A := relativeRepresentation W 2
  let I := augmentationSubmodule A
  letI := Fintype.ofFinite (P ⧸ W)
  change Nat.card (P ⧸ W)+2 < finrank k A at large
  have lo := SquareZeroKernel.two_le_coinvariants (hP.to_quotient W) A (by omega)
  change finrank k (A ⧸ I)=2
  refine Nat.le_antisymm ?_ lo
  apply Nat.le_of_not_gt
  intro hi
  have contains (w : A) : ∃ (X : Subgroup P) (_ : X.Normal), X ≤ W ∧
      w.toMul.val ∈ X ∧ relativeGroup X 2 = V := by
    obtain ⟨S,hw,hs,stable⟩ := quotient_killing_vector (hP.to_quotient W) A hi w
    obtain ⟨hX,hXW,hdim⟩ := subgroup_space_data W hW S stable
    let X := subgroupOfSpace W S
    letI : X.Normal := hX
    exact ⟨X,inferInstance,hXW,⟨w,hw,rfl⟩,equal_at_codim_two hP W hW V hV hu equal large X hXW (hdim ▸ hs)⟩
  have central (a : MulAut P) (ha : a ∈ V) (w : P) (hw : w ∈ W) : a w = w := by
    let v : A := Additive.ofMul ⟨w,hw,fun y hy => hW.2 _ hw _ hy,hW.1 _ hw⟩
    obtain ⟨X,hX,_,hv,eq⟩ := contains v
    letI : X.Normal := hX
    exact ((mem_relativeGroup_iff X 2 a).mp (eq ▸ ha)).1 w hv
  obtain ⟨X,hX,hXW,_,eq⟩ := contains 0
  letI : X.Normal := hX
  have le : V ≤ relativeGroup W 2 := by
    intro a ha
    refine (mem_relativeGroup_iff W 2 a).mpr ⟨central a ha,fun g => ?_⟩
    have hm := hXW (((mem_relativeGroup_iff X 2 a).mp (eq ▸ ha)).2 g).1
    exact ⟨hm,fun y hy => hW.2 _ hm _ hy,hW.1 _ hm⟩
  have sz := Subgroup.card_le_of_le le
  rw [equal,RankDropGeometry.card_coefficient W hW,RankDropGeometry.card_cocycles_actor] at sz
  have hz := cocycleDimension A
  have hm : finrank k A ≤ finrank k (cocycles₁ A) := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp sz
  change finrank k (H1 A) < finrank k A.ρ.invariants at hd
  change finrank k (cocycles₁ A) + finrank k A.ρ.invariants = finrank k A + finrank k (H1 A) at hz
  omega

end MannPeriodic.TwoLargeQuotient

namespace MannPeriodic.TwoPositiveMotion
open Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles
local notation "k" => ZMod 2
variable {P : Type} [Group P] [Finite P]

omit [Finite P] in

theorem motion_in_socle (W : Subgroup P) [W.Normal] (V : Subgroup (MulAut P))
    (hV : IsElementaryAt 2 V) (transport : W.map MulAut.conj ≤ V)
    (y : P) (hy : MulAut.conj y ∈ V) (v : relativeRepresentation W 2) :
    (relativeRepresentation W 2).ρ (QuotientGroup.mk' W y) v-v ∈ (relativeRepresentation W 2).ρ.invariants := by
  let A := relativeRepresentation W 2
  let d : A := A.ρ (QuotientGroup.mk' W y) v-v
  let w : P := v.toMul.val
  have cw := transport (mem_map_of_mem MulAut.conj v.toMul.property.1)
  have z : ⁅y,w⁆ ∈ center P := by
    rw [← OuterQuotient.ker_inner_marking,MonoidHom.mem_ker,map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hV.2 _ hy _ cw)
  have ce : d.toMul.val ∈ center P := by
    change (y*w*y⁻¹)/w ∈ center P
    rw [div_eq_mul_inv]
    exact z
  intro g
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective W g
  apply Additive.toMul.injective
  exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp ce x))

theorem comap_eq_of_no_central_involution (hP : IsPGroup 2 P) (W : Subgroup P) [W.Normal]
    (V : Subgroup (MulAut P)) [V.Normal] (transport : W.map MulAut.conj ≤ V)
    (exclude : ∀ y : P, MulAut.conj y ∈ V → QuotientGroup.mk' W y ∈ center (P ⧸ W) →
      orderOf (QuotientGroup.mk' W y)=2 → False) : V.comap MulAut.conj = W := by
  have hle : W ≤ V.comap MulAut.conj := (Subgroup.map_le_iff_le_comap).mp transport
  let f := QuotientGroup.map W V MulAut.conj hle
  have hk : f.ker = ⊥ := by
    by_contra hh
    obtain ⟨a,ha,hc,ho⟩ := UniqueMaximum.exists_central_prime_order 2 (hP.to_quotient W) f.ker hh
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective W a
    exact exclude x ((QuotientGroup.eq_one_iff (MulAut.conj x)).mp ha) hc ho
  refine le_antisymm ?_ hle
  intro x hx
  have h := (QuotientGroup.eq_one_iff (MulAut.conj x)).mpr hx
  have hm : QuotientGroup.mk' W x ∈ f.ker := h
  rw [hk] at hm
  exact (QuotientGroup.eq_one_iff x).mp hm

end MannPeriodic.TwoPositiveMotion

namespace MannPeriodic.TwoPositiveInside
open Module groupCohomology Subgroup MannOdd MannOdd.Transport MannOdd.Restriction
open MannOdd.RelativeCocycles
variable {P : Type} [Group P] [Finite P]

theorem large_of_inside (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P) (hΦ : W ≤ frattini P)
    (hnc : ¬ IsCyclic (P ⧸ W))
    (hd : finrank (ZMod 2) (H1 (relativeRepresentation W 2)) <
      finrank (ZMod 2) (relativeRepresentation W 2).ρ.invariants) :
    Nat.card (P ⧸ W)+2 < finrank (ZMod 2) (relativeRepresentation W 2) := by
  classical
  let A := relativeRepresentation W 2
  letI := Fintype.ofFinite (P ⧸ W)
  have hn : W≠⊥ := by
    intro hh
    have cs := RankDropGeometry.card_coefficient W hW.1
    have hw : Nat.card W=1 := hh ▸ card_bot
    rw [hw] at cs
    have dim : finrank (ZMod 2) A=0 := by
      by_contra h
      exact (one_lt_pow₀ (show 1<2 by decide) (Nat.pos_of_ne_zero h).ne').ne cs
    have hin := Submodule.finrank_le A.ρ.invariants
    change finrank (ZMod 2) A.ρ.invariants ≤ finrank (ZMod 2) A at hin
    change finrank (ZMod 2) (H1 A)<finrank (ZMod 2) A.ρ.invariants at hd
    omega
  apply Nat.lt_of_not_ge
  intro ht
  obtain ⟨delta,hh,_⟩ := Copresentation.small_module_fixed_rank (hP.to_quotient W) hnc A hd ht
  have lo := CokernelBounds.first_cohomology_lower (hP.to_quotient W) A hd.le
  rw [delta,Nat.mul_one] at lo
  have hp := FrattiniCofree.positive_H1 hP W hW.1 hΦ hn
  change 0<finrank (ZMod 2) (H1 A) at hp
  change finrank (ZMod 2) (H1 A)<finrank (ZMod 2) A.ρ.invariants at hd
  change finrank (ZMod 2) A≤Nat.card (P ⧸ W)+2 at ht
  have h1 : finrank (ZMod 2) (H1 A)=1 := by omega
  have hu : finrank (ZMod 2) A.ρ.invariants=2 := by omega
  have d : finrank (ZMod 2) A = Nat.card (P ⧸ W)+1 ∨ finrank (ZMod 2) A = Nat.card (P ⧸ W)+2 := by omega
  have bound (K : Subgroup (MulAut P)) (e : IsElementaryAt 2 K) : ¬2*Nat.card W≤Nat.card K := by
    have ub := cap W hW K e
    have pos : 0<Nat.card W := Nat.card_pos
    omega
  rcases d with dim | dim
  · obtain ⟨K,e,count⟩ := TwoExceptionalGrowth.q_add_one_relative_growth hP W hW.1 hnc hu h1 dim
    exact bound K e ((Nat.mul_comm _ _).le.trans count)
  · obtain ⟨S⟩ := TwoIndexTwoPresentation.exists_second_presentation (hP.to_quotient W) A hu h1 dim
    obtain ⟨c,hc,count⟩ := TwoNormalSecondCase.secondPresentation_strict hP W hW.1 hnc S
    let K := TwoNormalLifts.fixedKernel W c
    letI : K.Normal := TwoNormalLifts.fixedKernel_normal W c hc
    exact bound _ (RankDropGeometry.elementary_relative K) count

end MannPeriodic.TwoPositiveInside

namespace MannPeriodic.TwoExteriorInjection
open Subgroup Module groupCohomology MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction MannOdd.StrictTransport
variable {P : Type} [Group P] [Finite P]

theorem fixed_trace (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (W : Subgroup P) (hW : W ∈ MaximumElementaryAt 2 P) (hout : ¬ W ≤ frattini P)
    (V : Subgroup (MulAut P)) (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (unique : Subsingleton (MaximumElementaryAt 2 (MulAut P))) :
    ∀ a ∈ V, ∀ w ∈ W ⊓ frattini P, a w = w := by
  obtain ⟨D,hD,hd,hc,hf,hcard,_⟩ :=
    MannPeriodic.LineDetection.exists_detecting_shears_of_socle_le hP hSoc cap W hW hout
  have hm := MannPeriodic.LineDetection.maximum_product_of_disjoint cap D hd hc hcard W hW
    (MannOdd.LineDetection.detects_inner_intersection D W hW.1 hf)
  have eq : V = D ⊔ W.map MulAut.conj := congrArg Subtype.val
    (unique.elim (⟨V,hV⟩ : MaximumElementaryAt 2 (MulAut P)) ⟨_,hm⟩)
  have comm : ∀ a ∈ D, ∀ b ∈ W.map MulAut.conj, Commute a b := by
    rintro a ha _ ⟨x,_,rfl⟩
    exact commutes_conj_of_central_displacement a (hc a ha) x
  intro a ha w hw
  rw [eq,← SetLike.mem_coe,coe_sup_of_commuting D _ comm] at ha
  obtain ⟨d,hd',_,⟨x,hx,rfl⟩,rfl⟩ := ha
  rw [MulAut.mul_apply,MulAut.conj_apply,hW.1.2 _ hx _ hw.1,mul_assoc,mul_inv_cancel,mul_one]
  exact (ShearImage.all_shears_fix_iff hP hSoc w).mpr hw.2 d (hD hd')

theorem no_involution (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P) (hout : ¬ W ≤ frattini P)
    (V : Subgroup (MulAut P)) (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (unique : Subsingleton (MaximumElementaryAt 2 (MulAut P))) (hnc : ¬ IsCyclic (P ⧸ W))
    (hd : finrank (ZMod 2) (H1 (relativeRepresentation W 2)) <
      finrank (ZMod 2) (relativeRepresentation W 2).ρ.invariants)
    (y : P) (hy : MulAut.conj y ∈ V) (ho : orderOf (QuotientGroup.mk' W y) = 2) : False := by
  let π := QuotientGroup.mk' (frattini P)
  have hker : π.ker = frattini P := QuotientGroup.ker_mk' _
  have hn : W.map π ≠ ⊥ := fun h => hout (((map_eq_bot_iff W).mp h).trans hker.le)
  have hi : (W ⊓ frattini P).relIndex W = 2 := by
    rw [inf_relIndex_left,← hker,relIndex_ker]
    exact ((Nat.dvd_prime Nat.prime_two).mp
      (FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hSoc cap W hW)).resolve_left
      (fun h => hn ((W.map π).eq_bot_of_card_eq h))
  let A := relativeRepresentation W 2
  let c := QuotientGroup.mk' W y
  let D := zpowers c
  have hcom (w : P) (hw : w ∈ W ⊓ frattini P) : Commute y w := mul_inv_eq_iff_eq_mul.mp
    (fixed_trace hP hSoc cap W hW hout V hV unique _ hy w hw)
  have sm := TwoMovingClosure.norm_rank_le_one W (W ⊓ frattini P) hi y hcom ho
  have lo := cyclicSubgroup_normRank (hP.to_quotient W) A c
  have idx : 2 ≤ D.index := D.one_lt_index_of_ne_top (fun h => hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨c,h⟩))
  have big := Nat.mul_le_mul_left D.index (show finrank (ZMod 2) (H1 A) + 1 ≤ finrank (ZMod 2) A.ρ.invariants from hd)
  rw [Nat.mul_add,Nat.mul_one] at big
  change finrank (ZMod 2) (LinearMap.range (cyclicNorm A c)) ≤ 1 at sm
  change D.index * _ ≤ finrank (ZMod 2) (LinearMap.range (cyclicNorm A c)) + D.index * _ at lo
  omega

end MannPeriodic.TwoExteriorInjection

namespace MannPeriodic.TwoFrattiniDimension
open CategoryTheory Module MannOdd MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction
open MannOdd.LocalCocycles
variable {P : Type} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]

theorem dual_fixed_le {Q : Type} [Group Q]
    (A : Rep (ZMod p) Q) [FiniteDimensional (ZMod p) A] :
    finrank (ZMod p) (Rep.of A.ρ.dual).ρ.invariants ≤
      finrank (ZMod p) (A ⧸ augmentationSubmodule A) := by
  let k := ZMod p
  let I := augmentationSubmodule A
  let B := Rep.of A.ρ.dual
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (A →ₗ[k] k))
  have kills (l : B.ρ.invariants) : I ≤ LinearMap.ker (l.1 : A →ₗ[k] k) := by
    apply iSup_le
    intro g
    rintro _ ⟨x,rfl⟩
    have hf := LinearMap.congr_fun (l.property g⁻¹) x
    change l.1 (A.ρ (g⁻¹)⁻¹ x)=l.1 x at hf
    change l.1 (A.ρ g x-x)=0
    rw [map_sub,←inv_inv g,hf,sub_self]
  let descend : B.ρ.invariants →ₗ[k] ((A ⧸ I) →ₗ[k] k) := {
    toFun := fun l => I.liftQ l.1 (kills l)
    map_add' := fun l m => LinearMap.ext (fun x => by obtain ⟨y,rfl⟩ := I.mkQ_surjective x; rfl)
    map_smul' := fun c l => LinearMap.ext (fun x => by obtain ⟨y,rfl⟩ := I.mkQ_surjective x; rfl) }
  have hi : Function.Injective descend := fun l m he => Subtype.ext (LinearMap.ext fun x =>
    LinearMap.congr_fun he (I.mkQ x))
  simpa only [Module.finrank_linearMap_self] using! LinearMap.finrank_le_finrank_of_injective (f:=descend) hi

end MannPeriodic.TwoFrattiniDimension

namespace MannPeriodic.TwoCentralMotionBound
open CategoryTheory Module Subgroup MannOdd MannOdd.Restriction MannOdd.LocalCocycles
variable {Q : Type} [Group Q] [Finite Q]

private abbrev k := ZMod 2

theorem bound (hQ : IsPGroup 2 Q) (A : Rep.{0} k Q) [FiniteDimensional k A]
    (a : Q) (ha : a ∈ center Q) (ho : orderOf a=2)
    (fixed : ∀ v : A, A.ρ a v-v ∈ A.ρ.invariants) :
    finrank k A ≤ ((zpowers a).index+1)*finrank k (A ⧸ augmentationSubmodule A) := by
  classical
  let D := zpowers a
  letI : D.Normal := {
    conj_mem := fun x hx g => by
      rw [mem_center_iff.mp (zpowers_le.mpr ha hx) g,mul_inv_cancel_right]; exact hx }
  let Y := Q ⧸ D
  let π := QuotientGroup.mk' D
  choose rep hrep using QuotientGroup.mk'_surjective D
  letI := Fintype.ofFinite Q
  letI := Fintype.ofFinite Y
  let B := Rep.of A.ρ.dual
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (A →ₗ[k] k))
  let X := B.ρ.invariants
  obtain ⟨i,hi⟩ := exists_cofree_embedding hQ B
  let ι : (A →ₗ[k] k) →ₗ[k] (Q→X) := i.hom.toLinearMap
  have ha1 : a≠1 := fun h => by simp [h] at ho
  have ha2 : a*a=1 := (pow_two a).symm.trans (ho ▸ pow_orderOf_eq_one a)
  have hai : a⁻¹=a := inv_eq_of_mul_eq_one_right ha2
  have dualFixed (l : B) (g:Q) : B.ρ g (B.ρ a l-l)=B.ρ a l-l := by
    apply LinearMap.ext
    intro v
    change l (A.ρ a⁻¹ (A.ρ g⁻¹ v)) - l (A.ρ g⁻¹ v) = l (A.ρ a⁻¹ v)-l v
    rw [hai,←map_sub,←map_sub]
    apply congrArg l
    have c : A.ρ a (A.ρ g⁻¹ v) = A.ρ g⁻¹ (A.ρ a v) :=
      DFunLike.congr_fun ((show Commute a g⁻¹ from (mem_center_iff.mp ha _).symm).map A.ρ).eq v
    rw [c,←map_sub,fixed v g⁻¹]
  have paired (l : B) (g:Q) : ι l (g*a)-ι l g=ι l a-ι l 1 := by
    let d := B.ρ a l-l
    have diff (h:Q) : ι d h=ι l (h*a)-ι l h := by
      change (ι (B.ρ a l-l)) h=_
      rw [ι.map_sub]
      have eq := congrArg (fun f : cofree k Q X => f h) (Rep.hom_comm_apply i a l)
      exact congrArg (· - ι l h) eq
    have same : ι d g=ι d 1 := by
      have eq := congrArg (fun f : cofree k Q X => f 1) (Rep.hom_comm_apply i g d)
      change ι (B.ρ g d) 1=ι d (1*g) at eq
      rw [one_mul,show B.ρ g d=d from dualFixed l g] at eq
      exact eq.symm
    exact (diff g).symm.trans (same.trans (by simpa only [one_mul] using! diff 1))
  have ca : Nat.card D=2 := (Nat.card_zpowers a).trans ho
  have hits {g:Q} (hg : g∈D) : g=1 ∨ g=a := by
    by_cases h : g=1
    · exact Or.inl h
    right
    obtain ⟨v,_,only⟩ := (Nat.card_eq_two_iff' (1:D)).mp ca
    exact congrArg Subtype.val ((only ⟨g,hg⟩ (fun he => h (congrArg Subtype.val he))).trans
      (only ⟨a,mem_zpowers a⟩ (fun he => ha1 (congrArg Subtype.val he))).symm)
  let fold : (Q→X) →ₗ[k] ((Y→X)×X) :=
    (LinearMap.pi (fun y:Y => LinearMap.proj (rep y))).prod ((LinearMap.proj a : (Q→X) →ₗ[k] X)-(LinearMap.proj (1:Q) : (Q→X) →ₗ[k] X))
  have infold : Function.Injective (fold.comp ι) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro l hl
    apply hi
    rw [map_zero]
    apply funext
    intro g
    change ι l g=0
    have hzero : fold (ι l)=0 := hl
    have hr (y:Y) : ι l (rep y)=0 := congrArg (fun p : ((Y→X)×X) => p.1 y) hzero
    have hd : ι l a-ι l 1=0 := congrArg Prod.snd hzero
    let r := rep (π g)
    have head : r⁻¹*g ∈ D := (QuotientGroup.eq_one_iff _).mp (by
      change π (r⁻¹*g)=1; rw [map_mul,map_inv,show π r=π g from hrep _,inv_mul_cancel])
    rcases hits head with hh | hh
    · have eq : g=r := (inv_mul_eq_one.mp hh).symm
      exact eq ▸ hr (π g)
    · have eq : g=r*a := inv_mul_eq_iff_eq_mul.mp hh
      exact (congrArg (ι l) eq).trans ((sub_eq_zero.mp ((paired l r).trans hd)).trans (hr _))
  have dims := LinearMap.finrank_le_finrank_of_injective (f:=fold.comp ι) infold
  rw [Module.finrank_linearMap_self,Module.finrank_prod,Module.finrank_pi_fintype] at dims
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,←Nat.card_eq_fintype_card] at dims
  change finrank k A ≤ D.index*finrank k X+finrank k X at dims
  exact dims.trans ((Nat.succ_mul D.index (finrank k X)).symm.le.trans
    (Nat.mul_le_mul_left _ (TwoFrattiniDimension.dual_fixed_le A)))

theorem two_generators (hQ : IsPGroup 2 Q) (A : Rep.{0} k Q) [FiniteDimensional k A]
    (ht : finrank k (A ⧸ augmentationSubmodule A) ≤ 2)
    (a : Q) (ha : a ∈ center Q) (ho : orderOf a=2)
    (fixed : ∀ v : A, A.ρ a v-v ∈ A.ρ.invariants) :
    finrank k A ≤ Nat.card Q+2 := by
  have h := (bound hQ A a ha ho fixed).trans (Nat.mul_le_mul_left _ ht)
  have c := (zpowers a).index_mul_card
  rw [Nat.card_zpowers,ho] at c
  omega

end MannPeriodic.TwoCentralMotionBound

namespace MannPeriodic.TwoPositiveInjection
open Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles
local notation "k" => ZMod 2
variable {P : Type} [Group P] [Finite P]

theorem comap_eq (hP : IsPGroup 2 P) (hs : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P)
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P)
    (V : Subgroup (MulAut P)) [V.Normal] (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (hu : Subsingleton (MaximumElementaryAt 2 (MulAut P))) (equal : Nat.card V = Nat.card W)
    (hnc : ¬ IsCyclic (P ⧸ W))
    (hd : finrank k (H1 (relativeRepresentation W 2)) < finrank k (relativeRepresentation W 2).ρ.invariants) :
    V.comap MulAut.conj = W := by
  classical
  have cap : RankCap 2 P := rankCap_iff.mpr (by rw [maximumOrder_eq hV,maximumOrder_eq hW,equal])
  by_cases inside : W ≤ frattini P
  · have large := TwoPositiveInside.large_of_inside hP cap W hW inside hnc hd
    have transport := TwoUniqueProper.large_inner_transport hP W hW.1 V hV hu equal large
    have topdim := TwoLargeQuotient.top_eq_two hP W hW.1 V hV hu equal large hd
    apply TwoPositiveMotion.comap_eq_of_no_central_involution hP W V transport
    intro y hy hc ho
    have small := TwoCentralMotionBound.two_generators (hP.to_quotient W) (relativeRepresentation W 2)
      topdim.le (QuotientGroup.mk' W y) hc ho (TwoPositiveMotion.motion_in_socle W V hV.1 transport y hy)
    exact (not_le_of_gt large) small
  · have transport := (TwoUniqueTransport.outside_inner_transport hP hs cap W hW inside V hV hu).1
    apply TwoPositiveMotion.comap_eq_of_no_central_involution hP W V transport
    exact fun y hy _ ho => TwoExteriorInjection.no_involution hP hs cap W hW inside V hV hu hnc hd y hy ho

end MannPeriodic.TwoPositiveInjection

namespace MannPeriodic.TwoQuotientCharacterLift
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.ExtensionFactors MannOdd.Restriction
noncomputable section
variable {k Q P : Type} [Field k] [Group Q] [Group P] {A : Rep k Q}
    (S : GroupExtension (Multiplicative A) P Q)

private theorem multiply_coordinates (act : CompatibleAction S) (s : S.Section)
    (v w : A) (g h : Q) :
    (inlA S v * s g) * (inlA S w * s h) =
      inlA S (v + A.ρ g w + factor S s g h) * s (g*h) := by
  have e := act (s g) w
  rw [s.rightHom_section] at e
  rw [inlA_add,inlA_add,e,inl_factor]
  group

private def pullCocycle (α : MulAut Q) (hα : ∀ g, A.ρ (α g) = A.ρ g)
    (f : cocycles₂ A) : cocycles₂ A :=
  ⟨fun x => f (α x.1,α x.2),(mem_cocycles₂_iff _).mpr fun g h l => by
    have e := (mem_cocycles₂_iff _).mp f.property (α g) (α h) (α l)
    simpa only [hα,map_mul] using! e⟩

theorem lift_of_factor_difference [Finite P] (act : CompatibleAction S) (s : S.Section)
    (hs : s 1 = 1) (α : MulAut Q) (hα : ∀ g, A.ρ (α g) = A.ρ g)
    (hclass : ∃ t : Q → A, ∀ g h, A.ρ g (t h) - t (g*h) + t g =
      factor S s g h - factor S s (α g) (α h)) :
    ∃ β : MulAut P, (∀ x : P, S.rightHom (β x) = α (S.rightHom x)) ∧
      ∀ v : A, β (inlA S v) = inlA S v := by
  obtain ⟨t,ht⟩ := hclass
  have ht0 : t 1 = 0 := by
    simpa only [one_mul,map_one,one_apply_eq_self,sub_self,zero_add] using! ht 1 1
  let w (x : P) := coordinate S s x + t (S.rightHom x)
  let f : P →* P := MonoidHom.mk' (fun x => inlA S (w x) * s (α (S.rightHom x))) (by
    intro x y
    rw [multiply_coordinates S act s, map_mul,map_mul]
    congr 2
    dsimp only [w]
    rw [coordinate_mul S act s,map_mul,hα,map_add]
    have h := ht (S.rightHom x) (S.rightHom y)
    rw [← eq_sub_iff_add_eq.mp h]
    abel)
  have hf (x : P) : S.rightHom (f x) = α (S.rightHom x) := by
    change S.rightHom (inlA S (w x) * s _) = _
    rw [map_mul,S.rightHom_inl,one_mul,s.rightHom_section]
  have hw (v : A) : f (inlA S v) = inlA S v := by
    change inlA S (coordinate S s (inlA S v) + t (S.rightHom (inlA S v))) *
      s (α (S.rightHom (inlA S v))) = inlA S v
    rw [coordinate_inl S s hs,S.rightHom_inl,ht0,add_zero,map_one,hs,mul_one]
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro x hx
    have hxk : x ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom]
      apply α.injective
      change α (S.rightHom x) = α 1
      rw [← hf,hx,map_one,map_one]
    obtain ⟨v,rfl⟩ := hxk
    exact (hw v.toAdd).symm.trans hx
  exact ⟨MulEquiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,hf,hw⟩

theorem lift_at_detecting_cyclic {p : ℕ} [Fact p.Prime] {Q P : Type} [Group Q] [Group P]
    [Finite Q] [Finite P] (hQ : IsPGroup p Q) (A : Rep (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (S : GroupExtension (Multiplicative A) P Q) (act : CompatibleAction S)
    (hbound : finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants)
    (a : Q) (ho : orderOf a = p) (ha : A.ρ a = 1)
    (α : MulAut Q) (hα : ∀ g, A.ρ (α g) = A.ρ g) (hfix : α a = a) :
    ∃ β : MulAut P, (∀ x, S.rightHom (β x) = α (S.rightHom x)) ∧
      ∀ v : A, β (inlA S v) = inlA S v := by
  let s := normalizedSection S
  let f := factorCocycle S act s
  let d := f - pullCocycle α hα f
  have hi := DegreeTwoDetection.prime_H2restriction_injective_of_trivial hQ A hbound a ho ha
  have hz : H2π A d = 0 := by
    apply hi
    rw [map_zero]
    apply DegreeTwoDetection.H2restriction_π_eq_zero_of_coboundary
    have same (x : zpowers a) : α x.val = x.val := by
      obtain ⟨n,hn⟩ := x.property
      rw [← hn,map_zpow,hfix]
    have res : (fun x : zpowers a × zpowers a => d.val (x.1.val,x.2.val)) = 0 := by
      funext x
      change f (x.1.val,x.2.val) - f (α x.1.val,α x.2.val) = 0
      rw [same,same,sub_self]
    rw [res]
    exact Submodule.zero_mem _
  obtain ⟨t,ht⟩ := (H2π_eq_zero_iff _).mp hz
  apply lift_of_factor_difference S act s (normalizedSection_one S) α hα
  exact ⟨t,fun g h => congrFun ht (g,h)⟩

end
end MannPeriodic.TwoQuotientCharacterLift

namespace MannPeriodic.TwoCompatiblePairs
open Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles
variable {P : Type} [Group P] (W : Subgroup P) [W.Characteristic]

def pair : MulAut P →* MulAut (P ⧸ W) × MulAut W where
  toFun β := (QuotientGroup.congr W W β (characteristic_iff_map_eq.mp inferInstance β),
    (β.subgroupMap W).trans (MulEquiv.subgroupCongr (characteristic_iff_map_eq.mp inferInstance β)))
  map_one' := by
    apply Prod.ext
    · ext q
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective W q
      rfl
    · ext x; rfl
  map_mul' β γ := by
    apply Prod.ext
    · ext q
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective W q
      rfl
    · ext x; rfl

theorem ker_pair {p : ℕ} (hW : IsElementaryAt p W) : (pair W).ker = relativeGroup W p := by
  have hcen : elementaryCenter W p = W := le_antisymm (elementaryCenter_le _ _)
    (fun x hx => ⟨hx,fun y hy => hW.2 x hx y hy,hW.1 x hx⟩)
  ext β
  rw [mem_relativeGroup_iff,hcen]
  change pair W β = 1 ↔ _
  constructor
  · intro e
    have ef := congrArg Prod.fst e
    have es := congrArg Prod.snd e
    refine ⟨fun x hx => congrArg (fun u : W => u.val) (DFunLike.congr_fun es (⟨x,hx⟩ : W)),fun x => ?_⟩
    apply (QuotientGroup.eq_one_iff _).mp
    have h := DFunLike.congr_fun ef (QuotientGroup.mk' W x)
    change QuotientGroup.mk' W (β x) = QuotientGroup.mk' W x at h
    change QuotientGroup.mk' W (β x*x⁻¹) = 1
    rw [map_mul,map_inv,h,mul_inv_cancel]
  · rintro ⟨hfix,hdisp⟩
    apply Prod.ext
    · ext x
      obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective W x
      apply mul_inv_eq_one.mp
      change QuotientGroup.mk' W (β v) * (QuotientGroup.mk' W v)⁻¹ = 1
      rw [← map_inv,← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr (hdisp v)
    · ext x
      exact hfix x.val x.property

noncomputable def quotientPairEquiv {p : ℕ} (hW : IsElementaryAt p W)
    (V : Subgroup (MulAut P)) [V.Normal] (hV : V = relativeGroup W p) :
    (MulAut P ⧸ V) ≃* (pair W).range :=
  (QuotientGroup.quotientMulEquivOfEq (hV.trans (ker_pair W hW).symm)).trans
    (QuotientGroup.quotientKerEquivRange (pair W))

theorem pair_inner (x : P) :
    pair W (MulAut.conj x) = (MulAut.conj (QuotientGroup.mk' W x),MulAut.conjNormal x) := by
  apply Prod.ext
  · ext q
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective W q
    change QuotientGroup.mk' W (x*y*x⁻¹) = _
    rw [map_mul,map_mul,map_inv]
    rfl
  · ext y; rfl

end MannPeriodic.TwoCompatiblePairs

namespace MannPeriodic.TwoSingularShears
open CategoryTheory Module groupCohomology Subgroup MannOdd MannOdd.Transport
open MannOdd.RelativeCocycles MannOdd.ExtensionFactors MannOdd.NonfaithfulConclusion
open MannPeriodic.TwoCompatiblePairs
noncomputable section
variable {Q : Type} [Group Q]

theorem central_cyclic_normal (a : Q) (hc : a ∈ center Q) : (zpowers a).Normal where
  conj_mem x hx g := by rw [mem_center_iff.mp (zpowers_le.mpr hc hx) g,mul_inv_cancel_right]; exact hx

def charactersToAut (a : Q) (hc : a ∈ center Q) [(zpowers a).Normal] :
    ((Q ⧸ zpowers a) →* zpowers a) →* MulAut Q :=
  CentralCharacters.shearHom (zpowers a).subtype (QuotientGroup.mk' (zpowers a))
    (fun z => zpowers_le.mpr hc z.property) (fun z => (QuotientGroup.eq_one_iff _).mpr z.property)

theorem charactersToAut_injective (a : Q) (hc : a ∈ center Q) [(zpowers a).Normal] :
    Function.Injective (charactersToAut a hc) :=
  CentralCharacters.shear_injective _ _ (fun z => zpowers_le.mpr hc z.property)
    (fun z => (QuotientGroup.eq_one_iff _).mpr z.property) Subtype.val_injective (QuotientGroup.mk'_surjective _)

theorem charactersToAut_fixes (a : Q) (hc : a ∈ center Q) [(zpowers a).Normal]
    (χ : (Q ⧸ zpowers a) →* zpowers a) : charactersToAut a hc χ a = a :=
  CentralCharacters.shear_fixes_image _ _ (fun z => zpowers_le.mpr hc z.property)
    (fun z => (QuotientGroup.eq_one_iff _).mpr z.property) χ ⟨a,mem_zpowers a⟩

theorem character_commutes_inner (a : Q) (hc : a ∈ center Q) [(zpowers a).Normal]
    (χ : (Q ⧸ zpowers a) →* zpowers a) (x : Q) : Commute (charactersToAut a hc χ) (MulAut.conj x) := by
  apply commutes_conj_of_central_displacement
  intro y
  change (χ (QuotientGroup.mk' (zpowers a) y) : Q) * y * y⁻¹ ∈ center Q
  rw [mul_inv_cancel_right]
  exact zpowers_le.mpr hc (χ _).property

variable {P : Type} [Group P] [Finite P] (W : Subgroup P) [W.Characteristic]

theorem character_pair_mem (hP : IsPGroup 2 P) (hW : IsElementaryAt 2 W)
    (hbound : finrank (ZMod 2) (H1 (relativeRepresentation W 2)) ≤
      finrank (ZMod 2) (relativeRepresentation W 2).ρ.invariants)
    (a : P ⧸ W) (hc : a ∈ center (P ⧸ W)) (ho : orderOf a = 2)
    (ha : (relativeRepresentation W 2).ρ a = 1) [(zpowers a).Normal]
    (χ : ((P ⧸ W) ⧸ zpowers a) →* zpowers a) :
    (charactersToAut a hc χ,1) ∈ (pair W).range := by
  let A := relativeRepresentation W 2
  let S := elementaryExtension W 2 hW
  let α := charactersToAut a hc χ
  have hker : zpowers a ≤ A.ρ.ker := zpowers_le.mpr ha
  have hα (x : P ⧸ W) : A.ρ (α x) = A.ρ x := by
    change A.ρ ((χ (QuotientGroup.mk' (zpowers a) x) : P ⧸ W) * x) = A.ρ x
    rw [map_mul,show A.ρ (χ (QuotientGroup.mk' (zpowers a) x) : P ⧸ W) = 1 from hker (χ _).property,one_mul]
  obtain ⟨β,hq,hw⟩ := TwoQuotientCharacterLift.lift_at_detecting_cyclic (hP.to_quotient W) A S
    (elementaryExtension_compatible W 2 hW) hbound a ho ha α hα (charactersToAut_fixes a hc χ)
  refine ⟨β,Prod.ext ?_ ?_⟩
  · ext q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective W q
    exact hq x
  · ext w
    let v : A := Additive.ofMul (⟨w.val,w.property,fun y hy => hW.2 _ w.property y hy,
      hW.1 _ w.property⟩ : elementaryCenter W 2)
    exact hw v

def characterEmbedding (hP : IsPGroup 2 P) (hW : IsElementaryAt 2 W)
    (hbound : finrank (ZMod 2) (H1 (relativeRepresentation W 2)) ≤
      finrank (ZMod 2) (relativeRepresentation W 2).ρ.invariants)
    (a : P ⧸ W) (hc : a ∈ center (P ⧸ W)) (ho : orderOf a = 2)
    (ha : (relativeRepresentation W 2).ρ a = 1) [(zpowers a).Normal] :
    (((P ⧸ W) ⧸ zpowers a) →* zpowers a) →* (pair W).range :=
  ((charactersToAut a hc).prod 1).codRestrict (pair W).range (character_pair_mem W hP hW hbound a hc ho ha)

theorem characterEmbedding_injective (hP : IsPGroup 2 P) (hW : IsElementaryAt 2 W)
    (hbound : finrank (ZMod 2) (H1 (relativeRepresentation W 2)) ≤
      finrank (ZMod 2) (relativeRepresentation W 2).ρ.invariants)
    (a : P ⧸ W) (hc : a ∈ center (P ⧸ W)) (ho : orderOf a = 2)
    (ha : (relativeRepresentation W 2).ρ a = 1) [(zpowers a).Normal] :
    Function.Injective (characterEmbedding W hP hW hbound a hc ho ha) :=
  fun _ _ he => charactersToAut_injective a hc (congrArg (fun x : (pair W).range => x.val.1) he)

theorem character_card_le_successor (hP : IsPGroup 2 P) (hW : IsElementaryAt 2 W)
    (hbound : finrank (ZMod 2) (H1 (relativeRepresentation W 2)) ≤
      finrank (ZMod 2) (relativeRepresentation W 2).ρ.invariants)
    (a : P ⧸ W) (hc : a ∈ center (P ⧸ W)) (ho : orderOf a = 2)
    (ha : (relativeRepresentation W 2).ρ a = 1) [(zpowers a).Normal]
    (V : Subgroup (MulAut P)) [V.Normal] (hV : V = relativeGroup W 2) :
    Nat.card (((P ⧸ W) ⧸ zpowers a) →* zpowers a) ≤ maximumOrder 2 (MulAut P ⧸ V) := by
  let f := characterEmbedding W hP hW hbound a hc ho ha
  have hi := characterEmbedding_injective W hP hW hbound a hc ho ha
  have he : IsElementaryAt 2 f.range := by
    constructor
    · rintro _ ⟨χ,rfl⟩
      rw [← map_pow,show χ^2=1 from MonoidHom.ext fun x => by
        change χ x ^ 2 = 1
        rw [← ho,← Nat.card_zpowers a]
        exact pow_card_eq_one']
      exact map_one _
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact ((Commute.all x y).map f).eq
  rw [maximumOrder_congr (p := 2) (quotientPairEquiv W hW V hV),Nat.card_congr (MonoidHom.ofInjective hi).toEquiv]
  exact elementary_card_le he

end
end MannPeriodic.TwoSingularShears

namespace MannPeriodic.TwoSingularSmall
open CategoryTheory Module groupCohomology Subgroup MannOdd MannOdd.Transport
open MannOdd.RelativeCocycles MannOdd.ExtensionFactors MannOdd.NonfaithfulConclusion
open MannPeriodic.TwoSingularShears
noncomputable section

private abbrev k := ZMod 2

theorem four_le_characters {H G : Type} [Group H] [Finite H] [Group G]
    (hH : IsPGroup 2 H) (hn : ¬ IsCyclic H) (a : G) (ho : orderOf a = 2) :
    4 ≤ Nat.card (H →* zpowers a) := by
  let e : Multiplicative k ≃* zpowers a := mulEquivOfPrimeCardEq (Nat.card_zmod 2) ((Nat.card_zpowers a).trans ho)
  let z (d : cocycles₁ (Rep.trivial k H k)) : H →* zpowers a :=
    e.toMonoidHom.comp (AddMonoidHom.toMultiplicative ((cocycles₁IsoOfIsTrivial _ |>.hom) d))
  haveI : Finite (H →* zpowers a) := by
    letI : Finite (zpowers a) := Nat.finite_of_card_ne_zero ((Nat.card_zpowers a).trans ho ▸ by decide)
    exact Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hi : Function.Injective z := by
    intro d f he
    apply cocycles₁_ext
    intro g
    exact e.injective (DFunLike.congr_fun he g)
  exact (MannTwo.RegularCharacter.four_le_character_card hH hn).trans (Nat.card_le_card_of_injective z hi)

variable {Q P : Type} [Group Q] [Group P] [Finite Q] [Finite P]

omit [Finite P] in

theorem involution_lift (A : Rep k Q) [FiniteDimensional k A]
    (S : GroupExtension (Multiplicative A) P Q) (act : CompatibleAction S) (y : Q) (hy : orderOf y = 2)
    (hz : finrank k (H1 (Restriction.restrictRep (zpowers y).subtype A)) = 0) :
    ∃ u : P, S.rightHom u = y ∧ u^2=1 := by
  obtain ⟨x,hx⟩ := S.rightHom_surjective y
  have hxk : x^2 ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom,MonoidHom.mem_ker,map_pow,hx,← hy,pow_orderOf_eq_one]
  obtain ⟨v,hv⟩ := hxk
  have hfix : A.ρ y v.toAdd = v.toAdd := by
    apply S.inl_injective
    change inlA S (A.ρ y v.toAdd) = S.inl v
    rw [← hx,act]
    change x * S.inl v * x⁻¹ = S.inl v
    rw [hv]
    group
  have hnorm : Restriction.cyclicNorm A y v.toAdd = 0 := by
    rw [LocalCocycles.cyclicNorm_eq_displacement_pow A y hy,show 2-1=1 by decide,pow_one]
    exact sub_eq_zero.mpr hfix
  obtain ⟨b,hb⟩ := LocalCocycles.range_of_norm_zero A y hz v.toAdd hnorm
  have hb' : b + A.ρ y b = v.toAdd := by
    have hn : -b = b := neg_eq_of_add_eq_zero_left (by rw [← two_nsmul]; exact ZModModule.char_nsmul_eq_zero 2 b)
    simpa only [sub_eq_add_neg,hn,add_comm] using! hb
  have hpow : (inlA S b * x)^2 = 1 := by
    have hm := act x b
    rw [hx] at hm
    calc
      (inlA S b * x)^2 = (inlA S b * (x * inlA S b * x⁻¹)) * x^2 := by simp only [pow_two]; group
      _ = inlA S (b + A.ρ y b) * x^2 := by rw [← hm,inlA_add]
      _ = S.inl (v*v) := by rw [hb',← hv,map_mul]; rfl
      _ = 1 := by
        have vv : v*v = 1 := by
          change v.toAdd + v.toAdd = 0
          rw [← two_nsmul]; exact ZModModule.char_nsmul_eq_zero 2 _
        rw [vv,map_one]
  exact ⟨inlA S b*x,by rw [map_mul,S.rightHom_inl,one_mul,hx],hpow⟩

theorem all_involutions_in_small_kernel (hP : IsPGroup 2 P) (W : Subgroup P)
    (hW : W ∈ MaximumElementaryAt 2 P) (hun : Subsingleton (MaximumElementaryAt 2 P))
    (hsmall : Nat.card W ≤ 4) (y : P) (hy : y^2 = 1) : y ∈ W := by
  classical
  by_contra hout
  haveI : Nontrivial P := ⟨y,1,fun h => hout (h ▸ W.one_mem)⟩
  obtain ⟨v,_,hv,ho⟩ := UniqueMaximum.exists_central_prime_order 2 hP (⊤ : Subgroup P) top_ne_bot
  let C := zpowers v
  have cardC : Nat.card C = 2 := (Nat.card_zpowers v).trans ho
  have hCW : C ≤ W := zpowers_le.mpr (StrictTransport.elementaryCenter_le_maximum hW le_top
    ⟨mem_top _,fun x _ => (mem_center_iff.mp hv x).symm,ho ▸ pow_orderOf_eq_one v⟩)
  have hCe : IsElementaryAt 2 C := ⟨fun x hx => congrArg Subtype.val
    (show (⟨x,hx⟩ : C)^2 = 1 from cardC ▸ pow_card_eq_one'),fun x hx u _ =>
      (mem_center_iff.mp (zpowers_le.mpr hv hx) u).symm⟩
  obtain ⟨hel,hsize⟩ := DirectFactors.double_involution_subgroup C hCe y hy
    (fun x hx => (mem_center_iff.mp (zpowers_le.mpr hv hx) y)) (fun h => hout (hCW h))
  rw [cardC] at hsize
  have hm : C ⊔ zpowers y ∈ MaximumElementaryAt 2 P :=
    ⟨hel,fun D hD => (hW.2 D hD).trans (hsmall.trans hsize)⟩
  have eq := congrArg Subtype.val (hun.elim (⟨_,hm⟩ : MaximumElementaryAt 2 P) ⟨W,hW⟩)
  change C ⊔ zpowers y = W at eq
  exact hout (eq ▸ (mem_sup_right (mem_zpowers y) : y ∈ C ⊔ zpowers y))

theorem unique_involution_frattini {G : Type} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (hnc : ¬ IsCyclic G) (a : G) (huniq : ∀ y : G, orderOf y=2 → y=a) : a ∈ frattini G := by
  simp only [frattini,Order.radical,Subgroup.mem_iInf,Set.mem_ofPred_eq]
  intro M hM
  have ht : M ≠ ⊥ := by
    intro h
    have co : IsCoatom (⊥ : Subgroup G) := h ▸ hM
    have a1 : a ≠ 1 := by
      intro ha
      haveI : Nontrivial G := not_subsingleton_iff_nontrivial.mp (fun hs => hnc inferInstance)
      obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' 2 (hG.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
      have yy := huniq y hy
      rw [yy,ha,orderOf_one] at hy
      omega
    have hn : (⊥ : Subgroup G) < zpowers a := bot_lt_iff_ne_bot.mpr (by simpa using! a1)
    have eq := co.lt_iff.mp hn
    exact hnc ⟨⟨a,fun x => (show x ∈ zpowers a from eq ▸ mem_top x)⟩⟩
  haveI : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot _).mpr ht
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' 2
    ((hG.to_subgroup M).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  exact huniq y.val ((Subgroup.orderOf_coe y).trans hy) ▸ y.property

theorem quotient_unique_involution (hP : IsPGroup 2 P) (W : Subgroup P) [W.Normal]
    (hW : W ∈ MaximumElementaryAt 2 P) (hun : Subsingleton (MaximumElementaryAt 2 P))
    (hsmall : Nat.card W ≤ 4) (hbound : finrank k (H1 (relativeRepresentation W 2)) ≤
      finrank k (relativeRepresentation W 2).ρ.invariants)
    (a : P ⧸ W) (hc : a ∈ center (P ⧸ W)) (ho : orderOf a = 2)
    (ha : (relativeRepresentation W 2).ρ a = 1) :
    ∀ y : P ⧸ W, orderOf y = 2 → y=a := by
  let A := relativeRepresentation W 2
  let S := elementaryExtension W 2 hW.1
  let C := zpowers a
  have cardC : Nat.card C = 2 := (Nat.card_zpowers a).trans ho
  have hC (x : P ⧸ W) (hx : x ∈ C) : A.ρ x=1 := (show C ≤ A.ρ.ker from zpowers_le.mpr ha) hx
  intro y hy
  by_cases inside : y ∈ C
  · have a1 : (⟨a,mem_zpowers a⟩ : C) ≠ 1 := fun h => by
      have x := congrArg Subtype.val h
      change a = 1 at x
      simp [x] at ho
    have y1 : (⟨y,inside⟩ : C) ≠ 1 := fun h => by
      have x := congrArg Subtype.val h
      change y = 1 at x
      simp [x] at hy
    obtain ⟨_,_,unique⟩ := (Nat.card_eq_two_iff' (1 : C)).mp cardC
    exact congrArg Subtype.val ((unique _ y1).trans (unique _ a1).symm)
  · have hz := LocalCocycles.independent_line_H1_zero (hP.to_quotient W) A hbound C cardC
      (zpowers_le.mpr hc) hC y hy inside
    obtain ⟨v,hv,hv2⟩ := involution_lift A S (elementaryExtension_compatible W 2 hW.1) y hy hz
    have hin := all_involutions_in_small_kernel hP W hW hun hsmall v hv2
    have hy1 := (QuotientGroup.eq_one_iff v).mpr hin
    change QuotientGroup.mk' W v = y at hv
    have eq : y = 1 := hv.symm.trans hy1
    simp [eq] at hy

theorem noncyclic_small_growth (hP : IsPGroup 2 P) (W : Subgroup P) [W.Characteristic]
    (hW : W ∈ MaximumElementaryAt 2 P) (hun : Subsingleton (MaximumElementaryAt 2 P))
    (hsmall : Nat.card W ≤ 4) (hnc : ¬ IsCyclic (P ⧸ W))
    (hbound : finrank k (H1 (relativeRepresentation W 2)) ≤ finrank k (relativeRepresentation W 2).ρ.invariants)
    (a : P ⧸ W) (hc : a ∈ center (P ⧸ W)) (ho : orderOf a = 2)
    (ha : (relativeRepresentation W 2).ρ a = 1)
    (V : Subgroup (MulAut P)) [V.Normal] (hV : V = relativeGroup W 2) :
    maximumOrder 2 (P ⧸ W) < maximumOrder 2 (MulAut P ⧸ V) := by
  let Q := P ⧸ W
  let C := zpowers a
  letI : C.Normal := central_cyclic_normal a hc
  have uniq := quotient_unique_involution hP W hW hun hsmall hbound a hc ho ha
  have hn : ¬ IsCyclic (Q ⧸ C) := fun h =>
    hnc (Thompson.cyclic_of_frattini_quotient C (zpowers_le.mpr
      (unique_involution_frattini (hP.to_quotient W) hnc a uniq)) h)
  have hfour := (four_le_characters ((hP.to_quotient W).to_quotient C) hn a ho).trans
    (character_card_le_successor W hP hW.1 hbound a hc ho ha V hV)
  have hmax : maximumOrder 2 Q ≤ 2 := by
    obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := Q) 2
    have hle : E ≤ C := by
      intro x hx
      by_cases he : x=1
      · exact he ▸ C.one_mem
      · rw [uniq x (orderOf_eq_prime (hE.1.1 x hx) he)]
        exact mem_zpowers _
    rw [maximumOrder_eq hE]
    exact (card_le_of_le hle).trans_eq ((Nat.card_zpowers a).trans ho)
  exact lt_of_le_of_lt hmax ((by decide : 2 < 4).trans_le hfour)

end
end MannPeriodic.TwoSingularSmall

namespace MannPeriodic.TwoSingularMotion
open CategoryTheory Module groupCohomology Subgroup MannOdd MannOdd.Transport
open MannOdd.RelativeCocycles MannOdd.Restriction MannOdd.ExtensionFactors
open MannPeriodic.TwoCompatiblePairs MannPeriodic.TwoSingularShears
noncomputable section

private abbrev k := ZMod 2

theorem independent_motion {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup 2 Q)
    (A : Rep k Q) [FiniteDimensional k A]
    (hbound : finrank k (H1 A) ≤ finrank k A.ρ.invariants) (a : Q) (hc : a ∈ center Q)
    (ho : orderOf a = 2) (ha : A.ρ a = 1) (y : Q) (hy : orderOf y = 2) (hout : y ∉ zpowers a) :
    2 * finrank k (LinearMap.range (A.ρ y - 1)) = finrank k A := by
  have hz := LocalCocycles.independent_line_H1_zero hQ A hbound (zpowers a)
    ((Nat.card_zpowers a).trans ho) (zpowers_le.mpr hc) (fun _ hx => (show zpowers a ≤ A.ρ.ker from
      zpowers_le.mpr ha) hx) y hy hout
  let m := A.ρ y - 1
  have hr : LinearMap.range m = LinearMap.ker m := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      apply sub_eq_zero.mpr
      change A.ρ y (A.ρ y v - v) = A.ρ y v - v
      have hyy : y*y=1 := (pow_two y).symm.trans (hy ▸ pow_orderOf_eq_one y)
      rw [map_sub,← mul_apply_eq_comp,← map_mul,hyy,map_one,one_apply_eq_self]
      have ne (u : A) : -u=u := neg_eq_of_add_eq_zero_left (by
        rw [← two_nsmul]; exact ZModModule.char_nsmul_eq_zero 2 _)
      simp only [sub_eq_add_neg,ne,add_comm]
    · intro v hv
      apply LocalCocycles.range_of_norm_zero A y hz v
      rw [LocalCocycles.cyclicNorm_eq_displacement_pow A y hy,show 2-1=1 by decide,pow_one]
      exact hv
  have h := m.finrank_range_add_finrank_ker
  rw [← hr,← two_mul] at h
  exact h

variable {P : Type} [Group P] (W : Subgroup P) [W.Characteristic]

def kernelModel (hW : IsElementaryAt 2 W) :
    Multiplicative (relativeRepresentation W 2) ≃* W where
  toFun v := ⟨v.toAdd.toMul.val,v.toAdd.toMul.property.1⟩
  invFun x := Multiplicative.ofAdd (Additive.ofMul ⟨x.val,x.property,fun t ht =>
    hW.2 x.val x.property t ht,hW.1 _ x.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def coeff (hW : IsElementaryAt 2 W) (z : (pair W).range) (v : relativeRepresentation W 2) :
    relativeRepresentation W 2 :=
  ((kernelModel W hW).symm (z.val.2 (kernelModel W hW (Multiplicative.ofAdd v)))).toAdd

theorem ext_pair (hW : IsElementaryAt 2 W) {z t : (pair W).range} (hq : z.val.1 = t.val.1)
    (hc : ∀ v, coeff W hW z v = coeff W hW t v) : z=t := by
  apply Subtype.ext
  apply Prod.ext hq
  ext w
  obtain ⟨v,rfl⟩ := (kernelModel W hW).surjective w
  exact congrArg (fun u : relativeRepresentation W 2 => u.toMul.val) (hc v.toAdd)

theorem coeff_mul (hW : IsElementaryAt 2 W) (z t : (pair W).range) (v : relativeRepresentation W 2) :
    coeff W hW (z*t) v = coeff W hW z (coeff W hW t v) := rfl

def innerPair (hW : IsElementaryAt 2 W) : (P ⧸ W) →* (pair W).range :=
  QuotientGroup.lift W ((pair W).rangeRestrict.comp MulAut.conj) (by
    intro x hx
    apply Subtype.ext
    rw [show ((pair W).rangeRestrict.comp MulAut.conj x).val = pair W (MulAut.conj x) from rfl,pair_inner]
    apply Prod.ext
    · change MulAut.conj (QuotientGroup.mk' W x) = 1
      rw [show QuotientGroup.mk' W x = 1 from (QuotientGroup.eq_one_iff _).mpr hx,map_one]
    · ext v
      change x*v.val*x⁻¹ = v.val
      rw [hW.2 x hx v.val v.property,mul_inv_cancel_right])

theorem innerPair_quotient (hW : IsElementaryAt 2 W) (q : P ⧸ W) :
    (innerPair W hW q).val.1 = MulAut.conj q := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective W q
  exact congrArg Prod.fst (pair_inner W x)

theorem innerPair_coeff (hW : IsElementaryAt 2 W) (q : P ⧸ W) (v : relativeRepresentation W 2) :
    coeff W hW (innerPair W hW q) v = (relativeRepresentation W 2).ρ q v := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective W q
  rfl

theorem trivial_innerPair (hW : IsElementaryAt 2 W) (a : P ⧸ W) (hc : a ∈ center (P ⧸ W))
    (ha : (relativeRepresentation W 2).ρ a = 1) :
    zpowers a ≤ (innerPair W hW).ker := by
  apply zpowers_le.mpr
  apply ext_pair W hW
  · rw [innerPair_quotient]
    ext q
    change a*q*a⁻¹=q
    rw [(mem_center_iff.mp hc q).symm,mul_inv_cancel_right]
  · intro v
    rw [innerPair_coeff,ha]
    rfl

end
end MannPeriodic.TwoSingularMotion

namespace MannPeriodic.TwoSingularLarge
open CategoryTheory Module groupCohomology Subgroup MannOdd MannOdd.Transport MannOdd.StrictTransport
open MannOdd.RelativeCocycles
open MannPeriodic.TwoCompatiblePairs MannPeriodic.TwoSingularMotion MannPeriodic.TwoSingularShears
noncomputable section

private abbrev k := ZMod 2

private theorem exists_nontrivial_character {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup 2 Q)
    (hn : ¬ IsCyclic Q) (a : Q) (ho : orderOf a=2) [(zpowers a).Normal] :
    ∃ χ : (Q ⧸ zpowers a) →* zpowers a, χ ≠ 1 := by
  let C := zpowers a
  let H := Q ⧸ C
  letI : Nontrivial H := not_subsingleton_iff_nontrivial.mp (fun h => by
    apply hn
    exact ⟨⟨a,fun x => (show x ∈ C from (QuotientGroup.eq_one_iff _).mp (Subsingleton.elim _ _))⟩⟩)
  have out : ¬ (⊤ : Subgroup H) ≤ frattini H :=
    fun h => bot_ne_top (frattini_nongenerating (K := ⊥) (by rw [top_unique h,bot_sup_eq]))
  obtain ⟨χ,hs,_⟩ := MannOdd.LineDetection.detecting_character (hQ.to_quotient C) (⊤ : Subgroup H) out
  let η : Multiplicative k ≃* C := mulEquivOfPrimeCardEq (Nat.card_zmod 2) ((Nat.card_zpowers a).trans ho)
  refine ⟨η.toMonoidHom.comp χ,fun h => ?_⟩
  obtain ⟨x,hx⟩ := hs (Multiplicative.ofAdd (1 : k))
  have hh := DFunLike.congr_fun h x.val
  change η (χ x.val) = 1 at hh
  change χ x.val = Multiplicative.ofAdd (1 : k) at hx
  rw [hx] at hh
  exact one_ne_zero (show (1 : k) = 0 from η.injective (hh.trans η.map_one.symm))

variable {P : Type} [Group P] [Finite P] (W : Subgroup P) [W.Characteristic]

omit [Finite P] in
private theorem coeff_one_coordinate (hW : IsElementaryAt 2 W) (z : (pair W).range)
    (h : z.val.2 = 1) (v : relativeRepresentation W 2) : coeff W hW z v = v := by
  unfold coeff
  rw [h,MulAut.one_apply,MulEquiv.symm_apply_apply]
  rfl

theorem growth_of_rank_one (hP : IsPGroup 2 P) (hW : IsElementaryAt 2 W)
    (hnc : ¬ IsCyclic (P ⧸ W)) (ht : 2 < finrank k (relativeRepresentation W 2))
    (hbound : finrank k (H1 (relativeRepresentation W 2)) ≤ finrank k (relativeRepresentation W 2).ρ.invariants)
    (a : P ⧸ W) (hc : a ∈ center (P ⧸ W)) (ho : orderOf a=2) (ha : (relativeRepresentation W 2).ρ a=1)
    (b : relativeRepresentation W 2 ⟶ relativeRepresentation W 2)
    (hone : finrank k (LinearMap.range b.hom.toLinearMap)=1) (hsq : ∀ v, b.hom (b.hom v)=0)
    (t : (pair W).range) (htq : t.val.1=1) (htc : ∀ v, coeff W hW t v = v + b.hom v)
    (V : Subgroup (MulAut P)) [V.Normal] (hV : V = relativeGroup W 2) :
    maximumOrder 2 (P ⧸ W) < maximumOrder 2 (MulAut P ⧸ V) := by
  classical
  let Q := P ⧸ W
  let A := relativeRepresentation W 2
  let C := zpowers a
  letI : C.Normal := central_cyclic_normal a hc
  let g := innerPair W hW
  obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := Q) 2
  let I := E.map g
  have he : IsElementaryAt 2 I := elementary_map g hE.1
  have big (y : Q) (hy : y ∈ E) (out : y ∉ C) : 1 < finrank k (LinearMap.range (A.ρ y - 1)) := by
    have hy1 : y ≠ 1 := fun eq => out (eq ▸ C.one_mem)
    have hy2 := orderOf_eq_prime (hE.1.1 y hy) hy1
    have h := independent_motion (hP.to_quotient W) A hbound a hc ho ha y hy2 out
    change 2 * finrank k (LinearMap.range (A.ρ y - 1)) = finrank k A at h
    change 2 < finrank k A at ht
    omega
  have detect (y : Q) (hy : y ∈ E) (hact : A.ρ y=1) : y ∈ C := by
    by_cases hn : y ∈ C
    · exact hn
    exfalso
    have h := big y hy hn
    rw [hact,sub_self,LinearMap.range_zero,finrank_bot] at h
    omega
  have ci := trivial_innerPair W hW a hc ha
  have boundI : Nat.card E ≤ 2 * Nat.card I := by
    let f := g.comp E.subtype
    have hk : f.ker.map E.subtype ≤ C := by
      rintro _ ⟨y,hy,rfl⟩
      apply detect y.val y.property
      apply LinearMap.ext
      intro v
      have eq : g y.val = 1 := hy
      exact (innerPair_coeff W hW y.val v).symm.trans (congrArg (fun z => coeff W hW z v) eq)
    have cardK := card_le_of_le hk
    rw [← Nat.card_congr (f.ker.equivMapOfInjective E.subtype Subtype.val_injective).toEquiv,
      show Nat.card C = 2 from (Nat.card_zpowers a).trans ho] at cardK
    have hr : f.range = I := by
      ext u
      exact ⟨fun ⟨v,hv⟩ => ⟨v.val,v.property,hv⟩,fun ⟨y,hy,hy'⟩ => ⟨⟨y,hy⟩,hy'⟩⟩
    have count := f.ker.index_mul_card
    rw [Subgroup.index_ker,hr] at count
    rw [← count,Nat.mul_comm (Nat.card I)]
    exact Nat.mul_le_mul_right _ cardK
  obtain ⟨χ,hχ⟩ := exists_nontrivial_character (hP.to_quotient W) hnc a ho
  let f := characterEmbedding W hP hW hbound a hc ho ha
  let s := f χ
  have hs1 : s ≠ 1 := fun h => hχ (characterEmbedding_injective W hP hW hbound a hc ho ha
    (h.trans f.map_one.symm))
  have hs2 : s^2 = 1 := by
    change f χ ^ 2 = 1
    rw [← map_pow,show χ^2=1 from MonoidHom.ext fun x => by
      change χ x ^ 2 = 1
      rw [← ho,← Nat.card_zpowers a]; exact pow_card_eq_one',map_one]
  have sc : s.val.2 = 1 := rfl
  have sf (v : A) : coeff W hW s v = v := coeff_one_coordinate W hW s sc v
  have hsi : ∀ z ∈ I, Commute s z := by
    rintro _ ⟨y,_,rfl⟩
    apply ext_pair W hW
    · change charactersToAut a hc χ * (innerPair W hW y).val.1 = (innerPair W hW y).val.1 * _
      rw [innerPair_quotient]
      exact (character_commutes_inner a hc χ y).eq
    · intro v
      rw [coeff_mul,coeff_mul,sf,sf]
  have hsout : s ∉ I := by
    rintro ⟨y,hy,hys⟩
    have dy := detect y hy (LinearMap.ext fun v =>
      (innerPair_coeff W hW y v).symm.trans ((congrArg (fun z => coeff W hW z v) hys).trans (sf v)))
    exact hs1 (hys.symm.trans (ci dy))
  have ht2 : t^2 = 1 := by
    apply ext_pair W hW
    · change t.val.1 ^ 2 = 1
      rw [htq,one_pow]
    · intro v
      rw [pow_two,coeff_mul,htc,htc,map_add,hsq,add_zero]
      change v + b.hom v + b.hom v = v
      rw [add_assoc,← two_nsmul,ZModModule.char_nsmul_eq_zero 2,add_zero]
  have hti : ∀ z ∈ I, Commute t z := by
    rintro _ ⟨y,_,rfl⟩
    apply ext_pair W hW
    · change t.val.1 * (g y).val.1 = (g y).val.1 * t.val.1
      rw [htq,one_mul,mul_one]
    · intro v
      rw [coeff_mul,coeff_mul,htc,innerPair_coeff,htc,innerPair_coeff,map_add,Rep.hom_comm_apply]
  have hts : Commute t s := by
    apply ext_pair W hW
    · change t.val.1 * s.val.1 = s.val.1 * t.val.1
      rw [htq,one_mul,mul_one]
    · intro v
      rw [coeff_mul,coeff_mul,sf,sf]
  have htout : t ∉ I ⊔ zpowers s := by
    intro h
    change t ∈ ((I ⊔ zpowers s : Subgroup (pair W).range) : Set (pair W).range) at h
    have com (u) (hu : u ∈ I) (v) (hv : v ∈ zpowers s) : Commute u v := by
      obtain ⟨n,hn⟩ := hv
      rw [← hn]
      exact (hsi u hu).symm.zpow_right n
    rw [coe_sup_of_commuting I (zpowers s) com] at h
    obtain ⟨_,⟨y,hy,rfl⟩,v,hv,heq⟩ := h
    let π := (MonoidHom.snd (MulAut Q) (MulAut W)).comp (pair W).range.subtype
    have vc : v.val.2=1 := (show zpowers s ≤ π.ker from zpowers_le.mpr sc) hv
    have action : A.ρ y - 1 = b.hom.toLinearMap := by
      apply LinearMap.ext
      intro w
      have e := congrArg (fun z => coeff W hW z w) heq
      change coeff W hW (innerPair W hW y * v) w = coeff W hW t w at e
      rw [coeff_mul,coeff_one_coordinate W hW v vc,innerPair_coeff,htc] at e
      change A.ρ y w - w = b.hom w
      rw [e]; abel
    by_cases hC : y ∈ C
    · have d : A.ρ y = 1 := (show C ≤ A.ρ.ker from zpowers_le.mpr ha) hC
      rw [d,sub_self] at action
      rw [← action,LinearMap.range_zero,finrank_bot] at hone
      omega
    · have great := big y hy hC
      rw [action,hone] at great
      omega
  obtain ⟨K,hK,hcard⟩ := DirectFactors.quadruple_by_involutions I he s t hs2 ht2 hsi hti hts hsout htout
  rw [maximumOrder_eq hE,maximumOrder_congr (p := 2) (quotientPairEquiv W hW V hV)]
  have upper := hcard.trans (elementary_card_le hK)
  have pos : 0 < Nat.card I := Nat.card_pos
  omega

end
end MannPeriodic.TwoSingularLarge

noncomputable section
namespace MannPeriodic.TwoSingularTransvection
open Module CategoryTheory groupCohomology Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles
open MannOdd.Restriction MannOdd.ExtensionFactors MannOdd.NonfaithfulConclusion

private abbrev k := ZMod 2

theorem rank_one_killing {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup 2 Q)
    (A : Rep.{0} k Q) [FiniteDimensional k A] (hdim : 1 < finrank k A)
    (w : A) (hw : w ∈ A.ρ.invariants) :
    ∃ b : A ⟶ A, finrank k (LinearMap.range b.hom.toLinearMap) = 1 ∧
      (∀ v, b.hom (b.hom v) = 0) ∧ b.hom w = 0 := by
  obtain ⟨v,hv,hfix,hvw⟩ : ∃ v : A, v ≠ 0 ∧ v ∈ A.ρ.invariants ∧ (w=v ∨ w=0) := by
    by_cases h : w=0
    · obtain ⟨u,hu⟩ := ElementaryQuotients.exists_nonzero_invariant hQ A (lt_trans (by decide : 0 < 1) hdim)
      exact ⟨u,hu,u.property,Or.inr h⟩
    · exact ⟨w,h,hw,Or.inl rfl⟩
  let L : Rep.trivial k Q k ⟶ A := {
    hom'.toLinearMap := (LinearMap.toSpanSingleton k A v)
    hom'.isIntertwining' := fun g => by

      apply LinearMap.ext
      intro t
      change t • v = A.ρ g (t • v)
      rw [map_smul,hfix g] }
  have hinj : Function.Injective L.hom := by
    intro r s h
    have hz : (r-s) • v = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv)
  have hL : finrank k (LinearMap.range L.hom.toLinearMap)=1 :=
    (LinearEquiv.ofInjective L.hom.toLinearMap hinj).finrank_eq.symm.trans (finrank_self k)
  let B := quotientRange L
  let q := quotientRangeMap L
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (A ⧸ LinearMap.range L.hom.toLinearMap))
  have hq := (LinearMap.range L.hom.toLinearMap).finrank_quotient_add_finrank
  change finrank k B + finrank k (LinearMap.range L.hom.toLinearMap) = finrank k A at hq
  letI : Nontrivial B := finrank_pos_iff.mp (show 0 < finrank k B by omega)
  obtain ⟨ℓ,hs,hi,_⟩ := SquareZero.exists_invariant_functional hQ B
  let f := ℓ.comp q.hom.toLinearMap
  have hf : Function.Surjective f := hs.comp (quotientRangeMap_surjective L)
  have hfv : f v = 0 := by
    have hm : v ∈ LinearMap.range L.hom.toLinearMap := ⟨1,one_smul k v⟩
    have hz : q.hom v = 0 := (quotientRangeMap_exact L).le hm
    change ℓ (q.hom v) = 0
    rw [hz,map_zero]
  let b : A ⟶ A := {
    hom'.toLinearMap := (L.hom.toLinearMap.comp f)
    hom'.isIntertwining' := fun g => by
      ext x
      change ℓ (q.hom (A.ρ g x)) • v = A.ρ g (ℓ (q.hom x) • v)
      rw [Rep.hom_comm_apply,hi,map_smul,hfix g] }
  have hr : LinearMap.range b.hom.toLinearMap = LinearMap.range L.hom.toLinearMap := by
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨f s,rfl⟩
    · rintro ⟨c,rfl⟩
      obtain ⟨s,hs'⟩ := hf c
      exact ⟨s,congrArg L.hom hs'⟩
  have hbv : b.hom v=0 := by change f v • v=0; rw [hfv,zero_smul]
  refine ⟨b,hr ▸ hL,fun s => ?_,?_⟩
  · change f (f s • v) • v=0
    rw [map_smul,hfv,smul_zero,zero_smul]
  · rcases hvw with h | h
    · exact h ▸ hbv
    · rw [h]; exact map_zero b.hom.toLinearMap

theorem exists_transvection {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    (hbound : finrank k (H1 (relativeRepresentation W 2)) ≤ finrank k (relativeRepresentation W 2).ρ.invariants)
    (hdim : 1 < finrank k (relativeRepresentation W 2))
    (a : P ⧸ W) (hc : a ∈ center (P ⧸ W)) (ho : orderOf a=2) (ha : (relativeRepresentation W 2).ρ a=1) :
    let A := relativeRepresentation W 2
    let S := elementaryExtension W 2 hW
    ∃ b : A ⟶ A, finrank k (LinearMap.range b.hom.toLinearMap)=1 ∧
      (∀ v, b.hom (b.hom v)=0) ∧ ∃ β : MulAut P, (∀ x, S.rightHom (β x)=S.rightHom x) ∧
        ∀ v : A, β (inlA S v) = inlA S (v+b.hom v) := by
  let A := relativeRepresentation W 2
  let S := elementaryExtension W 2 hW
  let act := elementaryExtension_compatible W 2 hW
  let s := normalizedSection S
  obtain ⟨x,hx⟩ := S.rightHom_surjective a
  obtain ⟨w,hw,hf⟩ := CyclicFactor.lift_power_invariant S act a hc ho ha x hx
  obtain ⟨b,hr,hzero,hkill⟩ := rank_one_killing (hP.to_quotient W) A hdim w hf
  have hclass : H2π A (pushFactor S act s b)=0 := by
    apply DegreeTwoDetection.prime_H2restriction_injective_of_trivial (hP.to_quotient W) A hbound a ho ha
    rw [map_zero]
    exact DegreeTwoDetection.H2restriction_π_eq_zero_of_coboundary A (zpowers a) _
      (CyclicFactor.restricted_coboundary S act s b a ho ha x hx w hw hkill)
  exact ⟨b,hr,hzero,lift_of_zero_factor_class S act s (normalizedSection_one S) b hclass
    (one_add_bijective b.hom.toLinearMap hzero)⟩

end MannPeriodic.TwoSingularTransvection
end

namespace MannPeriodic.TwoSingularGrowth
open Module groupCohomology Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles
open MannPeriodic.TwoCompatiblePairs MannPeriodic.TwoSingularMotion

theorem noncyclic_singular_growth_at_line {P : Type} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (W : Subgroup P) [W.Characteristic]
    (hW : W ∈ MaximumElementaryAt 2 P) (hun : Subsingleton (MaximumElementaryAt 2 P))
    (hnc : ¬ IsCyclic (P ⧸ W))
    (hbound : finrank (ZMod 2) (H1 (relativeRepresentation W 2)) ≤
      finrank (ZMod 2) (relativeRepresentation W 2).ρ.invariants)
    (a : P ⧸ W) (hc : a ∈ center (P ⧸ W)) (ho : orderOf a=2) (ha : (relativeRepresentation W 2).ρ a=1)
    (V : Subgroup (MulAut P)) [V.Normal] (hV : V=relativeGroup W 2) :
    maximumOrder 2 (P ⧸ W) < maximumOrder 2 (MulAut P ⧸ V) := by
  by_cases small : Nat.card W ≤ 4
  · exact TwoSingularSmall.noncyclic_small_growth hP W hW hun small hnc hbound a hc ho ha V hV
  let A := relativeRepresentation W 2
  have dim : 2 < finrank (ZMod 2) A := by
    apply lt_of_not_ge
    intro h
    apply small
    rw [RankDropGeometry.card_coefficient W hW.1]
    exact Nat.pow_le_pow_right (by decide : 0<2) h
  obtain ⟨b,hone,hsq,β,hq,hβ⟩ := TwoSingularTransvection.exists_transvection hP W hW.1 hbound
    ((by decide : 1<2).trans dim) a hc ho ha
  let t := (pair W).rangeRestrict β
  apply TwoSingularLarge.growth_of_rank_one W hP hW.1 hnc dim hbound a hc ho ha b hone hsq t _ _ V hV
  · ext q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective W q
    exact hq x
  · intro v
    exact Additive.toMul.injective (Subtype.ext (hβ v))

end MannPeriodic.TwoSingularGrowth

namespace MannPeriodic.TwoUniqueExclusion
open Subgroup Module groupCohomology MannOdd MannOdd.Transport MannOdd.RelativeCocycles
open MannOdd.Restriction

theorem noncyclic_singular_growth {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (hs : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P)
    (W : Subgroup P) [W.Characteristic] (hw : W ∈ MaximumElementaryAt 2 P)
    (uw : Subsingleton (MaximumElementaryAt 2 P))
    (V : Subgroup (MulAut P)) [V.Normal] (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (unique : Subsingleton (MaximumElementaryAt 2 (MulAut P))) (equal : Nat.card V = Nat.card W)
    (hnc : ¬ IsCyclic (P ⧸ W)) (singular : W < V.comap MulAut.conj) :
    maximumOrder 2 (P ⧸ W) < maximumOrder 2 (MulAut P ⧸ V) := by
  classical
  let A := relativeRepresentation W 2
  letI := Fintype.ofFinite (P ⧸ W)
  have size := (hV.2 _ (RankDropGeometry.elementary_relative W)).trans_eq equal
  rw [RankDropGeometry.card_cocycles_actor,RankDropGeometry.card_coefficient W hw.1] at size
  have hz := cocycleDimension A
  have less : finrank (ZMod 2) (cocycles₁ A) ≤ finrank (ZMod 2) A :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size
  have bound : finrank (ZMod 2) (H1 A) ≤ finrank (ZMod 2) A.ρ.invariants := by omega
  obtain hd | eq := lt_or_eq_of_le bound
  · exact False.elim (singular.ne (TwoPositiveInjection.comap_eq hP hs W hw V hV unique equal hnc hd).symm)
  · have hrel := (TwoUniqueCyclic.relative_eq_unique W hw V hV unique equal eq).1
    obtain ⟨a,hc,ho,ha⟩ := TwoUniqueCircuit.singular_relative_line hP W V singular hrel
    exact TwoSingularGrowth.noncyclic_singular_growth_at_line hP W hw uw hnc bound a hc ho ha V hrel

end MannPeriodic.TwoUniqueExclusion
namespace MannPeriodic.Cycle
open Subgroup Module groupCohomology MannOdd MannOdd.Transport MannOdd.RelativeCocycles
open MannOdd.Restriction

theorem no_unique_two_cycle {ι : Type*} [Finite ι] (C : Cycle.{_,0} ι) {i : ι}
    (hi : IsPGroup 2 (C.Phase i)) (hni : Nontrivial (C.Phase i)) :
    ∃ j, ¬ Subsingleton (MaximumElementaryAt 2 (C.Phase j)) := by
  classical
  by_contra! hu
  let W (j : ι) := (Thompson.maximum_nonempty (G := C.Phase j) 2).choose
  have hw (j : ι) : W j ∈ MaximumElementaryAt 2 (C.Phase j) :=
    (Thompson.maximum_nonempty (G := C.Phase j) 2).choose_spec
  letI (j : ι) : (W j).Characteristic := UniqueMaximum.characteristic_of_unique (W j) (hw j) (hu j)
  obtain ⟨j,hnc,hsing,hnongrow⟩ := C.exists_noncyclic_singular_actor hi hni W hw hu
  let t := C.prev j
  let P := C.Phase t
  let T := W t
  let V := (W j).map (C.mark j).toMonoidHom
  letI : V.Normal := Subgroup.Normal.map inferInstance _ (C.mark j).surjective
  have hG := C.all_nonabelian_two_groups hi hni
  obtain ⟨ord,soc⟩ := C.two_socle_and_ranks hi hni
  have hV : V ∈ MaximumElementaryAt 2 (MulAut P) := maximum_map (C.mark j) (hw j)
  have unique := TwoUniqueCircuit.unique_congr (C.mark j) (hu j)
  have equal : Nat.card V = Nat.card T :=
    (Nat.card_congr ((C.mark j).subgroupMap (W j)).toEquiv).symm.trans
      ((maximumOrder_eq (hw j)).symm.trans ((ord j t).trans (maximumOrder_eq (hw t))))
  exact (not_lt_of_ge hnongrow) (TwoUniqueExclusion.noncyclic_singular_growth
    (hG t).1 (soc t) T (hw t) (hu t) V hV unique equal hnc hsing)

end MannPeriodic.Cycle

namespace MannPeriodic
universe u

theorem Cycle.dihedral_of_nontrivial_two_cycle {ι : Type*} [Finite ι]
    (C : Cycle.{_,0} ι) (i : ι) (hP : IsPGroup 2 (C.Phase i)) (hn : Nontrivial (C.Phase i)) :
    Nonempty (C.Phase i ≃* DihedralGroup 4) := by
  obtain ⟨j,hm⟩ := C.no_unique_two_cycle hP hn
  exact C.dihedral_of_one_multiple i hP hn (k := j) hm

theorem two_group_periodic_iff {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {m : ℕ} (hm : 0 < m) :
    Nonempty (G ≃* AutIter G m) ↔ Subsingleton G ∨ Nonempty (G ≃* DihedralGroup 4) :=
  two_return_iff_of_cycle_classification (fun _ C i => C.dihedral_of_nontrivial_two_cycle i) hG hm

theorem nilpotent_periodic_iff {G : Type u} [Group G] [Finite G] (hG : Group.IsNilpotent G)
    {m : ℕ} (hm : 0 < m) :
    Nonempty (G ≃* AutIter G m) ↔ Subsingleton G ∨ Nonempty (G ≃* DihedralGroup 4) :=
  nilpotent_return_iff_of_two_classification hG hm (fun h => two_group_periodic_iff h hm)

end MannPeriodic

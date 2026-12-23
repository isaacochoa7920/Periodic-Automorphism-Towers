import FiniteAutomorphismCycles.Copresentation

/-! Consequences of a strict drop in the maximum elementary abelian order. -/

open scoped IsMulCommutative

namespace MannPeriodic.RankDropGeometry
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction MannOdd.ElementaryQuotients
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [Finite P]

def StrictDrop (p : ℕ) (W : Subgroup P) : Prop :=
  ∀ D : Subgroup (MulAut P), IsElementaryAt p D → Nat.card D < Nat.card W

omit hp [Finite P] in
private theorem center_eq {W : Subgroup P} (hW : IsElementaryAt p W) : elementaryCenter W p = W :=
  le_antisymm (elementaryCenter_le W p) fun _ hx => ⟨hx, fun _ hy => hW.2 _ hx _ hy, hW.1 _ hx⟩

private theorem card_module (U : Type) [AddCommGroup U] [Module (ZMod p) U]
    [FiniteDimensional (ZMod p) U] : Nat.card U = p ^ finrank (ZMod p) U := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

theorem card_coefficient (W : Subgroup P) [W.Normal] (hW : IsElementaryAt p W) :
    Nat.card W = p ^ finrank (ZMod p) (relativeRepresentation W p) := by
  have h : Nat.card W = Nat.card (relativeRepresentation W p) :=
    congrArg (fun K : Subgroup P => Nat.card K) (center_eq hW).symm
  exact h.trans (card_module _)

private noncomputable def cocycleEquiv (X : Subgroup P) [X.Normal] :
    cocycles (quotientAction X p) ≃ cocycles₁ (relativeRepresentation X p) where
  toFun := nativeCocycle (quotientAction X p) p
  invFun z := by
    let a (g : P ⧸ X) : elementaryCenter X p := Additive.toMul (z.val g)
    refine ⟨a, fun g h => ?_⟩
    have e := (mem_cocycles₁_iff _).mp z.property g h
    change a (g*h) = quotientAction X p g (a h) * a g at e
    rw [e, mul_comm]
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_cocycles_actor (X : Subgroup P) [X.Normal] :
    Nat.card (relativeGroup X p) = p ^ finrank (ZMod p) (cocycles₁ (relativeRepresentation X p)) := by
  letI := Fintype.ofFinite (P ⧸ X)
  exact (Nat.card_congr (Equiv.ofInjective (relativeHom X p) (relativeHom_injective X p))).symm.trans
    ((Nat.card_congr (cocycleEquiv (p := p) X)).trans (card_module _))

omit hp [Finite P] in
theorem elementary_relative (X : Subgroup P) [X.Normal] :
    IsElementaryAt p (relativeGroup X p) :=
  ⟨fun _ h => relativeGroup_pow_eq_one X p h, fun _ hx _ hy => (relativeGroup_commute X p hx hy).eq⟩

theorem positive_defect (W : Subgroup P) [W.Normal] (hW : IsElementaryAt p W)
    (hdrop : StrictDrop p W) :
    finrank (ZMod p) (H1 (relativeRepresentation W p)) <
      finrank (ZMod p) (relativeRepresentation W p).ρ.invariants := by
  letI := Fintype.ofFinite (P ⧸ W)
  have h := hdrop _ (elementary_relative W)
  rw [card_cocycles_actor, card_coefficient W hW] at h
  have lt := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp h
  have he := cocycleDimension (relativeRepresentation W p)
  omega

private theorem coefficient_le_group_order_add_two (hP : IsPGroup p P)
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt p W) (hdrop : StrictDrop p W)
    (h2 : 2 ≤ finrank (ZMod p) (relativeRepresentation W p)) :
    finrank (ZMod p) (relativeRepresentation W p) ≤ Nat.card (P ⧸ W) + 2 := by
  classical
  let A := relativeRepresentation W p
  let C := elementaryCenter W p
  have hCW : C = W := center_eq hW
  obtain ⟨B,f,hf,hfin,hdim⟩ := exists_equivariant_quotient (hP.to_quotient W) A 2 h2
  letI : FiniteDimensional (ZMod p) B := hfin
  let ψ : C →* Multiplicative B := f.hom.toLinearMap.toAddMonoidHom.toMultiplicative
  have surj : Function.Surjective ψ := fun v => hf v.toAdd
  let X := ψ.ker.map C.subtype
  have hXC : X ≤ C := fun _ ⟨a,_,he⟩ => he ▸ a.2
  have hXW : X ≤ W := hXC.trans hCW.le
  letI : X.Normal := ⟨by
    rintro _ ⟨x, hx, rfl⟩ g
    refine ⟨MulAut.conjNormal g x, ?_, rfl⟩
    change f.hom (A.ρ (QuotientGroup.mk' W g) (Additive.ofMul x)) = 0
    erw [Rep.hom_comm_apply, show f.hom (Additive.ofMul x) = 0 from hx, map_zero]⟩
  let D := C.map (QuotientGroup.mk' X)
  let e : D ≃* Multiplicative B := ambientImageEquiv ψ surj
  let R := relativeRepresentation X p
  let T := restrictRep D.subtype R
  letI : FiniteDimensional (ZMod p) T := inferInstanceAs (FiniteDimensional (ZMod p) R)
  letI := Fintype.ofFinite (P ⧸ X)
  have hXE : IsElementaryAt p X :=
    ⟨fun x hx => hW.1 x (hXW hx), fun x hx y hy => hW.2 x (hXW hx) y (hXW hy)⟩
  have hcard : Nat.card D = p^2 := (Nat.card_congr e.toEquiv).trans ((card_module B).trans (by rw [hdim]))
  have hXX := RelativeRestriction.card_quotient_image_mul_inf X C
  rw [show C ⊓ X = X from inf_eq_right.mpr hXC, ← show p ^ 2 = Nat.card D from hcard.symm,
    card_coefficient X hXE, hCW, card_coefficient W hW, ← pow_add] at hXX
  have dims : 2 + finrank (ZMod p) R = finrank (ZMod p) A := (Nat.pow_right_injective hp.out.one_lt) hXX
  have full := hdrop _ (elementary_relative X)
  rw [card_cocycles_actor, card_coefficient W hW] at full
  have hless : finrank (ZMod p) (cocycles₁ R) < finrank (ZMod p) A := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp full
  have hz := cocycleDimension R
  have hH : finrank (ZMod p) (H1 R) ≤ finrank (ZMod p) R.ρ.invariants + 1 := by omega
  have idx : D.index = Nat.card (P ⧸ W) := by
    rw [← Subgroup.index_eq_card]
    change (C.map (QuotientGroup.mk' X)).index = W.index
    rw [← hCW]
    exact Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective X) (by rwa [QuotientGroup.ker_mk'])
  have fixed : T.ρ.invariants = ⊤ := by
    apply top_unique
    intro v _ g
    obtain ⟨x,hx,he⟩ := g.property
    change R.ρ g.val v = v
    rw [← he]
    apply Subtype.ext
    change x * v.toMul.val * x⁻¹ = v.toMul.val
    rw [hW.2 _ (hCW ▸ hx) _ (hXW v.toMul.property.1)]
    simp [mul_assoc]
  have dimfix : finrank (ZMod p) T.ρ.invariants = finrank (ZMod p) R := by rw [fixed, finrank_top]
  have lower := elementaryQuotient_cohomology_lower_bound T e.toMonoidHom e.surjective
  rw [hdim, dimfix] at lower
  have upper := subgroupRestrictionInequality (hP.to_quotient X) D R
  change finrank (ZMod p) (H1 T) + _ ≤ finrank (ZMod p) T.ρ.invariants + _ at upper
  rw [dimfix, idx] at upper
  have hi := Nat.mul_le_mul_left (Nat.card (P ⧸ W)) hH
  rw [Nat.mul_add, Nat.mul_one] at hi
  change finrank (ZMod p) A ≤ Nat.card (P ⧸ W) + 2
  change 2 * finrank (ZMod p) R + finrank (ZMod p) R ≤ finrank (ZMod p) R + finrank (ZMod p) (H1 T) at lower
  omega

theorem coefficient_dimension_le (hP : IsPGroup p P) (W : Subgroup P) [W.Normal]
    (hW : IsElementaryAt p W) (hdrop : StrictDrop p W) :
    finrank (ZMod p) (relativeRepresentation W p) ≤ Nat.card (P ⧸ W) + 2 := by
  by_cases h : 2 ≤ finrank (ZMod p) (relativeRepresentation W p)
  · exact coefficient_le_group_order_add_two hP W hW hdrop h
  · omega

end MannPeriodic.RankDropGeometry

namespace MannPeriodic.SmallDefect
open Module MannOdd.RelativeCocycles MannOdd.StrictTransport MannOdd.Transport
open MannOdd.RelativeRestriction

theorem quotient_dimension {q r b s t : ℕ} (hq : 3 ≤ q) (hr : 2 ≤ r)
    (hb : b ≤ s) (hs : s ≤ min r q) (hproper : min r q = r → s < r)
    (hrel : (min r q - 1) * t ≤ q * b + min r q * (s - b)) :
    t ≤ q + 1 := by
  let m := min r q
  have hmq : m ≤ q := Nat.min_le_right _ _
  have hms : 2 ≤ m := le_min hr (by omega)
  have hprod : (m - 1) * t ≤ q * s := by
    have hscale := Nat.mul_le_mul_right (s - b) hmq
    have hsum := congrArg (fun n : ℕ => q * n) (Nat.add_sub_of_le hb)
    change q * (b + (s - b)) = q * s at hsum
    rw [Nat.mul_add] at hsum
    change (m - 1) * t ≤ q * b + m * (s - b) at hrel
    omega
  by_cases h : r ≤ q
  · have hm : m = r := Nat.min_eq_left h
    have hs' : s ≤ m - 1 := by have := hproper hm; omega
    have hfinal := hprod.trans (Nat.mul_le_mul_left q hs')
    rw [Nat.mul_comm q (m - 1)] at hfinal
    exact (Nat.le_of_mul_le_mul_left hfinal (by omega)).trans (by omega)
  · have hm : m = q := Nat.min_eq_right (by omega)
    have hs' : s ≤ q := hs.trans (Nat.min_le_right _ _)
    have hfinal := hprod.trans (Nat.mul_le_mul_left q hs')
    rw [hm] at hfinal
    by_contra! ht
    have H := (Nat.mul_le_mul_left (q - 1) (show q + 2 ≤ t by omega)).trans hfinal
    have hsplit : q - 1 + 1 = q := by omega
    have hmul := congrArg (fun z : ℕ => z * q) hsplit
    simp only [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.mul_add] at H
    omega

theorem dimension_shift_numbers {q t u h b c h₂ : ℕ} (hq : 2 ≤ q) (hd : h < u)
    (ht : t ≤ q + 1) (hfirst : b + t = q * u) (hsecond : c + b = q * h)
    (hshift : h₂ ≤ c) : u = h + 1 ∧ q ≤ t ∧ h₂ ≤ h := by
  have hx := congrArg (fun z : ℕ => q * z) (Nat.sub_add_cancel hd.le)
  change q * ((u - h) + h) = q * u at hx
  rw [Nat.mul_add] at hx
  have hker : t = q * (u - h) + c := by omega
  have hδ : u - h = 1 := by
    by_contra! hr
    have hh := Nat.mul_le_mul_left q (show 2 ≤ u - h by omega)
    omega
  rw [hδ, Nat.mul_one] at hker
  have hc : c ≤ 1 := by omega
  refine ⟨by omega, by omega, ?_⟩
  by_cases hz : h = 0
  · rw [hz, Nat.mul_zero] at hsecond
    omega
  · omega

section RelativeOrder
variable {P : Type} [Group P] [Finite P]

def ActorCapacity (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ (E : MaximumElementaryAt p P) (D : Subgroup (MulAut P)), IsElementaryAt p D →
    Nat.card D ≤ Nat.card E.val

theorem relative_cohomology_order_bound (p : ℕ) (hcap : ActorCapacity p P)
    (X D : Subgroup P) [X.Normal] (hDX : D ≤ X) (hBD : elementaryCenter X p ≤ D)
    (hD : IsElementaryAt p D) (E : MaximumElementaryAt p P) :
    Nat.card D * Nat.card (groupCohomology.H1 (relativeRepresentation X p)) ≤
      Nat.card E.val * Nat.card (elementaryCenter (⊤ : Subgroup P) p) := by
  let F := relativeGroup X p
  have helem : IsElementaryAt p (F ⊔ D.map MulAut.conj) := by
    apply elementary_actorProduct (X := X) _ hD _ hDX
    · exact ⟨fun _ ha => relativeGroup_pow_eq_one X p ha,
        fun _ ha _ hb => (relativeGroup_commute X p ha hb).eq⟩
    · intro a ha
      exact ((mem_relativeGroup_iff X p a).mp ha).1
  have hmax := hcap E _ helem
  have hc : Nat.card ((Subgroup.center P).subgroupOf D) ≤
      Nat.card (elementaryCenter (⊤ : Subgroup P) p) := by
    let i : (Subgroup.center P).subgroupOf D → elementaryCenter (⊤ : Subgroup P) p :=
      fun z => ⟨z.val.val, Subgroup.mem_top _, fun y _ =>
        (Subgroup.mem_center_iff.mp z.property y).symm, hD.1 _ z.val.property⟩
    exact Nat.card_le_card_of_injective i fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : elementaryCenter (⊤ : Subgroup P) p => z.val) h))
  rw [← card_crossedH1_eq_card_relativeH1 X p, ← card_relative_sup_innerImage X D p hDX hBD hD.1]
  exact Nat.mul_le_mul hmax hc

private theorem card_primeModule (p : ℕ) [Fact p.Prime] (V : Type)
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] :
    Nat.card V = p ^ finrank (ZMod p) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

theorem motion_and_cohomology_order_bound (p : ℕ) [Fact p.Prime] (hcap : ActorCapacity p P)
    (X : Subgroup P) [X.Normal] (E : MaximumElementaryAt p P) (g : P) (hg : g ∈ E.val) :
    let A := relativeRepresentation X p
    let I := E.val.map (QuotientGroup.mk' X)
    let M := LinearMap.range (motion A (QuotientGroup.mk' X g))
    Nat.card M ≤ Nat.card I ∧
      Nat.card M * Nat.card (groupCohomology.H1 A) ≤
        Nat.card I * Nat.card (elementaryCenter (⊤ : Subgroup P) p) := by
  let B := elementaryCenter X p
  let C := E.val ⊓ X
  let D := B ⊔ C
  let K := B ⊓ E.val
  let I := E.val.map (QuotientGroup.mk' X)
  let A := relativeRepresentation X p
  let M := LinearMap.range (motion A (QuotientGroup.mk' X g))
  let U := elementaryCenter (⊤ : Subgroup P) p
  let H := groupCohomology.H1 A
  have hBC : ∀ z ∈ B, ∀ y ∈ C, Commute z y := fun z hz y hy => hz.2.1 y hy.2
  have hBD : B ≤ D := le_sup_left
  have hDX : D ≤ X := sup_le (elementaryCenter_le X p) inf_le_right
  have hD : IsElementaryAt p D :=
    elementary_sup_of_commuting
      ⟨fun _ hz => hz.2.2, fun _ hz y hy => (hz.2.1 y hy.1).eq⟩
      ⟨fun y hy => E.property.1.1 y hy.1, fun y hy z hz => E.property.1.2 y hy.1 z hz.1⟩ hBC
  have hDK : Nat.card D * Nat.card K = Nat.card B * Nat.card C := by
    have he : B ⊓ C = K := by
      exact le_antisymm (fun _ h => ⟨h.1, h.2.1⟩)
        (fun _ h => ⟨h.1, h.2, elementaryCenter_le X p h.1⟩)
    simpa only [he] using! card_sup_mul_card_inf B C (le_normalizer_of_commuting hBC)
  have hEI : Nat.card I * Nat.card C = Nat.card E.val := card_quotient_image_mul_inf X E.val
  have hMK : Nat.card M * Nat.card K ≤ Nat.card B :=
    motion_card_mul_intersection_le p X E.val E.property.1 g hg
  have hMD : Nat.card M * Nat.card C ≤ Nat.card D := by
    apply Nat.le_of_mul_le_mul_right (c := Nat.card K) _ Nat.card_pos
    calc
      Nat.card M * Nat.card C * Nat.card K = Nat.card M * Nat.card K * Nat.card C := by ac_rfl
      _ ≤ Nat.card B * Nat.card C := Nat.mul_le_mul_right _ hMK
      _ = Nat.card D * Nat.card K := hDK.symm
  change Nat.card M ≤ Nat.card I ∧ Nat.card M * Nat.card H ≤ Nat.card I * Nat.card U
  constructor
  · exact Nat.le_of_mul_le_mul_right (hMD.trans ((E.property.2 D hD).trans_eq hEI.symm)) Nat.card_pos
  · have hcohom := SmallDefect.relative_cohomology_order_bound p hcap X D hDX hBD hD E
    apply Nat.le_of_mul_le_mul_right (c := Nat.card C) _ Nat.card_pos
    calc
      Nat.card M * Nat.card H * Nat.card C = Nat.card M * Nat.card C * Nat.card H := by ac_rfl
      _ ≤ Nat.card D * Nat.card H := Nat.mul_le_mul_right _ hMD
      _ ≤ Nat.card E.val * Nat.card U := hcohom
      _ = Nat.card I * Nat.card U * Nat.card C := by rw [← hEI]; ac_rfl

theorem motion_rank_add_excess_le (p : ℕ) [hp : Fact p.Prime] (hcap : ActorCapacity p P)
    (X : Subgroup P) [X.Normal] (hU : elementaryCenter (⊤ : Subgroup P) p ≤ X)
    (E : MaximumElementaryAt p P) (g : P) (hg : g ∈ E.val) (r : ℕ)
    (hI : Nat.card (E.val.map (QuotientGroup.mk' X)) ≤ p ^ r) :
    finrank (ZMod p) (LinearMap.range
      (motion (relativeRepresentation X p) (QuotientGroup.mk' X g))) +
        cohomologicalExcess X p ≤ r := by
  let A := relativeRepresentation X p
  let M := LinearMap.range (motion A (QuotientGroup.mk' X g))
  obtain ⟨h1, h2⟩ := SmallDefect.motion_and_cohomology_order_bound p hcap X E g hg
  have h3 : Nat.card M ≤ p ^ r := h1.trans hI
  have h4 := h2.trans (Nat.mul_le_mul_right (Nat.card (elementaryCenter (⊤ : Subgroup P) p)) hI)
  rw [← card_relative_invariants_eq_card_elementaryCenter X p hU] at h4
  change Nat.card M * Nat.card (groupCohomology.H1 A) ≤ p ^ r * Nat.card A.ρ.invariants at h4
  rw [card_primeModule p M] at h3 h4
  rw [card_primeModule p (groupCohomology.H1 A), card_primeModule p A.ρ.invariants,
    ← pow_add, ← pow_add] at h4
  have h5 := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h3
  have h6 := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h4
  change finrank (ZMod p) M + (finrank (ZMod p) (groupCohomology.H1 A) -
    finrank (ZMod p) A.ρ.invariants) ≤ r
  omega

theorem basis_lifts_generate {V H : Type} [Group H] [AddCommGroup V]
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] {m : ℕ}
    (b : Basis (Fin m) (ZMod p) V) (η : H ≃* Multiplicative V) (g : Fin m → H)
    (hb : ∀ i, (η (g i)).toAdd = b i) : Subgroup.closure (Set.range g) = ⊤ := by
  let K := Subgroup.closure (Set.range g)
  let S := AddSubgroup.toZModSubmodule p ((K.map η.toMonoidHom).toAddSubgroup')
  have hs : ⊤ ≤ S := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← hb i]
    exact ⟨g i, Subgroup.subset_closure (Set.mem_range_self i), rfl⟩
  apply top_unique
  intro x _
  have hmem := hs (Submodule.mem_top (x := (η x).toAdd))
  change η x ∈ K.map η.toMonoidHom at hmem
  obtain ⟨y, hy, he⟩ := hmem
  exact (η.injective he) ▸ hy

theorem thompson_relative_estimate (p : ℕ) [hp : Fact p.Prime] (hP : IsPGroup p P)
    (hcap : ActorCapacity p P) (X : Subgroup P) [X.Normal]
    (hXJ : X ≤ MannOdd.Thompson.thompson p P)
    (hTX : elementaryCenter (MannOdd.Thompson.thompson p P) p ≤ X)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (η : (MannOdd.Thompson.thompson p P).map (QuotientGroup.mk' X) ≃* Multiplicative V)
    (hm : 1 ≤ finrank (ZMod p) V) (s : ℕ)
    (hs : ∀ E : MaximumElementaryAt p P, Nat.card (E.val.map (QuotientGroup.mk' X)) ≤ p ^ s) :
    let J := MannOdd.Thompson.thompson p P
    let b := cohomologicalExcess X p
    let m := finrank (ZMod p) V
    let t := finrank (ZMod p) (Additive (elementaryCenter J p))
    b ≤ s ∧ (m - 1) * t ≤ Nat.card (P ⧸ J) * b + m * (s - b) := by
  classical
  let J := MannOdd.Thompson.thompson p P
  let A := relativeRepresentation X p
  let W := J.map (QuotientGroup.mk' X)
  let R := MannOdd.Restriction.restrictRep W.subtype A
  let m := finrank (ZMod p) V
  let b := cohomologicalExcess X p
  haveI : FiniteDimensional (ZMod p) R := inferInstanceAs (FiniteDimensional (ZMod p) A)
  letI : Fintype W := Fintype.ofFinite W
  have hU : elementaryCenter (⊤ : Subgroup P) p ≤ X := by
    intro x hx
    exact hTX ⟨MannOdd.Thompson.centralRoots_le_thompson hx, fun y _ => hx.2.1 y (Subgroup.mem_top y), hx.2.2⟩
  let π := η.toMonoidHom.comp ((QuotientGroup.mk' X).subgroupMap J)
  obtain ⟨basis, hB⟩ := MannOdd.ElementaryQuotients.exists_basis_from_maxima π
    (η.surjective.comp ((QuotientGroup.mk' X).subgroupMap_surjective J))
  choose j E hE hj hcoords using hB
  let g : Fin m → W := fun i => (QuotientGroup.mk' X).subgroupMap J (j i)
  have hgen := basis_lifts_generate p basis η g hcoords
  have hmove (i : Fin m) :
      finrank (ZMod p) (LinearMap.range (motion R (g i))) + b ≤ s := by
    exact SmallDefect.motion_rank_add_excess_le p hcap X hU ⟨E i, hE i⟩ (j i).val (hj i) s
      (hs ⟨E i, hE i⟩)
  have hupper := dimension_le_fixed_add_generator_motions R g hgen
    (b := s - b) (fun i => Nat.le_sub_of_add_le (hmove i))
  have hlower := elementaryQuotient_cohomology_lower_bound R η.toMonoidHom η.surjective
  have hrestrict := MannOdd.Restriction.subgroupRestrictionInequality (hP.to_quotient X) W A
  have hfull : finrank (ZMod p) (groupCohomology.H1 A) ≤ finrank (ZMod p) A.ρ.invariants + b := by
    dsimp [b, cohomologicalExcess, A]
    omega
  have hpart : finrank (ZMod p) (groupCohomology.H1 R) ≤
      finrank (ZMod p) R.ρ.invariants + W.index * b := by
    have hk := Nat.mul_le_mul_left W.index hfull
    rw [Nat.mul_add] at hk
    change finrank (ZMod p) (groupCohomology.H1 R) + _ ≤ finrank (ZMod p) R.ρ.invariants + _ at hrestrict
    omega
  have hdim : finrank (ZMod p) R.ρ.invariants =
      finrank (ZMod p) (Additive (elementaryCenter J p)) := by
    have hcard : Nat.card R.ρ.invariants = Nat.card (Additive (elementaryCenter J p)) :=
      Nat.card_congr (restrictedRelativeInvariantsEquiv X J p hXJ hTX)
    rw [card_primeModule p R.ρ.invariants, card_primeModule p (Additive (elementaryCenter J p))] at hcard
    exact (Nat.pow_right_injective hp.out.one_lt) hcard
  have hidx : W.index = Nat.card (P ⧸ J) := by
    rw [← Subgroup.index_eq_card]
    apply Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective X)
    simpa only [QuotientGroup.ker_mk'] using! hXJ
  have hmt : m * finrank (ZMod p) R.ρ.invariants ≤
      finrank (ZMod p) R.ρ.invariants + W.index * b + m * (s - b) := by
    change m * finrank (ZMod p) R.ρ.invariants + _ ≤ _ at hlower
    omega
  have hm' : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hmul : (m - 1) * finrank (ZMod p) R.ρ.invariants + finrank (ZMod p) R.ρ.invariants =
      m * finrank (ZMod p) R.ρ.invariants := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, hm']
  have hbm := hmove ⟨0, hm⟩
  refine ⟨(Nat.le_add_left _ _).trans hbm, ?_⟩
  change (m - 1) * finrank (ZMod p) (Additive (elementaryCenter J p)) ≤
    Nat.card (P ⧸ J) * b + m * (s - b)
  rw [← hidx, ← hdim]
  omega

theorem thompson_dimension_le_order_add_one (p : ℕ) [hp : Fact p.Prime]
    (hP : IsPGroup p P) (hcap : ActorCapacity p P)
    (hmany : ¬ Subsingleton (MaximumElementaryAt p P))
    (hq : 3 ≤ Nat.card (P ⧸ MannOdd.Thompson.thompson p P)) :
    finrank (ZMod p) (MannOdd.Thompson.thompsonRep p P) ≤
      Nat.card (P ⧸ MannOdd.Thompson.thompson p P) + 1 := by
  classical
  let J := MannOdd.Thompson.thompson p P
  let T := elementaryCenter J p
  let q := Nat.card (P ⧸ J)
  let r := finrank (ZMod p) (MannOdd.ElementaryQuotients.relativeGenerators p J T)
  let m := min r q
  let s := if m = r then m - 1 else m
  have hr : 2 ≤ r := MannOdd.ElementaryQuotients.two_le_thompson_generator_rank hP hmany
  change 3 ≤ q at hq
  have hm : 2 ≤ m := le_min hr (by omega)
  obtain ⟨V, f, hf, hV, hdim, hψ, hn, hTX, hXJ⟩ :=
    MannOdd.ElementaryQuotients.exists_normal_elementary_quotient hP J T
      (elementaryCenter_le J p) m (Nat.min_le_left _ _)
  letI : FiniteDimensional (ZMod p) V := hV
  let ψ := MannOdd.ElementaryQuotients.projectToQuotient J T f
  let X := ψ.ker.map J.subtype
  letI : X.Normal := hn
  let η := MannOdd.ElementaryQuotients.ambientImageEquiv ψ hψ
  have hsize : Nat.card (J.map (QuotientGroup.mk' X)) = p ^ m := by
    rw [Nat.card_congr η.toEquiv]
    change Nat.card V = p ^ m
    rw [card_primeModule p V, hdim]
  have hbound (E : MaximumElementaryAt p P) :
      Nat.card (E.val.map (QuotientGroup.mk' X)) ≤ p ^ s := by
    by_cases h : m = r
    · have hproper := MannOdd.ElementaryQuotients.projectToQuotient_proper_of_full_rank hP
          J T E.val (elementaryCenter_le_maximum E.property (MannOdd.Thompson.maximum_le E.property))
          (MannOdd.ElementaryQuotients.maximum_lt_thompson hmany E.property) f hf (hdim.trans h)
      have hI := MannOdd.ElementaryQuotients.card_image_lt_of_projection_proper ψ hψ E.val
        (MannOdd.Thompson.maximum_le E.property) hproper
      change Nat.card (E.val.map (QuotientGroup.mk' X)) < Nat.card (J.map (QuotientGroup.mk' X)) at hI
      obtain ⟨l, hl⟩ := ((hP.to_quotient X).to_subgroup (E.val.map (QuotientGroup.mk' X))).exists_card_eq
      rw [hsize, hl] at hI
      have hL := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hI
      rw [hl]
      apply Nat.pow_le_pow_right hp.out.pos
      simp only [s, ite_eq_left h]
      omega
    · simpa only [s, ite_eq_right h, ← hsize] using
        Subgroup.card_le_of_le (Subgroup.map_mono (f := QuotientGroup.mk' X)
          (MannOdd.Thompson.maximum_le E.property))
  have hrel := SmallDefect.thompson_relative_estimate p hP hcap X hXJ hTX η
    ((show 1 ≤ m by omega).trans_eq hdim.symm) s hbound
  change _ ≤ s ∧ (finrank (ZMod p) V - 1) * finrank (ZMod p) (Additive T) ≤
    q * cohomologicalExcess X p + finrank (ZMod p) V * (s - cohomologicalExcess X p) at hrel
  rw [hdim] at hrel
  apply quotient_dimension (r := r) (s := s) (b := cohomologicalExcess X p) hq hr hrel.1 _ _ hrel.2
  · change s ≤ m
    dsimp [s]
    split <;> omega
  · change m = r → s < r
    intro h
    simp only [s, ite_eq_left h]
    omega

end RelativeOrder
section DimensionShifting
open CategoryTheory groupCohomology MannOdd.Restriction
variable {k G : Type} [Field k] [Group G]

theorem second_le_first {A F C : Rep k G} [Finite G] [FiniteDimensional k C]
    (i : A ⟶ F) (q : F ⟶ C) (hi : Function.Injective i.hom)
    (hq : Function.Surjective q.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    (hF : ∀ z : cocycles₂ F, z.val ∈ coboundaries₂ F) :
    finrank k (H2 A) ≤ finrank k (H1 C) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : FiniteDimensional k (H1 C) := Module.Finite.of_surjective (H1π C).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let map2 : cocycles₂ A →ₗ[k] cocycles₂ F := {
    toFun := fun z => ⟨fun x => i.hom (z x), (mem_cocycles₂_iff _).mpr (fun g h t => by
      have he := congrArg i.hom ((mem_cocycles₂_iff _).mp z.property g h t)
      simpa only [map_add, Rep.hom_comm_apply] using! he)⟩
    map_add' := fun x y => Subtype.ext (funext fun v => i.hom.toLinearMap.map_add (x v) (y v))
    map_smul' := fun a x => Subtype.ext (funext fun v => i.hom.toLinearMap.map_smul a (x v)) }
  let dF := (d₁₂ F).hom.codRestrict (cocycles₂ F) d₁₂_apply_mem_cocycles₂
  have hdF : Function.Surjective dF := by
    intro z
    obtain ⟨a, ha⟩ := hF z
    exact ⟨a, Subtype.ext ha⟩
  obtain ⟨s, hs⟩ := dF.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hdF)
  have hπ : Function.Surjective (H2π A).hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨r, hr⟩ := (H2π A).hom.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  let L := s.comp (map2.comp r)
  have hL (x : H2 A) (g h : G) :
      d₁₂ F (L x) (g, h) = i.hom (r x (g, h)) :=
    congrArg (fun v : cocycles₂ F => v (g, h)) (LinearMap.congr_fun hs (map2 (r x)))
  have hiq (a : A) : q.hom (i.hom a) = 0 := by
    change i.hom a ∈ LinearMap.ker q.hom.toLinearMap
    rw [← hex]
    exact ⟨a, rfl⟩
  let qL : H2 A →ₗ[k] (G → C) :=
    LinearMap.pi fun g => q.hom.toLinearMap.comp ((LinearMap.proj g).comp L)
  have hqL (x : H2 A) : qL x ∈ cocycles₁ C := by
    apply (mem_cocycles₁_def _).mpr
    intro g h
    have he := congrArg q.hom (hL x g h)
    rw [hiq] at he
    simpa only [d₁₂_hom_apply, map_add, map_sub, Rep.hom_comm_apply] using! he
  let Y := qL.codRestrict (cocycles₁ C) hqL
  let shift := (H1π C).hom.comp Y
  apply LinearMap.finrank_le_finrank_of_injective (f := shift)
  apply (injective_iff_map_eq_zero shift).mpr
  intro x hx
  obtain ⟨b, hb⟩ := (H1π_eq_zero_iff (Y x)).mp hx
  obtain ⟨w, hw⟩ := hq b
  have hmem (g : G) : L x g - (F.ρ g w - w) ∈ LinearMap.range i.hom.toLinearMap := by
    rw [hex, LinearMap.mem_ker]
    have hg : C.ρ g b - b = q.hom (L x g) := congrFun hb g
    change q.hom (L x g - (F.ρ g w - w)) = 0
    rw [map_sub, map_sub, Rep.hom_comm_apply, hw, hg, sub_self]
  choose a ha using hmem
  change ∀ g, i.hom (a g) = L x g - (F.ρ g w - w) at ha
  have hbound : (r x).val ∈ coboundaries₂ A := by
    refine ⟨a, funext fun ⟨g,h⟩ => hi ?_⟩
    change i.hom (A.ρ g (a h) - a (g * h) + a g) = i.hom (r x (g, h))
    simp only [map_add, map_sub, Rep.hom_comm_apply, ha, map_mul, mul_apply_eq_comp]
    rw [← hL]
    change _ = F.ρ g (L x h) - L x (g*h) + L x g
    abel
  have hzero := (H2π_eq_zero_iff (r x)).mpr hbound
  exact (LinearMap.congr_fun hr x).symm.trans hzero

theorem small_module_second_le_first {p : ℕ} [Fact p.Prime] [Finite G]
    (hG : IsPGroup p G) (A : Rep (ZMod p) G) [FiniteDimensional (ZMod p) A]
    (hq : 2 ≤ Nat.card G)
    (hd : finrank (ZMod p) (H1 A) < finrank (ZMod p) A.ρ.invariants)
    (ht : finrank (ZMod p) A ≤ Nat.card G + 1) :
    finrank (ZMod p) A.ρ.invariants = finrank (ZMod p) (H1 A) + 1 ∧
    Nat.card G ≤ finrank (ZMod p) A ∧
    finrank (ZMod p) (H2 A) ≤ finrank (ZMod p) (H1 A) := by
  classical
  let k := ZMod p
  letI : Fintype G := Fintype.ofFinite G
  let F := cofree k G A.ρ.invariants
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (G → A.ρ.invariants))
  obtain ⟨i, hi⟩ := exists_cofree_embedding hG A
  let C := quotientRange i
  letI : FiniteDimensional k C :=
    inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap))
  let π := quotientRangeMap i
  have hπ : Function.Surjective π.hom := quotientRangeMap_surjective i
  have hC : finrank k C.ρ.invariants = finrank k (H1 A) := by
    have he := fixedEuler i π hi hπ (quotientRangeMap_exact i) cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := G) (X := A.ρ.invariants)).finrank_eq] at he
    exact Nat.add_left_cancel (he.symm.trans (Nat.add_comm _ _))
  let F' := cofree k G C.ρ.invariants
  letI : FiniteDimensional k F' := inferInstanceAs (FiniteDimensional k (G → C.ρ.invariants))
  obtain ⟨j, hj⟩ := exists_cofree_embedding hG C
  let D := quotientRange j
  letI : FiniteDimensional k D :=
    inferInstanceAs (FiniteDimensional k (F' ⧸ LinearMap.range j.hom.toLinearMap))
  let π' := quotientRangeMap j
  have hD : finrank k D.ρ.invariants = finrank k (H1 C) := by
    have he := fixedEuler j π' hj (quotientRangeMap_surjective j) (quotientRangeMap_exact j)
      cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := G) (X := C.ρ.invariants)).finrank_eq] at he
    exact Nat.add_left_cancel (he.symm.trans (Nat.add_comm _ _))
  have hf1 : finrank k C + finrank k A =
      Nat.card G * finrank k A.ρ.invariants := by
    have h := (LinearMap.range i.hom.toLinearMap).finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj hi] at h
    change finrank k C + finrank k A = finrank k (G → A.ρ.invariants) at h
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.card_eq_fintype_card] using! h
  have hf2 : finrank k D + finrank k C = Nat.card G * finrank k (H1 A) := by
    have h := (LinearMap.range j.hom.toLinearMap).finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj hj] at h
    change finrank k D + finrank k C = finrank k (G → C.ρ.invariants) at h
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.card_eq_fintype_card, hC] using! h
  have hh2 := second_le_first i π hi hπ (quotientRangeMap_exact i)
    MannOdd.DegreeTwoDetection.cofree_two_boundaries
  have hle : finrank k (H2 A) ≤ finrank k D :=
    (hh2.trans_eq hD.symm).trans (Submodule.finrank_le _)
  exact dimension_shift_numbers hq hd ht hf1 hf2 hle

theorem thompson_positive_defect {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (hcap : ActorCapacity p P)
    (hmany : ¬ Subsingleton (MaximumElementaryAt p P))
    (hq : 3 ≤ Nat.card (P ⧸ MannOdd.Thompson.thompson p P))
    (hd : finrank (ZMod p) (H1 (MannOdd.Thompson.thompsonRep p P)) <
      finrank (ZMod p) (MannOdd.Thompson.thompsonRep p P).ρ.invariants) :
    let A := MannOdd.Thompson.thompsonRep p P
    let q := Nat.card (P ⧸ MannOdd.Thompson.thompson p P)
    q ≤ finrank (ZMod p) A ∧ finrank (ZMod p) A ≤ q + 1 ∧
      finrank (ZMod p) A.ρ.invariants = finrank (ZMod p) (H1 A) + 1 ∧
      finrank (ZMod p) (H2 A) < finrank (ZMod p) A.ρ.invariants := by
  let U := MannOdd.Thompson.thompsonRep p P
  have ht := thompson_dimension_le_order_add_one p hP hcap hmany hq
  obtain ⟨hdef, hlo, hh⟩ := small_module_second_le_first
    (hP.to_quotient (MannOdd.Thompson.thompson p P)) U (by omega) hd ht
  exact ⟨hlo, ht, hdef, hh.trans_lt hd⟩

end DimensionShifting
end MannPeriodic.SmallDefect

namespace MannPeriodic.LocalPrincipal
open CategoryTheory Module groupCohomology Subgroup MannOdd MannOdd.Restriction
open scoped BigOperators
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Finite G]

omit [Finite G] in

theorem partial_norm_zero (hodd : 2 < p) (hG : IsPGroup p G)
    (D : Rep (ZMod p) G) [FiniteDimensional (ZMod p) D] (hD : finrank (ZMod p) D ≤ 2)
    (x : G) : normSum D x p = 0 := by
  obtain ⟨n, hn⟩ := hG x
  have ht : D.ρ x ^ p ^ n = 1 := by rw [← map_pow, hn, map_one]
  have hnil := CyclicOuterNorm.displacement_nilpotent p (D.ρ x) n ht
  apply normSum_eq_zero_of_quadratic hodd D x
  apply LinearMap.ext
  intro v
  change v ∈ LinearMap.ker ((D.ρ x - 1) ^ 2)
  rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le hD]
  apply Module.End.ker_pow_le_ker_pow_finrank (D.ρ x - 1) (p ^ n)
  change ((D.ρ x - 1) ^ p ^ n) v = 0
  rw [hnil]
  rfl

variable {k : Type} [Field k]

omit hp in
private theorem cyclic_coset_bijective (M : Subgroup G) [M.Normal] (x : G)
    (hcard : Nat.card (G ⧸ M) = p) (hx : orderOf (QuotientGroup.mk' M x) = p) :
    Function.Bijective (fun u : M × Fin p => (u.1 : G) * x ^ (u.2 : ℕ)) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨m,i⟩ ⟨n,j⟩ h
    change (m : G) * x ^ (i : ℕ) = n * x ^ (j : ℕ) at h
    let π := QuotientGroup.mk' M
    have hpow := congrArg π h
    rw [map_mul, map_mul, map_pow, map_pow, show π m = 1 from (QuotientGroup.eq_one_iff _).mpr m.2,
      show π n = 1 from (QuotientGroup.eq_one_iff _).mpr n.2, one_mul, one_mul] at hpow
    have hij : i = j := Fin.ext (pow_injOn_Iio_orderOf (x := π x)
      (by change i.val < orderOf (π x); rw [hx]; exact i.isLt)
      (by change j.val < orderOf (π x); rw [hx]; exact j.isLt) hpow)
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  · rw [Nat.card_prod, show Nat.card (Fin p) = p by simp [Nat.card_eq_fintype_card], ← hcard, Nat.mul_comm]
    exact M.card_eq_card_quotient_mul_card_subgroup.symm

omit [Finite G] in
private theorem cofree_fixed_is_norm [Fintype G] {X : Type} [AddCommGroup X] [Module k X]
    (v : cofree k G X) (hv : v ∈ (cofree k G X).ρ.invariants) :
    ∃ b : cofree k G X, (∑ g : G, (cofree k G X).ρ g b) = v := by
  classical
  let b : cofree k G X := fun t => if t = 1 then v 1 else 0
  refine ⟨b, ?_⟩
  funext t
  change (∑ g : G, fun t : G => b (t*g)) t = v t
  rw [Finset.sum_apply]
  have he (g : G) : t * g = 1 ↔ g = t⁻¹ := mul_eq_one_iff_eq_inv'
  have hfix := congrFun (hv t) 1
  change v (1*t) = v 1 at hfix
  simp only [one_mul] at hfix
  simpa [b, he] using! hfix.symm

omit [Finite G] in
private theorem subgroup_sum_fixed (M : Subgroup G) [Fintype M]
    (A : Rep k G) (a : A) (g : G) (hg : g ∈ M) :
    A.ρ g (∑ m : M, A.ρ m.val a) = ∑ m : M, A.ρ m.val a := by
  rw [map_sum]
  let z : M := ⟨g,hg⟩
  have reindex := Equiv.sum_comp (Equiv.mulLeft z) (fun m : M => A.ρ m.val a)
  simpa only [Equiv.coe_mulLeft, MulAut.mul_apply, Subgroup.coe_mul, map_mul,
    mul_apply_eq_comp] using reindex

omit [Finite G] in
private theorem finite_norm (A : Rep k G) (x : G) (n : ℕ) (b : A) :
    (∑ i : Fin n, A.ρ (x ^ (i : ℕ)) b) = normSum A x n b := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => A.ρ (x^i) b) n]
  simp only [normSum, LinearMap.sum_apply]

private theorem cofree_invariant_subgroup_norm (hodd : 2 < p) (hG : IsPGroup p G)
    {C : Rep (ZMod p) G} {X : Type} [AddCommGroup X] [Module (ZMod p) X]
    (j : C ⟶ cofree (ZMod p) G X) (hj : Function.Injective j.hom)
    [FiniteDimensional (ZMod p) (quotientRange j)] (hdim : finrank (ZMod p) (quotientRange j) ≤ 2)
    (M : Subgroup G) [M.Normal] [Fintype M] (hm : IsCoatom M)
    (v : C) (hv : v ∈ C.ρ.invariants) : ∃ y : C, (∑ m : M, C.ρ m.val y) = v := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let F := cofree (ZMod p) G X
  let D := quotientRange j
  let π := quotientRangeMap j
  have hcard := card_quotient_coatom hG M hm
  obtain ⟨t, ht⟩ : ∃ t : G ⧸ M, orderOf t = p :=
    exists_prime_orderOf_dvd_card' p (by rw [hcard])
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M t
  let e := Equiv.ofBijective (fun u : M × Fin p => (u.1 : G) * x^(u.2 : ℕ))
    (cyclic_coset_bijective M x hcard ht)
  obtain ⟨b,hb⟩ := cofree_fixed_is_norm (j.hom v) (fun g => by rw [← Rep.hom_comm_apply, hv g])
  let w : F := ∑ a : Fin p, F.ρ (x^(a : ℕ)) b
  have hw : w ∈ LinearMap.range j.hom.toLinearMap := by
    rw [quotientRangeMap_exact j]
    change π.hom (∑ a : Fin p, F.ρ (x^(a : ℕ)) b) = 0
    rw [map_sum]
    calc
      ∑ a : Fin p, π.hom (F.ρ (x^(a : ℕ)) b) = ∑ a : Fin p, D.ρ (x^(a : ℕ)) (π.hom b) :=
        Finset.sum_congr rfl fun a _ => Rep.hom_comm_apply π _ b
      _ = normSum D x p (π.hom b) := finite_norm D x p _
      _ = 0 := by rw [partial_norm_zero hodd hG D hdim, LinearMap.zero_apply]
  obtain ⟨y,hy⟩ := hw
  refine ⟨y, hj ?_⟩
  rw [map_sum]
  change j.hom y = w at hy
  simp only [Rep.hom_comm_apply, hy]
  calc
    ∑ m : M, F.ρ m.val w = ∑ u : M × Fin p, F.ρ (e u) b := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro m _
      change F.ρ m.val (∑ a : Fin p, F.ρ (x^(a : ℕ)) b) =
        ∑ a : Fin p, F.ρ (m.val * x^(a : ℕ)) b
      rw [map_sum]
      simp only [map_mul, mul_apply_eq_comp]
    _ = ∑ g : G, F.ρ g b := e.sum_comp (fun g => F.ρ g b)
    _ = j.hom v := hb

private theorem small_remainder {q t u h b c : ℕ} (hd : h < u) (ht : t ≤ q + 2)
    (hfirst : b + t = q*u) (hsecond : c + b = q*h) : c ≤ 2 := by
  have step := Nat.mul_le_mul_left q (show h + 1 ≤ u by omega)
  rw [Nat.mul_add, Nat.mul_one] at step
  omega

theorem second_cokernel_le_two (A : Rep (ZMod p) G) [FiniteDimensional (ZMod p) A]
    (i : A ⟶ cofree (ZMod p) G A.ρ.invariants) (hi : Function.Injective i.hom)
    (j : quotientRange i ⟶ cofree (ZMod p) G (quotientRange i).ρ.invariants)
    (hj : Function.Injective j.hom)
    (hd : finrank (ZMod p) (H1 A) < finrank (ZMod p) A.ρ.invariants)
    (ht : finrank (ZMod p) A ≤ Nat.card G + 2) :
    finrank (ZMod p) (quotientRange j) ≤ 2 := by
  let k := ZMod p
  letI : Fintype G := Fintype.ofFinite G
  let F := cofree k G A.ρ.invariants
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (G → A.ρ.invariants))
  let C := quotientRange i
  letI : FiniteDimensional k C :=
    inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap))
  let hπ := quotientRangeMap_surjective i
  have hC : finrank k C.ρ.invariants = finrank k (H1 A) := by
    have he := fixedEuler i (quotientRangeMap i) hi hπ (quotientRangeMap_exact i) cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := G) (X := A.ρ.invariants)).finrank_eq] at he
    exact Nat.add_left_cancel (he.symm.trans (Nat.add_comm _ _))
  let F' := cofree k G C.ρ.invariants
  letI : FiniteDimensional k F' := inferInstanceAs (FiniteDimensional k (G → C.ρ.invariants))
  let D := quotientRange j
  letI : FiniteDimensional k D :=
    inferInstanceAs (FiniteDimensional k (F' ⧸ LinearMap.range j.hom.toLinearMap))
  have hf1 : finrank k C + finrank k A = Nat.card G * finrank k A.ρ.invariants := by
    have h := (LinearMap.range i.hom.toLinearMap).finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj hi] at h
    change finrank k C + finrank k A = finrank k (G → A.ρ.invariants) at h
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.card_eq_fintype_card] using! h
  have hf2 : finrank k D + finrank k C = Nat.card G * finrank k (H1 A) := by
    have h := (LinearMap.range j.hom.toLinearMap).finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj hj] at h
    change finrank k D + finrank k C = finrank k (G → C.ρ.invariants) at h
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.card_eq_fintype_card, hC] using! h
  exact small_remainder hd ht hf1 hf2

theorem principal_on_maximal (hodd : 2 < p) (hG : IsPGroup p G)
    (A : Rep (ZMod p) G) [FiniteDimensional (ZMod p) A]
    (hd : finrank (ZMod p) (H1 A) < finrank (ZMod p) A.ρ.invariants)
    (ht : finrank (ZMod p) A ≤ Nat.card G + 2) (M : Subgroup G) (hm : IsCoatom M)
    (d : cocycles₁ A) : ∃ a : A, ∀ g ∈ M, A.ρ g a - a = d g := by
  classical
  let k := ZMod p
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype M := Fintype.ofFinite M
  have hnormal : ∀ K : Subgroup G, IsCoatom K → K.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 3).mp hG.isNilpotent
  letI : M.Normal := hnormal M hm
  let F := cofree k G A.ρ.invariants
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (G → A.ρ.invariants))
  obtain ⟨i,hi⟩ := exists_cofree_embedding hG A
  let C := quotientRange i
  letI : FiniteDimensional k C :=
    inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap))
  let π := quotientRangeMap i
  let F' := cofree k G C.ρ.invariants
  letI : FiniteDimensional k F' := inferInstanceAs (FiniteDimensional k (G → C.ρ.invariants))
  obtain ⟨j,hj⟩ := exists_cofree_embedding hG C
  letI : FiniteDimensional k (quotientRange j) :=
    inferInstanceAs (FiniteDimensional k (F' ⧸ LinearMap.range j.hom.toLinearMap))
  obtain ⟨v,hv⟩ := cofree_acyclic (mapCocycles i d)
  have hv' (g : G) : F.ρ g v - v = i.hom (d g) :=
    congrArg (fun z : cocycles₁ F => z g) hv
  have hfix : π.hom v ∈ C.ρ.invariants := by
    intro g
    apply sub_eq_zero.mp
    rw [← Rep.hom_comm_apply, ← map_sub, hv']
    change i.hom (d g) ∈ LinearMap.ker π.hom.toLinearMap
    rw [← quotientRangeMap_exact i]
    exact ⟨d g, rfl⟩
  obtain ⟨y,hy⟩ := cofree_invariant_subgroup_norm hodd hG j hj
    (second_cokernel_le_two A i hi j hj hd ht) M hm (π.hom v) hfix
  obtain ⟨w,hw⟩ := quotientRangeMap_surjective i y
  let wM := ∑ m : M, F.ρ m.val w
  have hmem : v - wM ∈ LinearMap.range i.hom.toLinearMap := by
    rw [quotientRangeMap_exact i, LinearMap.mem_ker]
    change π.hom (v - ∑ m : M, F.ρ m.val w) = 0
    rw [map_sub, map_sum]
    apply sub_eq_zero.mpr
    rw [← hy]
    exact Finset.sum_congr rfl (fun m _ => (congrArg (C.ρ m.val) hw).symm.trans
      (Rep.hom_comm_apply π m.val w).symm)
  obtain ⟨a,ha⟩ := hmem
  refine ⟨a, fun g hg => hi ?_⟩
  erw [map_sub, Rep.hom_comm_apply, ha, map_sub]
  have hwm : F.ρ g wM = wM := subgroup_sum_fixed M F w g hg
  rw [hwm, ← hv']
  abel

theorem cocycle_values_in_augmentation (hodd : 2 < p) (hG : IsPGroup p G)
    (hnc : ¬ IsCyclic G) (A : Rep (ZMod p) G) [FiniteDimensional (ZMod p) A]
    (hd : finrank (ZMod p) (H1 A) < finrank (ZMod p) A.ρ.invariants)
    (ht : finrank (ZMod p) A ≤ Nat.card G + 2) (d : cocycles₁ A) (g : G) :
    d g ∈ LocalCocycles.augmentationSubmodule A := by
  rcases eq_top_or_exists_le_coatom (zpowers g) with heq | ⟨M,hm,hM⟩
  · exact (hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,heq⟩)).elim
  · obtain ⟨a,ha⟩ := principal_on_maximal hodd hG A hd ht M hm d
    rw [← ha g (hM (mem_zpowers g))]
    exact LocalCocycles.displacement_mem A g a

end MannPeriodic.LocalPrincipal

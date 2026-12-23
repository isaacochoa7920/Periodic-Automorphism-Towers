import FiniteAutomorphismCycles.LineComparison

/-! Count cocycles for transvections and transfer the resulting elementary subgroups. -/

open scoped IsMulCommutative

open scoped commutatorElement

namespace MannPeriodic.TwoMovingSplit
open Subgroup MannOdd.Transport MannOdd.RelativeCocycles
open MannPeriodic.TwoInvolutions
variable {P : Type} [Group P] [Finite P]

theorem maximal_of_index_two (H : Subgroup P) (h : H.index = 2) : IsCoatom H := by
  refine ⟨fun ht => by rw [ht,index_top] at h; omega,?_⟩
  intro K hlt
  by_contra hne
  have hk := K.one_lt_index_of_ne_top hne
  have hrpos : 0 < H.relIndex K := Nat.card_pos (α := K ⧸ H.subgroupOf K)
  have hr : 1 < H.relIndex K := by
    have n1 : H.relIndex K ≠ 1 := fun he => (not_le_of_gt hlt) (relIndex_eq_one.mp he)
    omega
  have hm := Nat.mul_le_mul (show 2 ≤ H.relIndex K from hr) (show 2 ≤ K.index from hk)
  rw [Subgroup.relIndex_mul_index hlt.le,h] at hm
  omega

theorem outside_cyclic_quotient (E : Subgroup P) [E.Normal]
    (hcard : Nat.card (P ⧸ frattini P) = 4) (he : KilledBy 2 E) (hout : ¬ E ≤ frattini P) :
    ∃ y : P, zpowers (QuotientGroup.mk' E y) = ⊤ := by
  let q := QuotientGroup.mk' E
  let π := QuotientGroup.mk' (frattini P)
  obtain ⟨x,hx,hxΦ⟩ := not_le_iff_exists_mem_notMem.mp hout
  have hxπ : orderOf (π x) = 2 := orderOf_eq_prime (by rw [← map_pow,he x hx,map_one])
    (fun h => hxΦ ((QuotientGroup.eq_one_iff x).mp h))
  have hne : zpowers (π x) ≠ ⊤ := by
    intro ht
    have hh := Nat.card_zpowers (π x)
    rw [ht,Subgroup.card_top,hcard,hxπ] at hh
    omega
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_lt (show zpowers (π x) < (⊤ : Subgroup (P ⧸ frattini P)) from lt_top_iff_ne_top.mpr hne)
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (frattini P) u
  have hyΦ : y ∉ frattini P := by
    intro hh
    apply hu
    rw [show QuotientGroup.mk' (frattini P) y = 1 from (QuotientGroup.eq_one_iff y).mpr hh]
    exact (zpowers _).one_mem
  have hxy : π x ≠ π y := fun h => hu (h ▸ mem_zpowers (π x))
  have hgen := generate_of_distinct_heads hcard.le hxΦ hyΦ hxy
  refine ⟨y,?_⟩
  apply top_unique
  intro v _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective E v
  have hφ : closure ({x,y}:Set P) ≤ (zpowers (q y)).comap q := by
    rw [Subgroup.closure_le]
    refine Set.insert_subset_iff.mpr ⟨?_,Set.singleton_subset_iff.mpr (mem_zpowers _)⟩
    change q x ∈ zpowers (q y)
    rw [show q x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact (zpowers _).one_mem
  exact hφ (hgen.ge (mem_top g))

private theorem same_involution_in_cyclic (S : Subgroup P) [IsCyclic S] {a b : P}
    (ha : a ∈ S) (hb : b ∈ S) (ha2 : a^2=1) (hb2 : b^2=1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    a = b := by
  let D := elementaryCenter S 2
  let a' : D := ⟨a,ha,fun _ hk => setLike_mul_comm ha hk,ha2⟩
  let b' : D := ⟨b,hb,fun _ hk => setLike_mul_comm hb hk,hb2⟩
  letI : IsCyclic D := Subgroup.isCyclic_of_le (elementaryCenter_le S 2)
  obtain ⟨v,hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := D)).mp inferInstance
  have hdiv : Nat.card D ∣ 2 := hv ▸ orderOf_dvd_of_pow_eq_one
    (show v ^ 2 = 1 from Subtype.ext v.property.2.2)
  have hcard := (Nat.dvd_prime Nat.prime_two).mp hdiv
  have n1 : a' ≠ 1 := fun h => ha1 (congrArg Subtype.val h)
  have n2 : b' ≠ 1 := fun h => hb1 (congrArg Subtype.val h)
  letI : Nontrivial D := ⟨⟨a',1,n1⟩⟩
  have hex := (Nat.card_eq_two_iff' (1:D)).mp (hcard.resolve_left (Finite.one_lt_card (α := D)).ne')
  obtain ⟨v,_,hu⟩ := hex
  exact congrArg Subtype.val ((hu a' n1).trans (hu b' n2).symm)

private theorem generator_power_in_maximum (E W : Subgroup P) [E.Normal]
    (hE : IsElementaryAt 2 E) (hW : W ∈ MaximumElementaryAt 2 P)
    (y : P) (hgen : zpowers (QuotientGroup.mk' E y) = ⊤) {n : ℕ} (hn : y^n ∈ E) :
    y^n ∈ W := by
  let q := QuotientGroup.mk' E
  apply MannOdd.StrictTransport.mem_maximum_of_commuting hW (hE.1 _ hn)
  intro g _
  obtain ⟨i,hi⟩ := show q g ∈ zpowers (q y) from hgen.ge (mem_top _)
  change (q y)^i = q g at hi
  have hs : g * (y^i)⁻¹ ∈ E := (QuotientGroup.eq_one_iff _).mp (by
    change q (g * (y^i)⁻¹) = 1
    rw [map_mul,map_inv,map_zpow,hi,mul_inv_cancel])
  have h1 : Commute (y^n) (g * (y^i)⁻¹) := hE.2 _ hn _ hs
  have h2 : Commute (y^n) (y^i) := ((Commute.refl y).pow_left n).zpow_right i
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using! h1.mul_right h2

theorem cyclic_complement_of_inside_maximum (hP : IsPGroup 2 P)
    (E W : Subgroup P) [E.Normal] [W.Normal]
    (hE : E ∈ MaximumElementaryAt 2 P) (hW : W ∈ MaximumElementaryAt 2 P)
    (hw : W ≤ frattini P) (hout : ¬ E ≤ frattini P)
    (hhead : Nat.card (P ⧸ frattini P) = 4) (htrace : (E ⊓ W).relIndex E = 2) :
    ∃ (n : ℕ) (y : P), 0 < n ∧ zpowers (QuotientGroup.mk' E y) = ⊤ ∧
      Nat.card (P ⧸ E) = 2 * 2^n ∧ orderOf y = 2 * 2^n ∧
      y ^ (2^n) ∈ W ∧ E.IsComplement' (zpowers y) := by
  let q := QuotientGroup.mk' E
  let T := E ⊓ W
  let π := QuotientGroup.mk' T
  let N := Nat.card (P ⧸ E)
  have hWEcard : Nat.card W = Nat.card E := le_antisymm (hE.2 W hW.1) (hW.2 E hE.1)
  have heW : ¬ W ≤ E := fun h => hout ((Subgroup.eq_of_le_of_card_ge h hWEcard.ge).ge.trans hw)
  obtain ⟨v,hv,hvE⟩ := not_le_iff_exists_mem_notMem.mp heW
  obtain ⟨y,hy⟩ := outside_cyclic_quotient E hhead hE.1.1 hout
  have hyq : orderOf (q y) = N := by
    rw [← Nat.card_zpowers,hy,Subgroup.card_top]
  obtain ⟨j,hj⟩ := (hP.to_quotient E).exists_card_eq
  have hn1 : N ≠ 1 := fun he => hvE ((Subgroup.index_eq_one.mp (show E.index = 1 from he)).ge (mem_top v))
  have hn2 : N ≠ 2 := fun he => hvE (frattini_le_coatom (maximal_of_index_two E he) (hw hv))
  have hj2 : 2 ≤ j := by
    by_contra hh
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with hh | hh
    · exact hn1 (by simpa only [hh,pow_zero] using! hj)
    · exact hn2 (by simpa only [hh,pow_one] using! hj)
  let n := j-1
  let m := 2^n
  have hn : 0 < n := by dsimp [n]; omega
  have hN : N = 2*m := by
    change N = 2 * 2^n
    rw [show N=2^j from hj,show j=n+1 from by dsimp [n]; omega,pow_succ, Nat.mul_comm]
  have hNE : y^N ∈ E := (QuotientGroup.eq_one_iff _).mp (by
    change q (y^N) = 1
    rw [map_pow,← hyq,pow_orderOf_eq_one])
  have hNT : y^N ∈ T := ⟨hNE,generator_power_in_maximum E W hE.1 hW y hy hNE⟩
  have hπorder : orderOf (π y) = N := by
    apply Nat.dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hNT
    · rw [← hyq]; apply orderOf_dvd_of_pow_eq_one
      rw [← map_pow]
      apply (QuotientGroup.eq_one_iff _).mpr
      apply (show T ≤ E from inf_le_left)
      apply (QuotientGroup.eq_one_iff _).mp
      change π (y ^ orderOf (π y)) = 1
      rw [map_pow,pow_orderOf_eq_one]
  let Y := zpowers (π y)
  have hcardY : Nat.card Y = N := (Nat.card_zpowers _).trans hπorder
  have hcardPT : 2*N = Nat.card (P ⧸ T) := by
    have h := Subgroup.relIndex_mul_index (show T ≤ E from inf_le_left)
    rw [show T.relIndex E = 2 from htrace] at h
    exact h
  have hidxY : Y.index = 2 := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P ⧸ E))
    ((congrArg (Y.index * ·) hcardY.symm).trans (Y.index_mul_card.trans hcardPT.symm))
  have hvY : π v ∈ Y :=
    frattini_le_coatom (maximal_of_index_two Y hidxY)
      (frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective T) (hw hv))
  have hv1 : π v ≠ 1 := fun he => hvE ((QuotientGroup.eq_one_iff _).mp he).1
  have hvm : (π y)^m ≠ 1 := by
    intro he
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [hπorder,hN] at hd
    have hpos : 0 < m := Nat.two_pow_pos n
    have := Nat.le_of_dvd hpos hd
    omega
  have hm2 : ((π y)^m)^2 = 1 := by
    rw [← pow_mul,Nat.mul_comm m 2,← hN,← hπorder,pow_orderOf_eq_one]
  letI : IsCyclic Y := Y.isCyclic_iff_exists_zpowers_eq.mpr ⟨_,rfl⟩
  have hm_eq := same_involution_in_cyclic Y hvY (Y.pow_mem (mem_zpowers (π y)) m)
    (by rw [← map_pow,hW.1.1 _ hv,map_one]) hm2 hv1 hvm
  have hdiff : v⁻¹*y^m ∈ T := (QuotientGroup.eq_one_iff _).mp (by
    change π (v⁻¹*y^m)=1; rw [map_mul,map_inv,map_pow,← hm_eq,inv_mul_cancel])
  have hym : y^m ∈ W := by simpa using! W.mul_mem hv hdiff.2
  have hyN : y^N = 1 := by rw [hN,Nat.mul_comm, pow_mul,hW.1.1 _ hym]
  have hyord : orderOf y = N := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hyN)
    (hyq ▸ orderOf_map_dvd q y)
  have hcompl : E.IsComplement' (zpowers y) := by
    apply isComplement'_of_card_mul_and_disjoint
    · rw [Nat.card_zpowers,hyord]; exact E.card_mul_index
    · apply disjoint_iff_inf_le.mpr
      rintro _ ⟨he,⟨i,rfl⟩⟩
      change y^i=1
      have hqi : (q y)^i=1 := by rw [← map_zpow]; exact (QuotientGroup.eq_one_iff _).mpr he
      rwa [zpow_eq_one_iff_modEq,hyord,← hyq,← zpow_eq_one_iff_modEq]
  exact ⟨n,y,hn,hy,hN,hyord.trans hN,hym,hcompl⟩

end MannPeriodic.TwoMovingSplit

namespace MannPeriodic.AbsorbingLocal
open Module groupCohomology Subgroup MannOdd RelativeCocycles Restriction PeriodicAutomorphismSequences.Elementary
open MannOdd.Transport MannOdd.StrictTransport
local notation "k" => ZMod 2

theorem trivial_subgroup_excess {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup 2 Q)
    (A : Rep k Q) [FiniteDimensional k A] (D : Subgroup Q) (hn : ¬ IsCyclic D)
    (hnz : 0 < finrank k A) (hfix : ∀ d : D, ∀ a : A, A.ρ d.val a = a) :
    finrank k A.ρ.invariants < finrank k (H1 A) := by
  classical
  let R := restrictRep D.subtype A
  let V := Additive (modPAbelianization 2 D)
  let χ : D →* Multiplicative V := modPProjection 2 D
  haveI : FiniteDimensional k R := inferInstanceAs (FiniteDimensional k A)
  have hi : R.ρ.invariants = ⊤ := top_unique fun a _ d => hfix d a
  have hm : 2 ≤ finrank k V := by
    by_contra! h
    exact hn (isCyclic_of_modP_finrank_le_one 2 (hQ.to_subgroup D) (show finrank k V ≤ 1 from by omega))
  have hR := elementaryQuotient_cohomology_lower_bound R χ (modPProjection_surjective 2 D)
  rw [hi,finrank_top] at hR
  change finrank k V * finrank k A + finrank k A ≤ finrank k A + finrank k (H1 R) at hR
  have h := subgroupRestrictionInequality hQ D A
  change finrank k (H1 R) + D.index * finrank k A.ρ.invariants ≤
    finrank k R.ρ.invariants + D.index * finrank k (H1 A) at h
  rw [hi,finrank_top] at h
  change finrank k (H1 R) + _ ≤ finrank k A + _ at h
  by_contra! contra
  have hbound := Nat.mul_le_mul_left D.index contra
  have hh := Nat.mul_le_mul_right (finrank k A) hm
  omega

theorem relative_maximum_of_trivial_subgroup {P : Type} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (cap : RankCap 2 P) (T : Subgroup P) [T.Normal]
    (he : IsElementaryAt 2 T) (E : Subgroup P) (hE : E ∈ MaximumElementaryAt 2 P)
    (hct : Nat.card E = 2 * Nat.card T) (hne : T ≠ ⊥)
    (D : Subgroup (P ⧸ T)) (hn : ¬IsCyclic D)
    (hfix : ∀ d : D, ∀ a : relativeRepresentation T 2, (relativeRepresentation T 2).ρ d.val a = a) :
    relativeGroup T 2 ∈ MaximumElementaryAt 2 (MulAut P) := by
  classical
  let A := relativeRepresentation T 2
  letI := Fintype.ofFinite (P ⧸ T)
  have htpos : 0 < finrank k A := by
    have hc := RankDropGeometry.card_coefficient T he
    have h := T.one_lt_card_iff_ne_bot.mpr hne
    by_contra! hz
    have h0 : finrank k A = 0 := by omega
    change Nat.card T = 2 ^ finrank k A at hc
    rw [h0,pow_zero] at hc
    omega
  have h := trivial_subgroup_excess (hP.to_quotient T) A D hn htpos hfix
  have hc := cocycleDimension A
  have hd : finrank k A + 1 ≤ finrank k (cocycles₁ A) := by omega
  have hcard : Nat.card E ≤ Nat.card (relativeGroup T 2) := by
    rw [hct,RankDropGeometry.card_coefficient T he,RankDropGeometry.card_cocycles_actor (p:=2),
      Nat.mul_comm,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) hd
  exact ⟨RankDropGeometry.elementary_relative T,fun F hF => (cap E hE F hF).trans hcard⟩

end MannPeriodic.AbsorbingLocal

namespace MannPeriodic.EqualCohomology
open MannOdd MannOdd.Transport MannOdd.StrictTransport MannOdd.RelativeCocycles
open groupCohomology Module
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [Finite P]

private theorem card_vector (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] : Nat.card V = p ^ finrank (ZMod p) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

omit hp [Finite P] in
private theorem product_elementary (X : Subgroup P) [X.Normal] (E : MaximumElementaryAt p P)
    (hEX : E.val ≤ X) : IsElementaryAt p (relativeGroup X p ⊔ E.val.map MulAut.conj) := by
  apply elementary_actorProduct (X := X) _ E.property.1 _ hEX
  · exact ⟨fun _ ha => relativeGroup_pow_eq_one X p ha,
      fun _ ha _ hb => (relativeGroup_commute X p ha hb).eq⟩
  · exact fun a ha => ((mem_relativeGroup_iff X p a).mp ha).1

omit hp in
private theorem product_order (X : Subgroup P) [X.Normal] (E : MaximumElementaryAt p P)
    (hEX : E.val ≤ X) :
    Nat.card (relativeGroup X p ⊔ E.val.map MulAut.conj : Subgroup (MulAut P)) *
      Nat.card (relativeRepresentation X p).ρ.invariants =
      Nat.card E.val * Nat.card (H1 (relativeRepresentation X p)) := by
  have hu := (elementaryCenter_le_maximum E.property le_top).trans hEX
  have he := card_relative_sup_innerImage X E.val p hEX
    (elementaryCenter_le_maximum E.property hEX) E.property.1.1
  rwa [Nat.card_congr (centerPartEquiv E.val E.property), card_crossedH1_eq_card_relativeH1,
    ← card_relative_invariants_eq_card_elementaryCenter X p hu] at he

theorem relative_h1_le (cap : RankCap p P) (X : Subgroup P) [X.Normal]
    (E : MaximumElementaryAt p P) (hEX : E.val ≤ X) :
    finrank (ZMod p) (H1 (relativeRepresentation X p)) ≤
      finrank (ZMod p) (relativeRepresentation X p).ρ.invariants := by
  let A := relativeRepresentation X p
  have h := cap E.val E.property _ (product_elementary X E hEX)
  have hm := Nat.mul_le_mul_right (Nat.card A.ρ.invariants) h
  rw [product_order X E hEX] at hm
  have hc := Nat.le_of_mul_le_mul_left hm Nat.card_pos
  rw [card_vector (p := p) (H1 A), card_vector (p := p) A.ρ.invariants] at hc
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hc

theorem relative_transfer_of_eq (cap : RankCap p P) (X : Subgroup P) [X.Normal]
    (hX : ∀ E : MaximumElementaryAt p P, E.val ≤ X)
    (heq : finrank (ZMod p) (H1 (relativeRepresentation X p)) =
      finrank (ZMod p) (relativeRepresentation X p).ρ.invariants) : FrattiniTransfer p P := by
  let F := relativeGroup X p
  let A := relativeRepresentation X p
  have hc : Nat.card (H1 A) = Nat.card A.ρ.invariants := by rw [card_vector (p := p) (H1 A),
    card_vector (p := p) A.ρ.invariants, heq]
  have hfix : fixesPointwise F X := fun a ha => ((mem_relativeGroup_iff X p a).mp ha).1
  let obj (E : MaximumElementaryAt p P) := F ⊔ E.val.map MulAut.conj
  have hmax (E : MaximumElementaryAt p P) : obj E ∈ MaximumElementaryAt p (MulAut P) := by
    have h := product_order X E (hX E)
    change Nat.card (obj E) * Nat.card A.ρ.invariants = Nat.card E.val * Nat.card (H1 A) at h
    rw [hc] at h
    have hsize := Nat.eq_of_mul_eq_mul_right Nat.card_pos h
    exact ⟨product_elementary X E (hX E), fun D hD => (cap E.val E.property D hD).trans_eq hsize.symm⟩
  let σ (E : MaximumElementaryAt p P) : MaximumElementaryAt p (MulAut P) := ⟨obj E,hmax E⟩
  refine ⟨F,σ,?_,fun _ => rfl⟩
  intro E K he
  have he' : obj E = obj K := congrArg Subtype.val he
  exact Subtype.ext (le_antisymm
    (actorProduct_reflects_le E.property.1 K.property (hX K) hfix he'.le)
    (actorProduct_reflects_le K.property.1 E.property (hX E) hfix he'.ge))

theorem thompson_h1_le (cap : RankCap p P) :
    finrank (ZMod p) (H1 (Thompson.thompsonRep p P)) ≤
      finrank (ZMod p) (Thompson.thompsonRep p P).ρ.invariants := by
  obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := P) p
  exact relative_h1_le cap _ ⟨E,hE⟩ (Thompson.maximum_le hE)

theorem relative_product_witness (X : Subgroup P) [X.Normal]
    (E : MaximumElementaryAt p P) (hEX : E.val ≤ X)
    (hle : finrank (ZMod p) (relativeRepresentation X p).ρ.invariants ≤
      finrank (ZMod p) (H1 (relativeRepresentation X p))) :
    IsElementaryAt p (relativeGroup X p ⊔ E.val.map MulAut.conj) ∧
      Nat.card E.val ≤ Nat.card (relativeGroup X p ⊔ E.val.map MulAut.conj : Subgroup (MulAut P)) := by
  let A := relativeRepresentation X p
  have hc : Nat.card A.ρ.invariants ≤ Nat.card (H1 A) := by
    rw [card_vector (p := p) A.ρ.invariants, card_vector (p := p) (H1 A)]
    exact Nat.pow_le_pow_right hp.out.pos hle
  have ho := product_order X E hEX
  refine ⟨product_elementary X E hEX, Nat.le_of_mul_le_mul_right (c := Nat.card A.ρ.invariants) ?_ Nat.card_pos⟩
  exact (Nat.mul_le_mul_left _ hc).trans_eq ho.symm

theorem thompson_rank_witness (hle : finrank (ZMod p) (Thompson.thompsonRep p P).ρ.invariants ≤
    finrank (ZMod p) (H1 (Thompson.thompsonRep p P))) :
    ∃ E ∈ MaximumElementaryAt p P, ∃ K : Subgroup (MulAut P),
      IsElementaryAt p K ∧ Nat.card E ≤ Nat.card K := by
  obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := P) p
  exact ⟨E,hE,_,relative_product_witness _ ⟨E,hE⟩ (Thompson.maximum_le hE) hle⟩

theorem thompson_transfer_of_eq (cap : RankCap p P)
    (heq : finrank (ZMod p) (H1 (Thompson.thompsonRep p P)) =
      finrank (ZMod p) (Thompson.thompsonRep p P).ρ.invariants) : FrattiniTransfer p P :=
  relative_transfer_of_eq cap _ (fun E => Thompson.maximum_le E.property) heq

end MannPeriodic.EqualCohomology

namespace MannTwo.TransvectionCount
open Module
open scoped BigOperators
variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
variable {s : ℕ}

theorem evaluation_surjective (φ : Fin s → Module.Dual k W) (ind : LinearIndependent k φ) :
    Function.Surjective (LinearMap.pi φ) := by
  classical
  let A := Fintype.linearCombination k φ
  obtain ⟨L,hL⟩ := A.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ind.fintypeLinearCombination_injective)
  have left (v : Fin s → k) : L (A v) = v := DFunLike.congr_fun hL v
  intro b
  let weighted : Module.Dual k (Fin s → k) := ∑ i, b i • LinearMap.proj i
  let ψ : Module.Dual k (Module.Dual k W) := weighted.comp L
  refine ⟨(Module.evalEquiv k W).symm ψ, ?_⟩
  funext i
  change φ i ((Module.evalEquiv k W).symm ψ) = b i
  rw [Module.apply_evalEquiv_symm_apply]
  have basis_i : A (Pi.single i 1) = φ i := by
    simp [A,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  change weighted (L (φ i)) = b i
  rw [← basis_i,left]
  simp [weighted,Pi.single_apply]

abbrev Triangle (s : ℕ) := (j : Fin s) × Fin (j.val+1)

def row (u : Triangle s) : Fin s := ⟨u.2.val,Nat.lt_of_le_of_lt (Nat.le_of_lt_succ u.2.isLt) u.1.isLt⟩

def atPair (i j : Fin s) (h : i ≤ j) : Triangle s := ⟨j, ⟨i.val,Nat.lt_succ_of_le h⟩⟩

@[simp] theorem row_pair (i j : Fin s) (h : i ≤ j) : row (atPair i j h) = i := rfl

@[simp] theorem column_pair (i j : Fin s) (h : i ≤ j) : (atPair i j h).1 = j := rfl

theorem row_le (u : Triangle s) : row u ≤ u.1 := Nat.le_of_lt_succ u.2.isLt

@[simp] theorem pair_row (u : Triangle s) (h : row u ≤ u.1) : atPair (row u) u.1 h = u := by
  cases u; rfl

theorem two_card_triangle (s : ℕ) : 2 * Fintype.card (Triangle s) = s*(s+1) := by
  simp only [Triangle,Fintype.card_sigma,Fintype.card_fin]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    nlinarith

def constraint (φ : Fin s → Module.Dual k W) : (Fin s → W) →ₗ[k] (Triangle s → k) :=
  LinearMap.pi fun u => if row u = u.1 then (φ (row u)).comp (LinearMap.proj u.1)
    else (φ (row u)).comp (LinearMap.proj u.1) - (φ u.1).comp (LinearMap.proj (row u))

omit [FiniteDimensional k W] in
theorem constraint_apply (φ : Fin s → Module.Dual k W) (v : Fin s → W) (u : Triangle s) :
    constraint φ v u = if row u = u.1 then φ (row u) (v u.1)
      else φ (row u) (v u.1) - φ u.1 (v (row u)) := by
  by_cases h : row u = u.1 <;> simp [constraint,h]

omit [FiniteDimensional k W] in

theorem admissible_iff (φ : Fin s → Module.Dual k W) (v : Fin s → W) :
    v ∈ (LinearMap.ker (constraint φ)) ↔ (∀ i, φ i (v i) = 0) ∧ ∀ i j, φ i (v j) = φ j (v i) := by
  constructor
  · intro hv
    have zero (u : Triangle s) : constraint φ v u = 0 := congrFun hv u
    have symm_le (i j : Fin s) (h : i ≤ j) : φ i (v j) = φ j (v i) := by
      by_cases he : i = j
      · rw [he]
      · simpa [constraint_apply,he,sub_eq_zero] using! zero (atPair i j h)
    refine ⟨fun i => ?_,fun i j => ?_⟩
    · simpa [constraint_apply] using! zero (atPair i i le_rfl)
    · rcases le_total i j with h | h
      · exact symm_le i j h
      · exact (symm_le j i h).symm
  · rintro ⟨diag,sym⟩
    apply LinearMap.mem_ker.mpr
    funext u
    by_cases h : row u = u.1 <;> simp [constraint_apply,h,diag,sym (row u) u.1]

theorem constraint_surjective (φ : Fin s → Module.Dual k W) (ind : LinearIndependent k φ) :
    Function.Surjective (constraint φ) := by
  classical
  intro b
  let values (i j : Fin s) : k := if h : i ≤ j then b (atPair i j h) else 0
  choose v hv using fun j : Fin s => evaluation_surjective φ ind (fun i => values i j)
  have valij (i j : Fin s) : φ i (v j) = values i j := congrFun (hv j) i
  refine ⟨v, ?_⟩
  funext u
  rw [constraint_apply,valij,valij]
  have hl := row_le u
  by_cases h : row u = u.1
  · rw [ite_eq_left h]
    simp [values,hl]
  · have hn : ¬u.1 ≤ row u := fun hh => h (le_antisymm hl hh)
    simp [h,values,hl,hn]

theorem double_count (φ : Fin s → Module.Dual k W) (ind : LinearIndependent k φ) :
    2 * finrank k (LinearMap.ker (constraint φ)) + s*(s+1) = 2*s*finrank k W := by
  have h := (constraint φ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (constraint_surjective φ ind),finrank_top,
    Module.finrank_pi,Module.finrank_pi_fintype] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  have htri := two_card_triangle s
  rw [mul_assoc]
  omega

theorem dimension_ge_succ (φ : Fin s → Module.Dual k W) (ind : LinearIndependent k φ)
    {w : W} (hw : w ≠ 0) (ann : ∀ i, φ i w = 0) : s+1 ≤ finrank k W := by
  let A := LinearMap.pi φ
  have h := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (evaluation_surjective φ ind),finrank_top,Module.finrank_pi,Fintype.card_fin] at h
  have hmem : w ∈ (LinearMap.ker A) := funext ann
  letI : Nontrivial (LinearMap.ker A) := ⟨⟨⟨w,hmem⟩,0,fun he => hw (congrArg Subtype.val he)⟩⟩
  have hpos := Module.finrank_pos (R := k) (M := (LinearMap.ker A))
  omega

theorem numerical_dichotomy {s t z : ℕ} (hs : 0 < s) (hsize : s+1 ≤ t) (bound : z ≤ t)
    (count : 2*z + s*(s+1) = 2*s*t) : s = 1 ∨ s = 2 ∧ t = 3 := by
  have small : s ≤ 2 := by
    by_contra h
    obtain ⟨n,rfl⟩ : ∃ n, s = 3+n := ⟨s-3,by omega⟩
    obtain ⟨d,rfl⟩ : ∃ d, t = 3+n+1+d := ⟨t-(3+n+1),by omega⟩
    nlinarith
  rcases (by omega : s = 1 ∨ s = 2) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h,by subst s; omega⟩

theorem transvection_dichotomy (φ : Fin s → Module.Dual k W) (ind : LinearIndependent k φ)
    (hs : 0 < s) {w : W} (hw : w ≠ 0) (ann : ∀ i, φ i w = 0)
    (bound : finrank k (LinearMap.ker (constraint φ)) ≤ finrank k W) :
    s = 1 ∨ s = 2 ∧ finrank k W = 3 :=
  numerical_dichotomy hs (dimension_ge_succ φ ind hw ann) bound (double_count φ ind)

end MannTwo.TransvectionCount

namespace MannTwo.TransvectionCocycles
open Module groupCohomology MannTwo.TransvectionCount

abbrev B := Multiplicative (ZMod 2)

abbrev Cube (s : ℕ) := Fin s → B

def bit : B := Multiplicative.ofAdd 1

@[simp] theorem bit_ne_one : bit ≠ 1 := by decide

@[simp] theorem bit_bit : bit*bit = 1 := by decide

theorem bit_cases : ∀ x : B, x = 1 ∨ x = bit := by decide

variable {s : ℕ}

def gen (i : Fin s) : Cube s := Pi.mulSingle i bit

@[simp] theorem gen_gen (i : Fin s) : gen i * gen i = 1 := by
  funext j
  by_cases h : j=i
  · subst j; simp [gen]
  · simp [gen,h]

def bitHom {M : Type*} [Monoid M] (u : M) (square : u*u=1) : B →* M where
  toFun x := if x = 1 then 1 else u
  map_one' := ite_eq_left rfl
  map_mul' x y := by
    rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;> simp [square]

@[simp] theorem bitHom_bit {M : Type*} [Monoid M] (u : M) (square : u*u=1) :
    bitHom u square bit = u := by simp [bitHom]

variable (A : Rep (ZMod 2) (Cube s))

private theorem twice_zero (x : A) : x+x=0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

private theorem cocycle_mul (d : cocycles₁ A) (g h : Cube s) :
    d (g*h) = A.ρ g (d h) + d g := (mem_cocycles₁_iff _).mp d.2 g h

def evaluate : cocycles₁ A →ₗ[ZMod 2] (Fin s → A) where
  toFun d i := d (gen i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_injective : Function.Injective (evaluate A) := by
  intro d e he
  apply cocycles₁_ext
  intro g
  apply Pi.mulSingle_induction (fun x : Cube s => d x = e x) g
  · simp
  · intro a b ha hb
    rw [cocycle_mul A d,cocycle_mul A e,ha,hb]
  · intro i x
    rcases bit_cases x with rfl | rfl
    · simp
    · exact congrFun he i

variable (φ : Fin s → Module.Dual (ZMod 2) A) (w : A)

theorem evaluate_mem (act : ∀ i x, A.ρ (gen i) x = x + φ i x • w) (hw : w ≠ 0)
    (d : cocycles₁ A) : evaluate A d ∈ LinearMap.ker (constraint φ) := by
  rw [admissible_iff]
  have eqv (i j : Fin s) : d (gen i * gen j) =
      (d (gen i) + d (gen j)) + φ i (d (gen j)) • w := by
    rw [cocycle_mul A d, act]
    abel
  constructor
  · intro i
    have h := eqv i i
    rw [gen_gen,cocycles₁_map_one,twice_zero,zero_add] at h
    exact (smul_eq_zero.mp h.symm).resolve_right hw
  · intro i j
    have x := eqv i j
    have y := eqv j i
    rw [mul_comm,add_comm (d (gen j)) (d (gen i))] at y
    have hs := add_left_cancel (x.symm.trans y)
    change φ i (d (gen j)) = φ j (d (gen i))
    apply sub_eq_zero.mp
    have hz : (φ i (d (gen j))-φ j (d (gen i))) • w = 0 := by rw [sub_smul,hs,sub_self]
    exact (smul_eq_zero.mp hz).resolve_right hw

private noncomputable def shift (v : Fin s → A) (i : Fin s) : Function.End A :=
  fun x => v i + A.ρ (gen i) x

private theorem shift_twice (v : Fin s → A) (i : Fin s)
    (hn : v i + A.ρ (gen i) (v i) = 0) :
    shift A v i * shift A v i = 1 := by
  funext x
  change v i + A.ρ (gen i) (v i + A.ρ (gen i) x) = x
  rw [map_add,← add_assoc,hn,zero_add,← mul_apply_eq_comp,← map_mul,gen_gen,map_one]
  rfl

private theorem shift_commutes (v : Fin s → A) (i j : Fin s)
    (hn : v i + A.ρ (gen i) (v j) = v j + A.ρ (gen j) (v i)) :
    Commute (shift A v i) (shift A v j) := by
  apply funext
  intro x
  change v i + A.ρ (gen i) (v j + A.ρ (gen j) x) =
    v j + A.ρ (gen j) (v i + A.ρ (gen i) x)
  rw [map_add,map_add,← add_assoc,← add_assoc,hn,← mul_apply_eq_comp,← mul_apply_eq_comp,
    ← map_mul,← map_mul,mul_comm (gen i) (gen j)]

theorem extend (act : ∀ i x, A.ρ (gen i) x = x + φ i x • w)
    (v : Fin s → A) (hv : v ∈ LinearMap.ker (constraint φ)) :
    ∃ d : cocycles₁ A, evaluate A d = v := by
  obtain ⟨diag,symm⟩ := (admissible_iff φ v).mp hv
  have hinv (i : Fin s) : shift A v i * shift A v i = 1 := by
    apply shift_twice
    rw [act,diag i,zero_smul,add_zero,twice_zero]
  let S (i : Fin s) := bitHom (shift A v i) (hinv i)
  have hcomm : Pairwise fun i j => ∀ x y, Commute (S i x) (S j y) := by
    intro i j _ x y
    rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl
    · simp
    · simp
    · simp
    · simp only [S,bitHom_bit]
      apply shift_commutes
      rw [act,act,symm i j]
      abel
  let F : Cube s →* Function.End A := MonoidHom.noncommPiCoprod S hcomm
  have Fg (i : Fin s) : F (gen i) = shift A v i :=
    (MonoidHom.noncommPiCoprod_mulSingle S i bit).trans (bitHom_bit _ _)
  have affine (g : Cube s) : ∀ x, F g x = F g 0 + A.ρ g x := by
    apply Pi.mulSingle_induction (fun h : Cube s => ∀ x, F h x = F h 0 + A.ρ h x) g
    · intro x
      simp only [map_one,one_apply_eq_self]
      exact (zero_add x).symm
    · intro a b ha hb x
      rw [map_mul,map_mul]
      change F a (F b x) = F a (F b 0) + A.ρ a (A.ρ b x)
      rw [ha,hb,ha (F b 0),map_add,add_assoc]
    · intro i x
      rcases bit_cases x with rfl | rfl
      · intro y
        simp only [Pi.mulSingle_one,map_one,one_apply_eq_self]
        exact (zero_add y).symm
      · intro y
        change F (gen i) y = F (gen i) 0 + A.ρ (gen i) y
        simp [Fg,shift]
  let d : cocycles₁ A := ⟨fun g => F g 0, (mem_cocycles₁_iff _).mpr fun g h => by
    rw [map_mul]
    change F g (F h 0) = A.ρ g (F h 0) + F g 0
    rw [affine,add_comm]⟩
  refine ⟨d,?_⟩
  funext i
  change F (gen i) 0 = v i
  simp [Fg,shift]

noncomputable def tupleEquiv (act : ∀ i x, A.ρ (gen i) x = x + φ i x • w) (hw : w ≠ 0) :
    cocycles₁ A ≃ₗ[ZMod 2] LinearMap.ker (constraint φ) :=
  LinearEquiv.ofBijective ((evaluate A).codRestrict _ (evaluate_mem A φ w act hw)) ⟨
    fun _ _ h => evaluate_injective A (congrArg Subtype.val h), fun v => by
      obtain ⟨d,hd⟩ := extend A φ w act v v.property
      exact ⟨d,Subtype.ext hd⟩⟩

theorem annihilates_image (act : ∀ i x, A.ρ (gen i) x = x + φ i x • w) (hw : w ≠ 0) :
    ∀ i, φ i w = 0 := by
  intro i
  by_contra hn
  have ht : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hone := (ht (φ i w)).resolve_left hn
  have hz : A.ρ (gen i) w = 0 := by rw [act,hone,one_smul,twice_zero]
  have hh := congrArg (A.ρ (gen i)) hz
  rw [← mul_apply_eq_comp,← map_mul,gen_gen,map_one,one_apply_eq_self,map_zero] at hh
  exact hw hh

theorem actual_cocycle_dichotomy [FiniteDimensional (ZMod 2) A]
    (act : ∀ i x, A.ρ (gen i) x = x + φ i x • w) (hw : w ≠ 0)
    (ind : LinearIndependent (ZMod 2) φ) (hs : 0<s)
    (bound : finrank (ZMod 2) (cocycles₁ A) ≤ finrank (ZMod 2) A) :
    s=1 ∨ s=2 ∧ finrank (ZMod 2) A=3 := by
  rw [(tupleEquiv A φ w act hw).finrank_eq] at bound
  exact transvection_dichotomy φ ind hs hw (annihilates_image A φ w act hw) bound

end MannTwo.TransvectionCocycles

namespace MannPeriodic.TwoTransvectionRealization
open Module groupCohomology MannOdd.Restriction MannTwo.TransvectionCocycles
open Subgroup

abbrev k := ZMod 2

variable {Q : Type} [Group Q] (A : Rep.{0} k Q) (w : A)
section Coordinates
variable (hw : w ≠ 0)
variable (hd : ∀ (g : Q) (v : A), A.ρ g v - v ∈ Submodule.span k {w})

noncomputable def functional (g : Q) : Module.Dual k A :=
  (LinearEquiv.coord k A w hw).toLinearMap.comp
    (((A.ρ g) - 1).codRestrict (Submodule.span k {w}) (hd g))

theorem action_formula (g : Q) (v : A) :
    A.ρ g v = v + functional A w hw hd g v • w := by
  have h := LinearEquiv.coord_apply_smul k A w hw ⟨_,hd g v⟩
  change functional A w hw hd g v • w = A.ρ g v - v at h
  rw [h]
  abel

include hw hd in
private theorem fixes_generator (g : Q) : A.ρ g w = w := by
  have he := action_formula A w hw hd g w
  rcases (show ∀ a : k, a = 0 ∨ a = 1 by decide) (functional A w hw hd g w) with h | h
  · simpa only [h,zero_smul,add_zero] using! he
  · rw [h,one_smul,← two_smul k,show (2:k) = 0 by decide,zero_smul] at he
    exfalso
    apply hw
    have hh := congrArg (A.ρ g⁻¹) he
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at hh
    exact hh

include hw in
private theorem coeff_inj {a b : k} (h : a • w = b • w) : a = b :=
  (LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton k hw)) h

theorem functional_mul (g h : Q) : functional A w hw hd (g*h) =
    functional A w hw hd g + functional A w hw hd h := by
  ext v
  apply coeff_inj A w hw
  have he : v + functional A w hw hd (g*h) v • w =
      v + (functional A w hw hd g v + functional A w hw hd h v) • w := by
    rw [← action_formula, map_mul,mul_apply_eq_comp,action_formula A w hw hd h v,
      map_add,map_smul,fixes_generator A w hw hd g,action_formula A w hw hd g v,add_smul,add_assoc]
  exact add_left_cancel he

private theorem functional_one : functional A w hw hd (1 : Q) = 0 := by
  have h := functional_mul A w hw hd (1:Q) 1
  rw [one_mul] at h
  exact (add_eq_left.mp h.symm)

noncomputable def functionals : Submodule k (Module.Dual k A) where
  carrier := Set.range (functional A w hw hd)
  zero_mem' := ⟨1,functional_one A w hw hd⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b,functional_mul A w hw hd a b⟩
  smul_mem' := by
    intro a v hv
    rcases (show ∀ a : k, a = 0 ∨ a = 1 by decide) a with rfl | rfl
    · rw [zero_smul]; exact ⟨1,functional_one A w hw hd⟩
    · rwa [one_smul]

private noncomputable def functionalHom : Q →* Multiplicative (functionals A w hw hd) where
  toFun g := Multiplicative.ofAdd ⟨functional A w hw hd g, g,rfl⟩
  map_one' := congrArg Multiplicative.ofAdd (Subtype.ext (functional_one A w hw hd))
  map_mul' g h := congrArg Multiplicative.ofAdd (Subtype.ext (functional_mul A w hw hd g h))

noncomputable def functionalEquiv (faith : Function.Injective A.ρ) :
    Q ≃* Multiplicative (functionals A w hw hd) :=
  MulEquiv.ofBijective (functionalHom A w hw hd) ⟨by
    intro g h eqg
    have he : functional A w hw hd g = functional A w hw hd h :=
      congrArg (fun v : Multiplicative (functionals A w hw hd) => v.toAdd.val) eqg
    apply faith
    ext x
    rw [action_formula A w hw hd g,action_formula A w hw hd h,he], by
    intro f
    obtain ⟨g,h⟩ := f.toAdd.property
    exact ⟨g,congrArg Multiplicative.ofAdd (Subtype.ext h)⟩⟩

end Coordinates

private noncomputable def cubeCoords {D : Type} [AddCommGroup D] [Module k D] {s : ℕ}
    (b : Basis (Fin s) k D) : Multiplicative D ≃* Cube s where
  toFun d i := Multiplicative.ofAdd (b.equivFun d.toAdd i)
  invFun v := Multiplicative.ofAdd (b.equivFun.symm (fun i => (v i).toAdd))
  left_inv v := congrArg Multiplicative.ofAdd (b.equivFun.symm_apply_apply v.toAdd)
  right_inv v := funext fun i => congrArg (fun f : Fin s → k => Multiplicative.ofAdd (f i))
    (b.equivFun.apply_symm_apply (fun j => (v j).toAdd))
  map_mul' x y := funext fun i => congrArg (fun f : Fin s → k => Multiplicative.ofAdd (f i))
    (b.equivFun.map_add x.toAdd y.toAdd)

private theorem cubeCoords_basis {D : Type} [AddCommGroup D] [Module k D] {s : ℕ}
    (b : Basis (Fin s) k D) (i : Fin s) :
    cubeCoords b (Multiplicative.ofAdd (b i)) = gen i := by
  funext j
  change Multiplicative.ofAdd (b.equivFun (b i) j) = gen i j
  rw [Basis.equivFun_self]
  by_cases h : i = j
  · subst j; simp [gen, bit]
  · simp [gen,h,Ne.symm h]

attribute [-instance] AddSubgroupClass.instZModModule in
private theorem subspace_coordinates {V : Type} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (D : Submodule k V) (f : Q ≃* Multiplicative D) :
    ∃ (s : ℕ) (e : Cube s ≃* Q) (φ : Fin s → V), LinearIndependent k φ ∧
      ∀ i, (f (e (gen i))).toAdd.val = φ i := by
  let _ : Module.Free k D := Module.Free.of_divisionRing k D
  let b := Module.finBasis k D
  let c := cubeCoords (D := D) b
  let e := f.trans c
  refine ⟨finrank k D, e.symm, D.subtype ∘ b,
    b.linearIndependent.map' D.subtype (Submodule.ker_subtype D), ?_⟩
  intro i
  have h : f (e.symm (gen i)) = Multiplicative.ofAdd (b i) :=
    c.injective ((e.apply_symm_apply (gen i)).trans (cubeCoords_basis (D := D) b i).symm)
  exact congrArg (fun z : Multiplicative D => z.toAdd.val) h

theorem exists_cube_coordinates [FiniteDimensional k A] (hw : w ≠ 0)
    (hd : ∀ (g : Q) (v : A), A.ρ g v - v ∈ Submodule.span k {w})
    (faith : Function.Injective A.ρ) :
    ∃ (s : ℕ) (e : Cube s ≃* Q) (φ : Fin s → Module.Dual k A), LinearIndependent k φ ∧
      ∀ i v, A.ρ (e (gen i)) v = v + φ i v • w := by
  obtain ⟨s, e, φ, hi, he⟩ := subspace_coordinates (functionals A w hw hd)
    (functionalEquiv A w hw hd faith)
  refine ⟨s, e, φ, hi, fun i v => ?_⟩
  have h : functional A w hw hd (e (gen i)) = φ i := he i
  rw [action_formula A w hw hd, h]

noncomputable def cocycleEquiv {T : Type} [Group T] (e : T ≃* Q) :
    cocycles₁ A ≃ₗ[k] cocycles₁ (restrictRep e.toMonoidHom A) where
  toFun d := ⟨fun t => d (e t), (mem_cocycles₁_iff _).mpr fun g h => by
    rw [map_mul]; exact (mem_cocycles₁_iff _).mp d.2 _ _⟩
  invFun d := ⟨fun g => d (e.symm g), (mem_cocycles₁_iff _).mpr fun g h => by
    rw [map_mul]
    have he := (mem_cocycles₁_iff _).mp d.2 (e.symm g) (e.symm h)
    change _ = A.ρ (e (e.symm g)) _ + _ at he
    simpa only [e.apply_symm_apply] using! he⟩
  left_inv d := cocycles₁_ext fun g => congrArg (fun t => d t) (e.apply_symm_apply g)
  right_inv d := cocycles₁_ext fun g => congrArg (fun t => d t) (e.symm_apply_apply g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem group_order_dichotomy [Finite Q] [Nontrivial Q] [FiniteDimensional k A]
    (hw : w ≠ 0) (hd : ∀ (g : Q) (v : A), A.ρ g v - v ∈ Submodule.span k {w})
    (faith : Function.Injective A.ρ) (cap : finrank k (cocycles₁ A) ≤ finrank k A) :
    Nat.card Q = 2 ∨ Nat.card Q = 4 ∧ finrank k A = 3 := by
  obtain ⟨s,e,φ,hi,ha⟩ := exists_cube_coordinates A w hw hd faith
  let C := restrictRep e.toMonoidHom A
  letI : FiniteDimensional k C := inferInstanceAs (FiniteDimensional k A)
  have card : Nat.card Q = 2^s := by
    rw [← Nat.card_congr e.toEquiv, show Nat.card (Cube s) = Nat.card B ^ Nat.card (Fin s) from Nat.card_fun,
      show Nat.card (Fin s) = s by rw [Nat.card_eq_fintype_card,Fintype.card_fin], show Nat.card B = 2 from Nat.card_zmod 2]
  have hs : 0 < s := by
    have ht := Finite.one_lt_card (α := Q)
    apply Nat.pos_of_ne_zero
    intro hs0
    exact ht.ne' (by simpa only [hs0,pow_zero] using! card)
  have hc : finrank k (cocycles₁ C) ≤ finrank k C := by
    rw [← (cocycleEquiv A e).finrank_eq]; exact cap
  rcases actual_cocycle_dichotomy C φ w ha hw hi hs hc with h | ⟨h,h3⟩
  · left; simpa only [h,pow_one] using! card
  · right; exact ⟨by simpa only [h] using! card,h3⟩

def displacementSubgroup (L : Submodule k A) : Subgroup Q where
  carrier := {g | ∀ v : A, A.ρ g v - v ∈ L}
  one_mem' := by
    intro v
    simp only [map_one,one_apply_eq_self,sub_self,Submodule.zero_mem]
  mul_mem' := by
    intro a b ha hb v
    have h := L.add_mem (ha (A.ρ b v)) (hb v)
    simpa only [map_mul,mul_apply_eq_comp,sub_add_sub_cancel] using! h
  inv_mem' := by
    intro a ha v
    have h := L.neg_mem (ha (A.ρ a⁻¹ v))
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,neg_sub] at h
    exact h

open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Thompson
variable {P : Type} [Group P] [Finite P]

omit [Finite P] in

theorem faithful_of_selfcentralizing (W : Subgroup P) [W.Normal]
    (hW : IsElementaryAt 2 W) (hc : centralizer (W : Set P) ≤ W) :
    Function.Injective (relativeRepresentation W 2).ρ := by
  let A := relativeRepresentation W 2
  have ker (g : P ⧸ W) (hg : A.ρ g = 1) : g = 1 := by
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective W g
    apply (QuotientGroup.eq_one_iff t).mpr
    apply hc
    intro v hv
    let u : elementaryCenter W 2 := ⟨v,hv,fun s hs => hW.2 _ hv _ hs,hW.1 _ hv⟩
    have eqv := LinearMap.congr_fun hg (Additive.ofMul u)
    have he : t * v * t⁻¹ = v := congrArg (fun a : A => (show elementaryCenter W 2 from a.toMul).val) eqv
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  intro a b hab
  have hh : A.ρ (a⁻¹ * b) = 1 := by
    rw [map_mul,← hab,← map_mul,inv_mul_cancel,map_one]
  exact inv_mul_eq_one.mp (ker _ hh)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in

theorem subgroup_cocycle_cap (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P) (H : Subgroup (P ⧸ W)) :
    finrank k (cocycles₁ (restrictRep H.subtype (relativeRepresentation W 2))) ≤
      finrank k (relativeRepresentation W 2) := by
  let A := relativeRepresentation W 2
  let R := restrictRep H.subtype A
  letI := Fintype.ofFinite (P ⧸ W)
  letI := Fintype.ofFinite H
  letI : FiniteDimensional k R := inferInstanceAs (FiniteDimensional k A)
  have h : finrank k (H1 A) ≤ finrank k A.ρ.invariants := EqualCohomology.relative_h1_le cap W ⟨W,hW⟩ le_rfl
  have hr := subgroupRestrictionInequality (hP.to_quotient W) H A
  have hd := cocycleDimension R
  change finrank k (H1 R) + H.index * finrank k A.ρ.invariants ≤
    finrank k R.ρ.invariants + H.index * finrank k (H1 A) at hr
  have hb : finrank k (H1 R) ≤ finrank k R.ρ.invariants :=
    Nat.le_of_add_le_add_right ((Nat.add_le_add_left (Nat.mul_le_mul_left H.index h) _).trans hr)
  change finrank k (cocycles₁ R) + finrank k R.ρ.invariants = finrank k A + finrank k (H1 R) at hd
  change finrank k (cocycles₁ R) ≤ finrank k A
  omega

omit [Finite P] in

theorem thompson_displacement (W : Subgroup P) [W.Normal]
    (hunique : ∀ E ∈ MaximumElementaryAt 2 P, E ≤ frattini P → E = W)
    (z : relativeRepresentation W 2)
    (hgen : ∀ E ∈ MaximumElementaryAt 2 P, ∀ x ∈ E, x ∉ frattini P →
      ∀ v, (relativeRepresentation W 2).ρ (QuotientGroup.mk' W x) v - v ∈
        Submodule.span k {z}) :
    (thompson 2 P).map (QuotientGroup.mk' W) ≤
      displacementSubgroup (relativeRepresentation W 2) (Submodule.span k {z}) := by
  let q := QuotientGroup.mk' W
  let D := displacementSubgroup (relativeRepresentation W 2) (Submodule.span k {z})
  let T := D.comap q
  apply Subgroup.map_le_iff_le_comap.mpr
  apply sSup_le
  intro E hE a ha
  change a ∈ T
  by_cases h : E ≤ frattini P
  · have haW : a ∈ W := (hunique E hE h) ▸ ha
    change q a ∈ D
    rw [show q a = 1 from (QuotientGroup.eq_one_iff a).mpr haW]
    exact D.one_mem
  by_cases haF : a ∈ frattini P
  · obtain ⟨b,hb,hbF⟩ := not_le_iff_exists_mem_notMem.mp h
    have hba : b*a ∉ frattini P := fun hh => hbF ((frattini P).mul_mem_cancel_right haF |>.mp hh)
    have hbT : b ∈ T := hgen E hE b hb hbF
    have hbaT : b*a ∈ T := hgen E hE _ (E.mul_mem hb ha) hba
    simpa using! T.mul_mem (T.inv_mem hbT) hbaT
  · exact hgen E hE _ ha haF

theorem thompson_dichotomy (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P) (hw : W ≤ frattini P)
    (hunique : ∀ E ∈ MaximumElementaryAt 2 P, E ≤ frattini P → E = W)
    (hc : centralizer (W : Set P) ≤ W)
    (z : relativeRepresentation W 2) (hz : z ≠ 0)
    (hgen : ∀ E ∈ MaximumElementaryAt 2 P, ∀ x ∈ E, x ∉ frattini P →
      ∀ v, (relativeRepresentation W 2).ρ (QuotientGroup.mk' W x) v - v ∈ Submodule.span k {z})
    {E : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P) (hout : ¬ E ≤ frattini P) :
    W.relIndex (thompson 2 P) = 2 ∨ W.relIndex (thompson 2 P) = 4 ∧ Nat.card W = 8 := by
  let A := relativeRepresentation W 2
  let q := QuotientGroup.mk' W
  let H := (thompson 2 P).map q
  let R := restrictRep H.subtype A
  letI : FiniteDimensional k R := inferInstanceAs (FiniteDimensional k A)
  have hker : q.ker = W := QuotientGroup.ker_mk' _
  have hindex : W.relIndex (thompson 2 P) = Nat.card H :=
    (congrArg (fun K : Subgroup P => K.relIndex (thompson 2 P)) hker.symm).trans
      (Subgroup.relIndex_ker _ q)
  obtain ⟨x,hx,hxF⟩ := not_le_iff_exists_mem_notMem.mp hout
  letI : Nontrivial H := ⟨⟨⟨q x,mem_map_of_mem q (maximum_le hE hx)⟩,1,
    fun he => hxF (hw ((QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val he)))⟩⟩
  have hd (g : H) : ∀ v : R, R.ρ g v - v ∈ Submodule.span k {z} :=
    thompson_displacement W hunique z hgen g.property
  have hf : Function.Injective R.ρ := (faithful_of_selfcentralizing W hW.1 hc).comp Subtype.val_injective
  have hh := group_order_dichotomy R z hz hd hf (subgroup_cocycle_cap hP cap W hW H)
  rw [hindex]
  rcases hh with h | ⟨h,h3⟩
  · exact Or.inl h
  · right; refine ⟨h,?_⟩
    rw [RankDropGeometry.card_coefficient W hW.1,show finrank k A = 3 from h3]
    decide

theorem characteristic_outside_maximum (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P) (hw : W ≤ frattini P)
    (hunique : ∀ E ∈ MaximumElementaryAt 2 P, E ≤ frattini P → E = W)
    (hcard : Nat.card (P ⧸ frattini P) ≤ 4) (hmove : ¬ elementaryCenter (frattini P) 2 ≤ center P)
    (hb : elementaryCenter (frattini P) 2 ≤ W)
    (hB : 8 ≤ Nat.card (elementaryCenter (frattini P) 2)) (hc : centralizer (W : Set P) ≤ W)
    (z : relativeRepresentation W 2) (hz : z ≠ 0)
    (hgen : ∀ F ∈ MaximumElementaryAt 2 P, ∀ x ∈ F, x ∉ frattini P →
      ∀ v, (relativeRepresentation W 2).ρ (QuotientGroup.mk' W x) v - v ∈ Submodule.span k {z})
    {E : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P) (hout : ¬ E ≤ frattini P) :
    E.Characteristic :=
  TwoInvolutions.characteristic_outside_maximum_of_moving_dichotomy W hW hw hunique hcard
    hmove hb hB hc ((thompson_dichotomy hP cap W hW hw hunique hc z hz hgen hE hout).imp_right
    fun h => h.2.le) hE hout

end MannPeriodic.TwoTransvectionRealization

namespace MannTwo.TraceGeometry
open Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles MannOdd.StrictTransport
open scoped Pointwise
variable {P : Type*} [Group P] {p : ℕ}

def movingProduct (p : ℕ) (X : Subgroup P) [X.Normal] (E : Subgroup P) :
    Subgroup (MulAut P) :=
  relativeGroup X p ⊔ (E ⊓ X).map MulAut.conj

theorem generated_over_kernel {A Q : Type*} [Group A] [Group Q] (f : A →* Q)
    {E K : Subgroup A} (hKE : K ≤ E) (himage : E.map f ≤ K.map f) :
    K ⊔ (E ⊓ f.ker) = E := by
  apply le_antisymm (sup_le hKE inf_le_left)
  intro x hx
  obtain ⟨y, hy, hyx⟩ := himage (mem_map_of_mem f hx)
  have hker : y⁻¹ * x ∈ f.ker := by
    change f (y⁻¹ * x) = 1
    rw [map_mul, map_inv, hyx, inv_mul_cancel]
  have h := (K ⊔ (E ⊓ f.ker)).mul_mem (mem_sup_left hy)
      (mem_sup_right (show y⁻¹ * x ∈ E ⊓ f.ker from ⟨E.mul_mem (E.inv_mem (hKE hy)) hx, hker⟩))
  simpa only [mul_inv_cancel_left] using! h

theorem mem_of_inner_mem_movingProduct [Finite P]
    (X : Subgroup P) [X.Normal] {E F K : Subgroup P}
    (hE : IsElementaryAt p E) (hF : F ∈ MaximumElementaryAt p P)
    (hKE : K ≤ E) (hKF : K ≤ F) (hgen : K ⊔ (F ⊓ X) = F)
    {x : P} (hx : x ∈ E ⊓ X) (hc : MulAut.conj x ∈ movingProduct p X F) :
    x ∈ F := by
  have hcomm (a : MulAut P) (ha : a ∈ relativeGroup X p) (b : MulAut P)
      (hb : b ∈ (F ⊓ X).map MulAut.conj) : Commute a b := by
    obtain ⟨y, hy, rfl⟩ := hb
    exact relativeGroup_commute_inner X p ha hy.2
  change MulAut.conj x ∈ ((relativeGroup X p ⊔ (F ⊓ X).map MulAut.conj :
    Subgroup (MulAut P)) : Set _) at hc
  rw [coe_sup_of_commuting _ _ hcomm] at hc
  obtain ⟨a, ha, _, ⟨y, hy, rfl⟩, haxy⟩ := hc
  let z := x * y⁻¹
  have hza : MulAut.conj z = a := by
    change MulAut.conj (x * y⁻¹) = a
    rw [map_mul, map_inv, ← haxy, mul_assoc, mul_inv_cancel, mul_one]
  have hzfix := ((mem_relativeGroup_iff X p (MulAut.conj z)).mp (hza ▸ ha)).1
  have hzX (v : P) (hv : v ∈ X) : Commute z v :=
    mul_inv_eq_iff_eq_mul.mp (hzfix v hv)
  have hzy : z * y = x := by simp [z, mul_assoc]
  have hzp : z ^ p = 1 := by
    have h := ((hzX y hy.2).mul_pow p).symm
    simpa only [hzy, hE.1 x hx.1, hF.1.1 y hy.1, mul_one] using! h
  have hcen : F ≤ centralizer ({z} : Set P) := by
    rw [← hgen]
    apply sup_le
    · intro k hk
      apply mem_centralizer_singleton_iff.mpr
      exact ((show Commute x k from hE.2 x hx.1 k (hKE hk)).mul_left
        ((show Commute y k from hF.1.2 y hy.1 k (hKF hk)).inv_left)).symm.eq
    · exact fun v hv => mem_centralizer_singleton_iff.mpr (hzX v hv.2).symm.eq
  have hzF : z ∈ F := mem_maximum_of_commuting hF hzp
    (fun k hk => (show Commute k z from mem_centralizer_singleton_iff.mp (hcen hk)).symm)
  exact hzy ▸ F.mul_mem hzF hy.1

theorem movingProduct_injective_on_family [Finite P] (X : Subgroup P) [X.Normal]
    {E F K : Subgroup P} (hE : E ∈ MaximumElementaryAt p P)
    (hF : F ∈ MaximumElementaryAt p P) (hKE : K ≤ E) (hKF : K ≤ F)
    (hEg : K ⊔ (E ⊓ X) = E) (hFg : K ⊔ (F ⊓ X) = F)
    (heq : movingProduct p X E = movingProduct p X F) : E = F := by
  apply Subgroup.eq_of_le_of_card_ge _ (hE.2 _ hF.1)
  rw [← hEg]
  apply sup_le hKF
  intro x hx
  apply mem_of_inner_mem_movingProduct X hE.1 hF hKE hKF hFg hx
  rw [← heq]
  exact mem_sup_right (mem_map_of_mem _ hx)

theorem generates_over_index_two_image [Finite P] (X E : Subgroup P) [X.Normal]
    (w : P) (hw : w ∈ E) (hout : w ∉ X)
    (hsize : Nat.card (E.map (QuotientGroup.mk' X)) ≤ 2) :
    zpowers w ⊔ (E ⊓ X) = E := by
  let q := QuotientGroup.mk' X
  have hn : q w ≠ 1 := fun he => hout ((QuotientGroup.eq_one_iff w).mp he)
  have hle : zpowers w ≤ E := zpowers_le.mpr hw
  let T := (zpowers w).map q
  let t : T := ⟨q w, mem_map_of_mem q (mem_zpowers w)⟩
  have ht : t ≠ 1 := fun he => hn (congrArg Subtype.val he)
  letI : Nontrivial T := ⟨⟨t, 1, ht⟩⟩
  have hcard : 2 ≤ Nat.card T := Finite.one_lt_card
  have him : T = E.map q := eq_of_le_of_card_ge (map_mono hle) (hsize.trans hcard)
  have hg := generated_over_kernel q hle him.ge
  simpa only [q, QuotientGroup.ker_mk'] using! hg

theorem map_frattini_le {Q : Type*} [Group Q] [Finite P] [Finite Q]
    [Fact p.Prime] (hP : IsPGroup p P) (hQ : IsPGroup p Q) (f : P →* Q) :
    (frattini P).map f ≤ frattini Q := by
  rintro _ ⟨x, hx, rfl⟩
  rw [frattini_eq_modP_ker hP] at hx
  rw [frattini_eq_modP_ker hQ]
  change PeriodicAutomorphismSequences.Elementary.modPProjection p Q (f x) = 1
  rw [← ScalarShears.mapHead_projection p f x, show PeriodicAutomorphismSequences.Elementary.modPProjection p P x = 1 from hx,
    map_one]

def traceSubgroup (J : Subgroup P) : Subgroup P :=
  (frattini J).map J.subtype ⊔ ⁅(⊤ : Subgroup P), J⁆

theorem traceSubgroup_le_frattini [Finite P] [Fact p.Prime]
    (hP : IsPGroup p P) (J : Subgroup P) : traceSubgroup J ≤ frattini P := by
  apply sup_le (map_frattini_le (hP.to_subgroup J) hP J.subtype)
  have hc : ⁅(⊤ : Subgroup P), J⁆ ≤ commutator P := commutator_mono le_rfl le_top
  rw [frattini_eq_modP_ker hP]
  exact hc.trans (Group.Abelianization.commutator_le_ker _)

theorem map_traceSubgroup_le {Q : Type*} [Group Q] [Finite P] [Finite Q]
    [Fact p.Prime] (hP : IsPGroup p P) (hQ : IsPGroup p Q)
    (f : P →* Q) {J : Subgroup P} {J' : Subgroup Q} (hJ : J.map f ≤ J') :
    (traceSubgroup J).map f ≤ traceSubgroup J' := by
  let g : J →* J' := (f.comp J.subtype).codRestrict J' (fun j => hJ (mem_map_of_mem f j.property))
  have hg := map_frattini_le (hP.to_subgroup J) (hQ.to_subgroup J') g
  rw [traceSubgroup, Subgroup.map_sup, map_commutator]
  apply sup_le
  · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact mem_sup_left (show f (j : P) ∈ (frattini J').map J'.subtype from
      ⟨g j, hg (mem_map_of_mem g hj), rfl⟩)
  · exact (commutator_mono le_top hJ).trans le_sup_right

theorem map_thompson_le_of_cover {Q : Type*} [Group Q] (f : P →* Q)
    (cover : ∀ E ∈ MaximumElementaryAt p P, ∃ F ∈ MaximumElementaryAt p Q, E.map f ≤ F) :
    (Thompson.thompson p P).map f ≤ Thompson.thompson p Q := by
  apply map_le_iff_le_comap.mpr
  apply sSup_le
  intro E hE
  obtain ⟨F,hF,hEF⟩ := cover E hE
  exact map_le_iff_le_comap.mp (hEF.trans (Thompson.maximum_le hF))

end MannTwo.TraceGeometry

namespace MannTwo.MovingMaximum
open Subgroup MannOdd MannOdd.Transport MannOdd.StrictTransport MannOdd.RelativeCocycles
open MannTwo.TraceGeometry
variable {P : Type} [Group P] [Finite P]

theorem inside_replacement (X E : Subgroup P) [X.Normal]
    (hE : E ∈ MaximumElementaryAt 2 P)
    (hsize : Nat.card (E.map (QuotientGroup.mk' X)) ≤ 2)
    (hmove : ¬ E ≤ X → ¬ elementaryCenter X 2 ≤ E) :
    elementaryCenter X 2 ⊔ (E ⊓ X) ∈ MaximumElementaryAt 2 P := by
  let B := elementaryCenter X 2
  let T := E ⊓ X
  let R := B ⊔ T
  have heR : IsElementaryAt 2 R := by
    apply elementary_sup_of_commuting
    · exact ⟨fun _ hx => hx.2.2, fun _ hx _ hy => (hx.2.1 _ hy.1).eq⟩
    · exact ⟨fun _ hx => hE.1.1 _ hx.1, fun _ hx _ hy => hE.1.2 _ hx.1 _ hy.1⟩
    · exact fun _ hb _ ht => hb.2.1 _ ht.2
  refine ⟨heR, fun F hF => (hE.2 F hF).trans ?_⟩
  by_cases hEX : E ≤ X
  · exact card_le_of_le (by simpa only [T, inf_eq_left.mpr hEX] using! (le_sup_right : T ≤ R))
  have hlt : T < R := lt_of_le_of_ne le_sup_right (by
    intro he
    exact hmove hEX ((show B ≤ R from le_sup_left).trans (he.ge.trans inf_le_left)))
  obtain ⟨k,hk⟩ := card_dvd_of_le hlt.le
  have hpos : 0 < Nat.card T := Nat.card_pos
  have hcard : Nat.card T < Nat.card R := lt_of_not_ge
    (fun hh => hlt.ne (eq_of_le_of_card_ge hlt.le hh))
  have hk2 : 2 ≤ k := by
    by_contra! hh
    interval_cases k <;> simp_all
  calc
    Nat.card E = Nat.card (E.map (QuotientGroup.mk' X)) * Nat.card T :=
      (RelativeRestriction.card_quotient_image_mul_inf X E).symm
    _ ≤ 2 * Nat.card T := Nat.mul_le_mul_right _ hsize
    _ ≤ k * Nat.card T := Nat.mul_le_mul_right _ hk2
    _ = Nat.card R := (Nat.mul_comm _ _).trans hk.symm

theorem movingProduct_maximum (X E : Subgroup P) [X.Normal]
    (hE : E ∈ MaximumElementaryAt 2 P)
    (cap : MannPeriodic.RankCap 2 P)
    (hsize : Nat.card (E.map (QuotientGroup.mk' X)) ≤ 2)
    (hmove : ¬ E ≤ X → ¬ elementaryCenter X 2 ≤ E)
    (hH1 : Nat.card (crossedH1 (quotientAction X 2)) = Nat.card (elementaryCenter (⊤ : Subgroup P) 2)) :
    movingProduct 2 X E ∈ MaximumElementaryAt 2 (MulAut P) := by
  let B := elementaryCenter X 2
  let R := B ⊔ (E ⊓ X)
  have hR : R ∈ MaximumElementaryAt 2 P := inside_replacement X E hE hsize hmove
  have hRX : R ≤ X := sup_le (elementaryCenter_le _ _) inf_le_right
  have hB : B.map MulAut.conj ≤ relativeGroup X 2 := by
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨principalHom (quotientAction X 2) ⟨b, hb⟩, relativeHom_principal X 2 ⟨b, hb⟩⟩
  have hprod : movingProduct 2 X E = relativeGroup X 2 ⊔ R.map MulAut.conj := by
    change relativeGroup X 2 ⊔ (E ⊓ X).map MulAut.conj =
      relativeGroup X 2 ⊔ (B ⊔ (E ⊓ X)).map MulAut.conj
    rw [Subgroup.map_sup, ← sup_assoc, sup_eq_left.mpr hB]
  have hc := card_relative_sup_innerImage X R 2 hRX le_sup_left hR.1.1
  rw [Nat.card_congr (centerPartEquiv R hR), hH1] at hc
  have hcard := Nat.eq_of_mul_eq_mul_right Nat.card_pos hc
  rw [hprod]
  refine ⟨elementary_actorProduct ?_ hR.1 ?_ hRX, fun A hA => (cap R hR A hA).trans hcard.ge⟩
  · exact ⟨fun _ ha => relativeGroup_pow_eq_one X 2 ha,
      fun _ ha _ hb => (relativeGroup_commute X 2 ha hb).eq⟩
  · exact fun a ha => ((mem_relativeGroup_iff X 2 a).mp ha).1

theorem moving_transfers (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P)
    (cap : MannPeriodic.RankCap 2 P)
    (moves : ∀ E ∈ MaximumElementaryAt 2 P, ¬ E ≤ frattini P → ¬ elementaryCenter (frattini P) 2 ≤ E)
    (hH1 : Nat.card (crossedH1 (quotientAction (frattini P) 2)) =
      Nat.card (elementaryCenter (⊤ : Subgroup P) 2))
    (E : Subgroup P) (hE : E ∈ MaximumElementaryAt 2 P) :
    movingProduct 2 (frattini P) E ∈ MaximumElementaryAt 2 (MulAut P) ∧
      ∃ F ∈ MaximumElementaryAt 2 (MulAut P), E.map MulAut.conj ≤ F := by
  have hsz := Nat.le_of_dvd (by decide : 0 < 2)
    (MannPeriodic.FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hSoc cap E hE)
  have hmax := movingProduct_maximum _ E hE cap hsz (moves E hE) hH1
  refine ⟨hmax, ?_⟩
  by_cases hin : E ≤ frattini P
  · refine ⟨_, hmax, ?_⟩
    change E.map MulAut.conj ≤ relativeGroup (frattini P) 2 ⊔ (E ⊓ frattini P).map MulAut.conj
    rw [inf_eq_left.mpr hin]
    exact le_sup_right
  obtain ⟨D, _,hd,hc,hfix,hD,_⟩ :=
    MannPeriodic.LineDetection.exists_detecting_shears_of_socle_le hP hSoc cap E hE hin
  exact ⟨_, MannPeriodic.LineDetection.maximum_product_of_disjoint cap D hd hc hD E hE
    (MannOdd.LineDetection.detects_inner_intersection D E hE.1 hfix), le_sup_right⟩

end MannTwo.MovingMaximum

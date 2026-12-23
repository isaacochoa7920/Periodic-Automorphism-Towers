import FiniteAutomorphismCycles.Transvections

/-! Track the lines moved by conjugation as the inner maps advance around a cycle. -/

open scoped IsMulCommutative

noncomputable section
open CategoryTheory Module groupCohomology
open MannOdd MannOdd.LineLifting MannOdd.Restriction MannOdd.FrattiniLineModule
open MannOdd.RelativeCocycles MannOdd.Transport Subgroup
namespace MannPeriodic.TwoMovingLine

private abbrev k := ZMod 2

private abbrev generator (S : Type) [Group S] : Line 2 × S := (Multiplicative.ofAdd 1,1)

theorem character_lifts_iff {S U : Type} [Group S] [AddCommGroup U] [Module (ZMod 2) U]
    (B : Rep.{0} (ZMod 2) (Line 2 × S)) (i : lineKernel 2 S U ⟶ B)
    (q : B ⟶ Rep.trivial (ZMod 2) (Line 2 × S) (ZMod 2))
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (he : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    {v : B} (hm : B.ρ (Multiplicative.ofAdd 1,1) v ≠ v)
    (χ : cocycles₁ (Rep.trivial (ZMod 2) (Line 2 × S) (ZMod 2))) :
    χ ∈ LinearMap.range (mapCocycles q) ↔ χ (Multiplicative.ofAdd 1,1) = 0 := by
  refine ⟨?_, fun h => lift_character_of_double B i q hi hq he χ 0 (by rw [mul_zero,h])⟩
  rintro ⟨z, rfl⟩
  let g := generator S
  have gg : g * g = 1 := Prod.ext (by decide : (Multiplicative.ofAdd 1 : Line 2) *
    Multiplicative.ofAdd 1 = 1) (one_mul 1)
  have hz : z (g * g) = B.ρ g (z g) + z g := (mem_cocycles₁_iff _).mp z.2 g g
  rw [gg, cocycles₁_map_one z] at hz
  have ht : z g + z g = 0 := by
    rw [← two_smul k, show (2 : k) = 0 from by decide, zero_smul]
  have zfixed : B.ρ g (z g) = z g := add_right_cancel (hz.symm.trans ht.symm)
  change q.hom (z g) = 0
  by_contra hn
  let t : k := q.hom v / q.hom (z g)
  have hk : v - t • z g ∈ LinearMap.range i.hom.toLinearMap := by
    rw [he, LinearMap.mem_ker, map_sub, map_smul]
    change q.hom v - (q.hom v / q.hom (z g)) * q.hom (z g) = 0
    rw [div_mul_cancel₀ _ hn, sub_self]
  obtain ⟨w, hw⟩ := hk
  change i.hom w = v - t • z g at hw
  have wf : (lineKernel 2 S U).ρ g w = w := by
    funext y
    change w (y * 1) = w y
    rw [mul_one]
  apply hm
  apply sub_left_inj.mp (show B.ρ g v - t • z g = v - t • z g from ?_)
  calc
    _ = B.ρ g (v - t • z g) := by rw [map_sub, map_smul, zfixed]
    _ = _ := by rw [← hw, ← Rep.hom_comm_apply i, wf]

variable {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
variable [FiniteDimensional (ZMod 2) E]

theorem moving_extension_H1 {U : Type} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U]
    (B : Rep.{0} (ZMod 2) (Line 2 × Multiplicative E)) [FiniteDimensional (ZMod 2) B]
    (i : lineKernel 2 (Multiplicative E) U ⟶ B)
    (q : B ⟶ Rep.trivial (ZMod 2) (Line 2 × Multiplicative E) (ZMod 2))
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (he : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    {v : B} (hm : B.ρ (Multiplicative.ofAdd 1,1) v ≠ v) :
    finrank (ZMod 2) (H1 B) + 1 = finrank (ZMod 2) U + finrank (ZMod 2) E := by
  classical
  let S := Multiplicative E
  letI : Finite S := Module.finite_of_finite k (M := E)
  letI := Fintype.ofFinite S
  let C := Rep.trivial k (Line 2 × S) k
  let ev : cocycles₁ C →ₗ[k] k :=
    { toFun := fun z => z (generator S), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have ex : LinearMap.range (mapCocycles q) = LinearMap.ker ev :=
    Submodule.ext fun z => character_lifts_iff B i q hi hq he hm z
  have hs : Function.Surjective ev := by
    intro a
    let f := a • (LinearMap.fst k k E)
    exact ⟨elementaryCharacters.symm f, show a * 1 = a from mul_one _⟩
  have ed := ev.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, ← ex] at ed
  have total : finrank k (cocycles₁ C) = 1 + finrank k E := elementaryCharacters_finrank
  have hd := lineExtension_H1_range B i q hi hq he (fixed_finrank_eq_of_line_nontrivial B i q hi he hm)
  have er : finrank k (LinearMap.range (mapCocycles q)) = finrank k E := Nat.add_left_cancel (ed.trans total)
  rw [← er]
  exact hd

theorem moving_fixedLine_H1 (B : Rep.{0} (ZMod 2) (Line 2 × Multiplicative E))
    [FiniteDimensional (ZMod 2) B]
    (hcod : finrank (ZMod 2) (B ⧸ fixedLine B) = 1)
    (hzero : finrank (ZMod 2) (H1 (restrictRep (MonoidHom.inr (Line 2) (Multiplicative E))
      (fixedLineRep B))) = 0)
    {v : B} (hm : B.ρ (Multiplicative.ofAdd 1,1) v ≠ v) :
    finrank (ZMod 2) (H1 B) + 1 = finrank (ZMod 2) B.ρ.invariants + finrank (ZMod 2) E := by
  let W := fixedLineRep B
  let i := fixedLineIncl B
  haveI : FiniteDimensional k W := inferInstanceAs (FiniteDimensional k (fixedLine B))
  obtain ⟨q,hq,hex⟩ := exists_quotient_fixedLine_codim_one B hcod
  obtain ⟨j, hj⟩ := cofree_line_map_of_restricted_H1_zero W (fun r w => Subtype.ext (w.2 r)) hzero
  have hcom : LinearMap.range (j ≫ i).hom.toLinearMap = LinearMap.range i.hom.toLinearMap := by
    ext x
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨j.hom b,rfl⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨x,hx⟩ := hj.surjective w
      exact ⟨x,congrArg i.hom hx⟩
  have hd := moving_extension_H1 B (j ≫ i) q (Subtype.val_injective.comp hj.injective)
    hq (hcom.trans hex) hm
  rw [← (fixedLineComplement B).finrank_eq]
  exact hd

variable {P : Type} [Group P] [Finite P]

private theorem moving_coordinate_data [Nontrivial E] (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (T : MaximumElementaryAt 2 P) (e : (Line 2 × Multiplicative E) ≃* (P ⧸ frattini P))
    (hline : T.val.map (QuotientGroup.mk' (frattini P)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line 2) (Multiplicative E))).range)
    (hmove : ∃ x ∈ T.val, ∃ b : elementaryCenter (frattini P) 2, ¬ Commute x (b : P)) :
    finrank (ZMod 2) E = 1 ∧
      (finrank (ZMod 2) (H1 (frattiniCoefficients e)) = finrank (ZMod 2) (frattiniCoefficients e).ρ.invariants) ∧
      8 ≤ Nat.card (elementaryCenter (frattini P) 2) := by
  obtain ⟨x,hx,b,hm⟩ := hmove
  let B := frattiniCoefficients e
  let π := QuotientGroup.mk' (frattini P)
  obtain ⟨r, hr⟩ := hline ▸ Subgroup.mem_map_of_mem π hx
  change e (r,1) = π x at hr
  let v : B := Additive.ofMul b
  have hact : B.ρ (r,1) v ≠ v := by
    intro hf
    change quotientAction (frattini P) 2 (e (r,1)) b = b at hf
    rw [hr] at hf
    exact hm (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hf))
  have hr' : r = Multiplicative.ofAdd 1 := by
    have casesLine : ∀ s : Line 2, s = 1 ∨ s = Multiplicative.ofAdd 1 := by decide
    apply (casesLine r).resolve_left
    intro hr0
    apply hact
    rw [hr0, show ((1,1) : Line 2 × Multiplicative E) = 1 from rfl, map_one]
    rfl
  have hzero := LineComparison.complement_H1_zero_of_moves_of_socle_le e hP hSoc cap T.val T.property hline
    (fun hf => hm (Subgroup.mem_centralizer_iff.mp (hf b.property) x
      ((MannOdd.LineComparison.mem_preimageLine e x).2 ⟨r,hr.symm⟩)))
  obtain hfix | ⟨hcod,hco⟩ := FrattiniLineBounds.line_motion_or_bounds hSoc cap T e hline
  · exact False.elim (hact (hfix r v))
  haveI : Finite B := inferInstanceAs (Finite (relativeRepresentation (frattini P) 2))
  have hgen : B.ρ (Multiplicative.ofAdd 1,1) v ≠ v := hr' ▸ hact
  have hd := moving_fixedLine_H1 B hcod hzero hgen
  have hpos : 0 < finrank k E := Module.finrank_pos_iff.mpr inferInstance
  change finrank k (H1 B) ≤ finrank k B.ρ.invariants at hco
  change finrank k (H1 B) + 1 = finrank k B.ρ.invariants + finrank k E at hd
  have hdimE : finrank k E = 1 := by omega
  have heq : finrank k (H1 B) = finrank k B.ρ.invariants := by omega
  refine ⟨hdimE, heq, ?_⟩
  let S := Multiplicative E
  let W := fixedLineRep B
  let A := restrictRep (MonoidHom.inr (Line 2) S) W
  letI : Finite S := Module.finite_of_finite k (M := E)
  letI := Fintype.ofFinite S
  haveI : FiniteDimensional k W := inferInstanceAs (FiniteDimensional k (fixedLine B))
  haveI : FiniteDimensional k A := inferInstanceAs (FiniteDimensional k W)
  obtain ⟨j,hj⟩ := cofree_line_map_of_restricted_H1_zero W (fun r w => Subtype.ext (w.2 r)) hzero
  have hf := (LinearEquiv.ofBijective j.hom.toLinearMap hj).finrank_eq
  change finrank k (S → A.ρ.invariants) = finrank k (fixedLine B) at hf
  have hS : Fintype.card S = 2 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card E = 2
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hdimE, Nat.card_zmod, pow_one]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hS] at hf
  have hi : finrank k A.ρ.invariants = finrank k B.ρ.invariants := (fixedLineComplement B).finrank_eq
  rw [hi] at hf
  haveI : Nontrivial B := ⟨⟨_, _, hgen⟩⟩
  obtain ⟨u,hu⟩ := MannOdd.ElementaryQuotients.exists_nonzero_invariant
    ((hP.to_quotient (frattini P)).of_equiv e.symm) B (Module.finrank_pos_iff.mpr inferInstance)
  have upos : 0 < finrank k B.ρ.invariants := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨u, fun uz => hu (congrArg Subtype.val uz)⟩
  have dims := (fixedLine B).finrank_quotient_add_finrank
  change finrank k (B ⧸ fixedLine B) = 1 at hcod
  change finrank k (B ⧸ fixedLine B) + finrank k (fixedLine B) = finrank k B at dims
  change 2 * finrank k B.ρ.invariants = finrank k (fixedLine B) at hf
  have rank3 : 3 ≤ finrank k B := by omega
  change 8 ≤ Nat.card B
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) rank3

theorem moving_line_coordinates [Nontrivial E] (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (T : MaximumElementaryAt 2 P) (e : (Line 2 × Multiplicative E) ≃* (P ⧸ frattini P))
    (hline : T.val.map (QuotientGroup.mk' (frattini P)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line 2) (Multiplicative E))).range)
    (hmove : ∃ x ∈ T.val, ∃ b : elementaryCenter (frattini P) 2, ¬ Commute x (b : P)) :
    finrank (ZMod 2) E = 1 ∧
      finrank (ZMod 2) (H1 (frattiniCoefficients e)) = finrank (ZMod 2) (frattiniCoefficients e).ρ.invariants := by
  obtain ⟨hdim, heq, _⟩ := moving_coordinate_data hP hSoc cap T e hline hmove
  exact ⟨hdim, heq⟩

private theorem moving_group_data (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (T : MaximumElementaryAt 2 P)
    (hmove : ∃ x ∈ T.val, ∃ b : elementaryCenter (frattini P) 2, ¬ Commute x (b : P)) :
    Nat.card (P ⧸ frattini P) = 4 ∧ 8 ≤ Nat.card (elementaryCenter (frattini P) 2) := by
  let π := QuotientGroup.mk' (frattini P)
  let L := T.val.map π
  obtain ⟨x,hx,b,hm⟩ := hmove
  have hout : ¬ T.val ≤ frattini P := fun h => hm ((b.property.2.1 x (h hx)).symm)
  have hn : L ≠ ⊥ := by
    intro hb
    exact hout (by simpa only [π, QuotientGroup.ker_mk'] using! (Subgroup.map_eq_bot_iff T.val).1 hb)
  have ht : L ≠ ⊤ := by
    intro ht
    have hpre := Subgroup.comap_map_eq π T.val
    change L.comap π = T.val ⊔ π.ker at hpre
    rw [ht, Subgroup.comap_top, show π.ker = frattini P from QuotientGroup.ker_mk' _] at hpre
    have htop := frattini_nongenerating hpre.symm
    exact hm (T.property.1.2 x hx b.val (htop ▸ mem_top b.val))
  have hdiv := FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hSoc cap T.val T.property
  have hcard : Nat.card L = 2 := ((Nat.dvd_prime Nat.prime_two).1 hdiv).resolve_left
    ((Subgroup.one_lt_card_iff_ne_bot L).2 hn).ne'
  obtain ⟨E,hE,e,hline⟩ := LineCoordinates.exists_frattini_line_coordinates hP L hcard ht
  letI : Nontrivial E := hE
  obtain ⟨he, _, hB⟩ := moving_coordinate_data hP hSoc cap T e hline ⟨x,hx,b,hm⟩
  refine ⟨?_,hB⟩
  rw [← Nat.card_congr e.toEquiv, Nat.card_prod, show Nat.card (Line 2) = 2 from Nat.card_zmod 2,
    show Nat.card (Multiplicative E) = Nat.card E from rfl,
    Module.natCard_eq_pow_finrank (K := ZMod 2), he, Nat.card_zmod]
  decide

theorem frattini_quotient_card_four (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (T : MaximumElementaryAt 2 P)
    (hmove : ∃ x ∈ T.val, ∃ b : elementaryCenter (frattini P) 2, ¬ Commute x (b : P)) :
    Nat.card (P ⧸ frattini P) = 4 :=
  (moving_group_data hP hSoc cap T hmove).1

theorem eight_le_card_frattini_coefficients (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (T : MaximumElementaryAt 2 P)
    (hmove : ∃ x ∈ T.val, ∃ b : elementaryCenter (frattini P) 2, ¬ Commute x (b : P)) :
    8 ≤ Nat.card (elementaryCenter (frattini P) 2) :=
  (moving_group_data hP hSoc cap T hmove).2

end MannPeriodic.TwoMovingLine
end

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
namespace MannPeriodic.TwoMovingClosure
open Module groupCohomology Subgroup MannOdd.Restriction MannOdd.Transport
open MannOdd.RelativeCocycles MannOdd.Thompson MannPeriodic.TwoInvolutions
open MannPeriodic.TwoTransvectionRealization
variable {P : Type} [Group P] [Finite P]

private abbrev coeff (W : Subgroup P) [W.Normal] := relativeRepresentation W 2

private abbrev head := QuotientGroup.mk' (frattini P)

private abbrev socle (P : Type) [Group P] := elementaryCenter (frattini P) 2

private def asCoefficient (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    {v : P} (hv : v ∈ W) : coeff W :=
  Additive.ofMul ⟨v,hv,fun _ hy => hW.2 _ hv _ hy,hW.1 _ hv⟩

private def displacement (W : Subgroup P) [W.Normal] (g : P) :
    coeff W →ₗ[k] coeff W := (coeff W).ρ (QuotientGroup.mk' W g) - 1

omit [Finite P] in
private theorem displacement_zero_iff (W : Subgroup P) [W.Normal] (g : P) (v : coeff W) :
    displacement W g v = 0 ↔ Commute g (show elementaryCenter W 2 from v.toMul).val := by
  change (coeff W).ρ (QuotientGroup.mk' W g) v - v = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    exact mul_inv_eq_iff_eq_mul.mp (congrArg (fun a : coeff W => (show elementaryCenter W 2 from a.toMul).val) h)
  · intro hc
    apply Additive.toMul.injective
    exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr hc.eq)

omit [Finite P] in
private theorem agree_on_socle (W : Subgroup P) [W.Normal] {x y : P} (h : head x = head y)
    (v : coeff W) (hb : v.toMul.val ∈ socle P) :
    displacement W x v = displacement W y v := by
  have hxy : y⁻¹*x ∈ frattini P := (QuotientGroup.eq_one_iff _).mp (by
    change head (y⁻¹*x) = 1
    rw [map_mul,map_inv,h,inv_mul_cancel])
  have he := (displacement_zero_iff W (y⁻¹*x) v).mpr (hb.2.1 _ hxy).symm
  change (coeff W).ρ (QuotientGroup.mk' W (y⁻¹*x)) v - v = 0 at he
  have hfix := sub_eq_zero.mp he
  have eqp : y * (y⁻¹*x) = x := by group
  have ht : (coeff W).ρ (QuotientGroup.mk' W x) v = (coeff W).ρ (QuotientGroup.mk' W y) v := by
    rw [← eqp, map_mul, map_mul, mul_apply_eq_comp, hfix]
  change _ - v = _ - v
  rw [ht]

private theorem relIndex_eq_of_card_eq (T E W : Subgroup P) (hte : T ≤ E) (htw : T ≤ W)
    (hc : Nat.card E = Nat.card W) : T.relIndex W = T.relIndex E := by
  have he := (T.subgroupOf E).index_mul_card
  have hw := (T.subgroupOf W).index_mul_card
  rw [Nat.card_congr (subgroupOfEquivOfLe hte).toEquiv] at he
  rw [Nat.card_congr (subgroupOfEquivOfLe htw).toEquiv] at hw
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := T)) (hw.trans (hc.symm.trans he.symm))

theorem inside_eq_replacement (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (W : Subgroup P) (hunique : ∀ F ∈ MaximumElementaryAt 2 P, F ≤ frattini P → F = W)
    (hcard : Nat.card (P ⧸ frattini P) ≤ 4) (hmove : ¬ socle P ≤ center P)
    {x : P} (hx : x^2 = 1) (hxF : x ∉ frattini P)
    {b : socle P} (hxb : ¬ Commute x (b : P))
    {E : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P) (hout : ¬ E ≤ frattini P) :
    socle P ⊔ (E ⊓ frattini P) = W := by
  have hmiss : ¬ socle P ≤ E := by
    intro hin
    obtain ⟨y,hy,hyF⟩ := not_le_iff_exists_mem_notMem.mp hout
    have he := same_head_of_moving_socle hcard hmove (hE.1.1 _ hy) hx hyF hxF
    have hm : QuotientGroup.mk' (frattini P) (y⁻¹*x) = 1 := by
      rw [map_mul,map_inv,← he,inv_mul_cancel]
    have hf := (QuotientGroup.eq_one_iff _).mp hm
    have hc₁ : Commute y (b:P) := hE.1.2 _ hy _ (hin b.property)
    have hc₂ := (b.property.2.1 _ hf).symm
    exact hxb (by simpa only [mul_inv_cancel_left] using! hc₁.mul_left hc₂)
  have hsize := Nat.le_of_dvd (by decide : 0 < 2)
    (FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hSoc cap E hE)
  exact hunique _ (MannTwo.MovingMaximum.inside_replacement _ _ hE hsize (fun _ => hmiss))
    (sup_le (elementaryCenter_le _ _) inf_le_right)

private theorem outside_trace_index (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    {E : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P) (hout : ¬ E ≤ frattini P) :
    (E ⊓ frattini P).relIndex E = 2 := by
  let π := QuotientGroup.mk' (frattini P)
  have hker : π.ker = frattini P := QuotientGroup.ker_mk' _
  have hne : E.map π ≠ ⊥ := fun hh => hout (((Subgroup.map_eq_bot_iff E).mp hh).trans hker.le)
  rw [inf_relIndex_left,← hker,relIndex_ker]
  exact ((Nat.dvd_prime Nat.prime_two).mp
    (FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hSoc cap E hE)).resolve_left
    (fun h => hne ((E.map π).eq_bot_of_card_eq h))

omit [Finite P] in
private theorem rank_one_on_kernel (W : Subgroup P) [W.Normal]
    (T : Subgroup P) (hi : T.relIndex W = 2)
    (x : P) (hcomm : ∀ a ∈ T, Commute x a) (w : coeff W) (hmove : displacement W x w ≠ 0) :
    ∀ v : coeff W, displacement W x v ∈ Submodule.span k {displacement W x w} := by
  let z := displacement W x w
  let D := Submodule.span k ({z} : Set (coeff W))
  have hwT : w.toMul.val ∉ T := fun hh => hmove ((displacement_zero_iff W x w).mpr (hcomm _ hh))
  intro v
  by_cases hv : v.toMul.val ∈ T
  · rw [(displacement_zero_iff W x v).mpr (hcomm _ hv)]
    exact D.zero_mem
  let a : W := ⟨v.toMul.val,v.toMul.property.1⟩
  let b : W := ⟨w.toMul.val,w.toMul.property.1⟩
  have hab : a*b ∈ T.subgroupOf W :=
    (mul_mem_iff_of_index_two hi).mpr ⟨fun h => (hv h).elim,fun h => (hwT h).elim⟩
  have he := (displacement_zero_iff W x (v+w)).mpr (hcomm _ hab)
  rw [map_add] at he
  rw [eq_neg_of_add_eq_zero_left he]
  exact D.neg_mem (Submodule.subset_span (Set.mem_singleton _))

private def embeddedSpace (W : Subgroup P) [W.Normal] (S : Submodule k (coeff W)) : Subgroup P :=
  (AddSubgroup.toSubgroup S.toAddSubgroup).map (elementaryCenter W 2).subtype

omit [Finite P] in
private theorem mem_embeddedSpace (W : Subgroup P) [W.Normal] (S : Submodule k (coeff W)) (v : coeff W) :
    v.toMul.val ∈ embeddedSpace W S ↔ v ∈ S := by
  constructor
  · rintro ⟨a,ha,he⟩
    have h : a = v.toMul := Subtype.ext he
    rw [h] at ha
    exact ha
  · intro h
    exact ⟨v.toMul,h,rfl⟩

omit [Finite P] in
private theorem transfer_displacement (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    (F : Subgroup P) (hF : IsElementaryAt 2 F) (x y : P) (hy : y ∈ F)
    (hbW : socle P ≤ W) (eqhead : head y = head x)
    (hFrep : socle P ⊔ (F ⊓ frattini P) = W) (z : coeff W)
    (hline : ∀ v : coeff W, displacement W x v ∈ Submodule.span k {z}) (v : coeff W) :
    displacement W y v ∈ Submodule.span k {z} := by
  let D := Submodule.span k ({z} : Set (coeff W))
  let S := D.comap (displacement W y)
  have hs : W ≤ embeddedSpace W S := by
    apply hFrep.ge.trans
    apply sup_le
    · intro a ha
      let a' := asCoefficient W hW (hbW ha)
      apply (mem_embeddedSpace W S a').mpr
      change displacement W y a' ∈ D
      rw [agree_on_socle W eqhead a' ha]
      exact hline a'
    · intro a ha
      have haW : a ∈ W := (show F ⊓ frattini P ≤ W from hFrep ▸ le_sup_right) ha
      let a' := asCoefficient W hW haW
      apply (mem_embeddedSpace W S a').mpr
      change displacement W y a' ∈ D
      rw [(displacement_zero_iff W y a').mpr (hF.2 _ hy _ ha.1)]
      exact D.zero_mem
  exact (mem_embeddedSpace W S v).mp (hs v.toMul.property.1)

set_option maxHeartbeats 6000000 in

theorem common_displacement_line (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P)
    (hunique : ∀ F ∈ MaximumElementaryAt 2 P, F ≤ frattini P → F = W)
    (T : MaximumElementaryAt 2 P) (hmoving : ∃ x ∈ T.val, ∃ b : socle P, ¬ Commute x (b : P)) :
    ∃ z : coeff W, z ≠ 0 ∧ ∀ F ∈ MaximumElementaryAt 2 P, ∀ y ∈ F, y ∉ frattini P →
      ∀ v, displacement W y v ∈ Submodule.span k {z} := by
  have hcard := (TwoMovingLine.frattini_quotient_card_four hP hSoc cap T hmoving).le
  obtain ⟨x,hx,b,hxb⟩ := hmoving
  have hxF : x ∉ frattini P := fun hh => hxb ((b.property.2.1 x hh).symm)
  have hmove : ¬ socle P ≤ center P := fun h => hxb (mem_center_iff.mp (h b.property) x)
  have htout : ¬ T.val ≤ frattini P := fun h => hxF (h hx)
  have hT := inside_eq_replacement hP hSoc cap W hunique hcard hmove (T.property.1.1 _ hx) hxF hxb T.property htout
  have hbW : socle P ≤ W := hT ▸ le_sup_left
  let w := asCoefficient W hW.1 (hbW b.property)
  let z := displacement W x w
  have hz : z ≠ 0 := fun hh => hxb ((displacement_zero_iff W x w).mp hh)
  have htW : T.val ⊓ frattini P ≤ W := hT ▸ le_sup_right
  have hidx := (relIndex_eq_of_card_eq _ _ _ inf_le_left htW
    (le_antisymm (hW.2 _ T.property.1) (T.property.2 _ hW.1))).trans (outside_trace_index hP hSoc cap T.property htout)
  have hline := rank_one_on_kernel W (T.val ⊓ frattini P) hidx x
    (fun _ ha => T.property.1.2 _ hx _ ha.1) w hz
  refine ⟨z,hz,?_⟩
  intro F hF y hy hyF v
  have eqhead := same_head_of_moving_socle hcard hmove (hF.1.1 _ hy) (T.property.1.1 _ hx) hyF hxF
  have hFrep := inside_eq_replacement hP hSoc cap W hunique hcard hmove (T.property.1.1 _ hx) hxF hxb hF
    (fun h => hyF (h hy))
  exact transfer_displacement W hW.1 F hF.1 x y hy hbW eqhead hFrep z hline v

private def pointStabilizer {Q : Type} [Group Q] (A : Rep k Q) (v : A) : Subgroup Q where
  carrier := {g | A.ρ g v = v}
  one_mem' := by change A.ρ 1 v = v; rw [map_one,one_apply_eq_self]
  mul_mem' := by
    intro g h hg hh
    change A.ρ (g*h) v = v
    rw [map_mul,mul_apply_eq_comp,(show A.ρ h v = v from hh)]
    exact hg
  inv_mem' := by
    intro g hg
    change A.ρ g⁻¹ v = v
    have he := congrArg (A.ρ g⁻¹) (show A.ρ g v = v from hg)
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at he
    exact he.symm

theorem faithful_of_one_transvection {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup 2 Q)
    (A : Rep k Q) [FiniteDimensional k A]
    (bound : finrank k (H1 A) ≤ finrank k A.ρ.invariants)
    (g : Q) (hg : orderOf g = 2) (moves : A.ρ g ≠ 1) (w : A) (hw : w ≠ 0)
    (motion : ∀ v, A.ρ g v - v ∈ Submodule.span k {w}) (large : 3 ≤ finrank k A) :
    Function.Injective A.ρ := by
  by_contra hn
  have hk : A.ρ.ker ≠ ⊥ := fun hb => hn (A.ρ.ker_eq_bot_iff.mp hb)
  obtain ⟨c,hc,hz,ho⟩ := MannOdd.UniqueMaximum.exists_central_prime_order 2 hQ A.ρ.ker hk
  let D := zpowers g
  let C := zpowers c
  have hCker : C ≤ A.ρ.ker := zpowers_le.mpr hc
  have hgc : g ∉ C := fun h => moves (hCker h)
  have hDcard : Nat.card D = 2 := (Nat.card_zpowers g).trans hg
  let R := restrictRep D.subtype A
  letI : Fintype D := Fintype.ofFinite D
  letI : FiniteDimensional k R := inferInstanceAs (FiniteDimensional k A)
  have hH := MannOdd.LocalCocycles.independent_line_H1_zero hQ A bound C
    ((Nat.card_zpowers c).trans ho) (zpowers_le.mpr hz) (fun _ h => hCker h) g hg hgc
  obtain ⟨j,hj⟩ := MannOdd.LineLifting.cofree_of_H1_zero (hQ.to_subgroup D) R hH
  have he := (LinearEquiv.ofBijective j.hom.toLinearMap hj).finrank_eq
  change finrank k A = finrank k (D → R.ρ.invariants) at he
  have hD : Fintype.card D = 2 := (Nat.card_eq_fintype_card.symm).trans hDcard
  simp only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,hD] at he
  let δ := A.ρ g - 1
  have hfix : R.ρ.invariants = LinearMap.ker δ := by
    ext v
    change (∀ h : D, A.ρ h.val v = v) ↔ A.ρ g v - v = 0
    constructor
    · intro hh; exact sub_eq_zero.mpr (hh ⟨g,mem_zpowers g⟩)
    · intro hh
      have hd : D ≤ pointStabilizer A v := zpowers_le.mpr (sub_eq_zero.mp hh)
      exact fun h => hd h.property
  have hl : LinearMap.range δ ≤ Submodule.span k {w} := by
    rintro _ ⟨v,rfl⟩; exact motion v
  have hr := Submodule.finrank_mono hl
  rw [finrank_span_singleton hw] at hr
  rw [hfix] at he
  have hn {n r d : ℕ} (h3 : 3 ≤ n) (hr : r ≤ 1) (h : r+d=n) (heq : n=2*d) : False := by omega
  exact hn (n := finrank k A) (r := finrank k (LinearMap.range δ)) (d := finrank k (LinearMap.ker δ))
    large hr δ.finrank_range_add_finrank_ker he

theorem characteristic_outside_of_moving (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (T : MaximumElementaryAt 2 P) (hmoving : ∃ x ∈ T.val, ∃ b : socle P, ¬ Commute x (b : P))
    (inside : ∀ E ∈ MaximumElementaryAt 2 P, E ≤ frattini P →
      ∀ F ∈ MaximumElementaryAt 2 P, F ≤ frattini P → E = F)
    {E : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P) (hout : ¬ E ≤ frattini P) :
    E.Characteristic := by
  let W := socle P ⊔ (T.val ⊓ frattini P)
  have hbW : socle P ≤ W := le_sup_left
  have hw : W ≤ frattini P := sup_le (elementaryCenter_le _ _) inf_le_right
  have hsize := Nat.le_of_dvd (by decide : 0 < 2)
    (FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hSoc cap T.val T.property)
  obtain ⟨x,hx,b,hxb⟩ := hmoving
  have hxF : x ∉ frattini P := fun hh => hxb ((b.property.2.1 x hh).symm)
  have hmove : ¬ socle P ≤ center P := fun h => hxb (mem_center_iff.mp (h b.property) x)
  have hmiss : ¬ socle P ≤ T.val := fun h => hxb (T.property.1.2 _ hx _ (h b.property))
  have hW : W ∈ MaximumElementaryAt 2 P :=
    MannTwo.MovingMaximum.inside_replacement _ _ T.property hsize (fun _ => hmiss)
  have unique (F : Subgroup P) (hf : F ∈ MaximumElementaryAt 2 P) (hfΦ : F ≤ frattini P) :
      F = W := inside F hf hfΦ W hW hw
  letI : W.Characteristic := Subgroup.characteristic_iff_map_eq.mpr fun α =>
    unique _ (maximum_map α hW) ((Subgroup.map_mono hw).trans
      (Subgroup.characteristic_iff_map_eq.mp (inferInstance : (frattini P).Characteristic) α).le)
  have hmoving' : ∃ x ∈ T.val, ∃ b : socle P, ¬ Commute x (b : P) := ⟨x,hx,b,hxb⟩
  have hcard := (TwoMovingLine.frattini_quotient_card_four hP hSoc cap T hmoving').le
  have hB := TwoMovingLine.eight_le_card_frattini_coefficients hP hSoc cap T hmoving'
  obtain ⟨z,hz,line⟩ := common_displacement_line hP hSoc cap W hW unique T hmoving'
  let A := coeff W
  let q := QuotientGroup.mk' W
  have hxq : orderOf (q x) = 2 := orderOf_eq_prime (by rw [← map_pow,T.property.1.1 _ hx,map_one])
    (fun he => hxF (hw ((QuotientGroup.eq_one_iff x).mp he)))
  let b' := asCoefficient W hW.1 (hbW b.property)
  have hact : A.ρ (q x) ≠ 1 := by
    intro he
    apply hxb
    apply (displacement_zero_iff W x b').mp
    change A.ρ (q x) b' - b' = 0
    rw [he,one_apply_eq_self,sub_self]
  have dims := RankDropGeometry.card_coefficient W hW.1
  have ht : 3 ≤ finrank k A := by
    have h8 := hB.trans (Subgroup.card_le_of_le hbW)
    rw [dims] at h8
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 2^3 ≤ _ from h8)
  have faith := faithful_of_one_transvection (hP.to_quotient W) A
    (EqualCohomology.relative_h1_le cap W ⟨W,hW⟩ le_rfl) (q x) hxq hact z hz
    (line T.val T.property x hx hxF) ht
  have hc : centralizer (W : Set P) ≤ W := by
    intro t htc
    apply (QuotientGroup.eq_one_iff t).mp
    apply faith
    rw [map_one]
    apply LinearMap.ext
    intro v
    apply sub_eq_zero.mp
    exact (displacement_zero_iff W t v).mpr (Subgroup.mem_centralizer_iff.mp htc _ v.toMul.property.1).symm
  exact characteristic_outside_maximum hP cap W hW hw unique hcard hmove hbW hB hc z hz line hE hout

omit [Finite P] in

theorem norm_rank_le_one (W : Subgroup P) [W.Normal] (T : Subgroup P) (hi : T.relIndex W = 2)
    (x : P) (hcomm : ∀ a ∈ T, Commute x a) (ho : orderOf (QuotientGroup.mk' W x) = 2) :
    finrank k (LinearMap.range (MannOdd.Restriction.cyclicNorm (coeff W) (QuotientGroup.mk' W x))) ≤ 1 := by
  classical
  have eq : MannOdd.Restriction.cyclicNorm (coeff W) (QuotientGroup.mk' W x) = displacement W x := by
    ext v
    simp only [MannOdd.Restriction.cyclicNorm, ho, MannOdd.Restriction.normSum, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_zero, map_one, pow_one, LinearMap.add_apply, one_apply_eq_self]
    change v + (coeff W).ρ _ v = (coeff W).ρ _ v - v
    have h0 : v+v=0 := by rw [← two_smul k, show (2:k)=0 by decide, zero_smul]
    rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_left h0).symm, add_comm]
  rw [eq]
  by_cases hz : ∀ w : coeff W, displacement W x w = 0
  · have hzero : displacement W x = 0 := LinearMap.ext hz
    rw [hzero, LinearMap.range_zero, finrank_bot]
    decide
  · obtain ⟨w,hw⟩ := not_forall.mp hz
    have hle : LinearMap.range (displacement W x) ≤ Submodule.span k {displacement W x w} := by
      rintro _ ⟨v,rfl⟩
      exact rank_one_on_kernel W T hi x hcomm w hw v
    exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hw)

end MannPeriodic.TwoMovingClosure
end

namespace MannTwo.MixedTrace
open MannTwo.TraceGeometry MannPeriodic MannOdd MannOdd.Transport
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

private theorem sup_inf_of_commuting (K V X : Subgroup G)
    (hV : V ≤ X) (hc : ∀ k ∈ K, ∀ v ∈ V, Commute k v) :
    (K ⊔ V) ⊓ X = (K ⊓ X) ⊔ V := by
  apply le_antisymm
  · rintro x ⟨hx, hxX⟩
    change x ∈ ((K ⊔ V : Subgroup G) : Set G) at hx
    rw [StrictTransport.coe_sup_of_commuting K V hc] at hx
    obtain ⟨k, hk, v, hv, rfl⟩ := hx
    have hkX : k ∈ X := by
      simpa only [mul_inv_cancel_right] using! X.mul_mem hxX (X.inv_mem (hV hv))
    exact ((K ⊓ X) ⊔ V).mul_mem (mem_sup_left (show k ∈ K ⊓ X from ⟨hk, hkX⟩))
      (mem_sup_right hv)
  · exact le_inf (sup_le_sup_right inf_le_left _) (sup_le inf_le_right hV)

private def clip (moving : Bool) (X H : Subgroup G) : Subgroup G :=
  if moving then H ⊓ X else H

private theorem clip_sup (moving : Bool) (K V X : Subgroup G)
    (hV : V ≤ X) (hc : ∀ k ∈ K, ∀ v ∈ V, Commute k v) :
    clip moving X (K ⊔ V) = clip moving X K ⊔ V := by
  cases moving with
  | false => rfl
  | true => exact sup_inf_of_commuting K V X hV hc

universe u v
variable {ι : Type u} (C : MannPeriodic.Cycle.{u,v} ι)

abbrev PhaseSubgroups := ∀ i, Subgroup (C.Phase i)

def advance (moving : ι → Bool) (D : PhaseSubgroups C) (E : PhaseSubgroups C) :
    PhaseSubgroups C := fun i =>
  D i ⊔ (clip (moving i) (frattini (C.Phase (C.prev i))) (E (C.prev i))).map (C.edge i)

def innerImages (V : PhaseSubgroups C) : ℕ → PhaseSubgroups C
  | 0 => V
  | n + 1 => fun i => (innerImages V n (C.prev i)).map (C.edge i)

private theorem innerImages_le_frattini {p : ℕ} [Fact p.Prime]
    (hP : ∀ i, IsPGroup p (C.Phase i)) (V : PhaseSubgroups C)
    (hV : ∀ i, V i ≤ frattini (C.Phase i)) (n : ℕ) (i : ι) :
    innerImages C V n i ≤ frattini (C.Phase i) := by
  induction n generalizing i with
  | zero => exact hV i
  | succ n ih =>
    exact (map_mono (f := C.edge i) (ih (C.prev i))).trans
      (map_frattini_le (hP (C.prev i)) (hP i) (C.edge i))

private theorem innerImages_le_fold_range (V : PhaseSubgroups C) (n : ℕ) (i : ι) :
    innerImages C V n i ≤ ((C.fold ^ n).range).map (C.eval i) := by
  classical
  induction n generalizing i with
  | zero =>
    intro x _
    let y := Function.update (1 : ∀ j, C.Phase j) i x
    exact ⟨y, ⟨y, rfl⟩, Function.update_self i x _⟩
  | succ n ih =>
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨y, rfl⟩, he⟩ := ih (C.prev i) hx
    refine ⟨_, ⟨y, rfl⟩, ?_⟩
    rw [pow_succ']
    exact congrArg (C.edge i) he

theorem innerImages_eq_bot (V : PhaseSubgroups C) {n : ℕ}
    (hn : ∀ y, (C.fold ^ n) y = 1) (i : ι) : innerImages C V n i = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨_, ⟨y, rfl⟩, he⟩ := innerImages_le_fold_range C V n i hx
  erw [hn y, map_one] at he
  exact he.symm

variable (moving : ι → Bool) (D : PhaseSubgroups C)

private theorem advance_elementary {p : ℕ}
    (preserve : ∀ i (E : Subgroup (C.Phase (C.prev i))),
      E ∈ MaximumElementaryAt p (C.Phase (C.prev i)) →
      D i ⊔ (clip (moving i) (frattini (C.Phase (C.prev i))) E).map (C.edge i) ∈
        MaximumElementaryAt p (C.Phase i))
    (E : PhaseSubgroups C) (hE : ∀ i, E i ∈ MaximumElementaryAt p (C.Phase i))
    (n : ℕ) (i : ι) : (advance C moving D)^[n] E i ∈ MaximumElementaryAt p (C.Phase i) := by
  induction n generalizing i with
  | zero => exact hE _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact preserve i _ (ih (C.prev i))

theorem common_factor_iterate {p : ℕ} [Fact p.Prime] (hP : ∀ i, IsPGroup p (C.Phase i))
    (preserve : ∀ i (E : Subgroup (C.Phase (C.prev i))),
      E ∈ MaximumElementaryAt p (C.Phase (C.prev i)) →
      D i ⊔ (if moving i then E ⊓ frattini (C.Phase (C.prev i)) else E).map (C.edge i) ∈
        MaximumElementaryAt p (C.Phase i))
    (E K V : PhaseSubgroups C) (hE : ∀ i, E i ∈ MaximumElementaryAt p (C.Phase i))
    (hV : ∀ i, V i ≤ frattini (C.Phase i)) (hgen : ∀ i, E i = K i ⊔ V i)
    (n : ℕ) (i : ι) :
    (advance C moving D)^[n] E i = (advance C moving D)^[n] K i ⊔ innerImages C V n i := by
  induction n generalizing i with
  | zero => exact hgen i
  | succ n ih =>
    let j := C.prev i
    let A := (advance C moving D)^[n] K j
    let B := innerImages C V n j
    have he := (advance_elementary C moving D preserve E hE n j).1.2
    rw [ih j] at he
    have hc : ∀ a ∈ A, ∀ b ∈ B, Commute a b := fun a ha b hb =>
      he a (mem_sup_left ha) b (mem_sup_right hb)
    have hB := innerImages_le_frattini C hP V hV n j
    simp only [Function.iterate_succ_apply']
    change D i ⊔ (clip (moving i) _ ((advance C moving D)^[n] E j)).map _ =
      (D i ⊔ (clip (moving i) _ A).map _) ⊔ B.map (C.edge i)
    rw [ih j, clip_sup _ A B _ hB hc, Subgroup.map_sup, sup_assoc]

theorem collapse_at_nilpotent_power {p : ℕ} [Fact p.Prime] (hP : ∀ i, IsPGroup p (C.Phase i))
    (preserve : ∀ i (E : Subgroup (C.Phase (C.prev i))),
      E ∈ MaximumElementaryAt p (C.Phase (C.prev i)) →
      D i ⊔ (if moving i then E ⊓ frattini (C.Phase (C.prev i)) else E).map (C.edge i) ∈
        MaximumElementaryAt p (C.Phase i))
    (E F K : PhaseSubgroups C)
    (hE : ∀ i, E i ∈ MaximumElementaryAt p (C.Phase i))
    (hF : ∀ i, F i ∈ MaximumElementaryAt p (C.Phase i))
    (hgenE : ∀ i, K i ⊔ (E i ⊓ frattini (C.Phase i)) = E i)
    (hgenF : ∀ i, K i ⊔ (F i ⊓ frattini (C.Phase i)) = F i)
    {n : ℕ} (hn : ∀ y, (C.fold ^ n) y = 1) :
    (advance C moving D)^[n] E = (advance C moving D)^[n] F := by
  funext i
  have left := common_factor_iterate C moving D hP preserve E K
    (fun j => E j ⊓ frattini (C.Phase j)) hE (fun _ => inf_le_right) (fun j => (hgenE j).symm) n i
  have right := common_factor_iterate C moving D hP preserve F K
    (fun j => F j ⊓ frattini (C.Phase j)) hF (fun _ => inf_le_right) (fun j => (hgenF j).symm) n i
  rw [innerImages_eq_bot C _ hn, sup_bot_eq] at left right
  exact left.trans right.symm

theorem exists_nilpotent_power [Finite ι] (hstable : ∀ i, C.stablePhase i = ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∀ y, (C.fold ^ n) y = 1 := by
  obtain ⟨n, hn, hid, _⟩ := C.exists_coordinate_retract_power
  refine ⟨n, hn, fun y => funext fun i => ?_⟩
  have hy : (C.fold ^ n) y i ∈ C.stablePhase i := by
    refine ⟨(C.fold ^ n) y, ?_, rfl⟩
    rw [eventualImage_eq C.fold n hn hid]
    exact ⟨y, rfl⟩
  rwa [hstable i] at hy

private theorem join_trace_of_split {E K V X : Subgroup G}
    (hsum : E = K ⊔ V) (hV : V ≤ X) : K ⊔ (E ⊓ X) = E := by
  have hKE : K ≤ E := le_sup_left.trans hsum.ge
  have hVE : V ≤ E := le_sup_right.trans hsum.ge
  exact le_antisymm (sup_le hKE inf_le_left) (hsum.le.trans (sup_le_sup_left (le_inf hVE hV) K))

theorem trace_constant_at_phase [Finite ι] {p : ℕ} [Fact p.Prime]
    (I : PhaseSubgroups C)
    (hP : ∀ i, IsPGroup p (C.Phase i))
    (preserve : ∀ i (E : Subgroup (C.Phase (C.prev i))),
      E ∈ MaximumElementaryAt p (C.Phase (C.prev i)) →
      D i ⊔ (if moving i then E ⊓ frattini (C.Phase (C.prev i)) else E).map (C.edge i) ∈
        MaximumElementaryAt p (C.Phase i))
    (reflects : ∀ i (E F K : Subgroup (C.Phase (C.prev i))),
      E ∈ MaximumElementaryAt p (C.Phase (C.prev i)) →
      F ∈ MaximumElementaryAt p (C.Phase (C.prev i)) →
      K ⊔ (E ⊓ frattini (C.Phase (C.prev i))) = E →
      K ⊔ (F ⊓ frattini (C.Phase (C.prev i))) = F →
      (D i ⊔ (if moving i then E ⊓ frattini (C.Phase (C.prev i)) else E).map (C.edge i)) ⊓ I i =
        (D i ⊔ (if moving i then F ⊓ frattini (C.Phase (C.prev i)) else F).map (C.edge i)) ⊓ I i →
        E ⊓ I (C.prev i) = F ⊓ I (C.prev i))
    (hstable : ∀ i, C.stablePhase i = ⊥)
    (j : ι) {A B K₀ : Subgroup (C.Phase j)}
    (hA : A ∈ MaximumElementaryAt p (C.Phase j)) (hB : B ∈ MaximumElementaryAt p (C.Phase j))
    (hgA : K₀ ⊔ (A ⊓ frattini (C.Phase j)) = A)
    (hgB : K₀ ⊔ (B ⊓ frattini (C.Phase j)) = B) : A ⊓ I j = B ⊓ I j := by
  classical
  let base (i : ι) := (Thompson.maximum_nonempty (G := C.Phase i) p).choose
  have hbase (i : ι) : base i ∈ MaximumElementaryAt p (C.Phase i) :=
    (Thompson.maximum_nonempty (G := C.Phase i) p).choose_spec
  let E := Function.update base j A
  let F := Function.update base j B
  let K := Function.update base j K₀
  have hE (i : ι) : E i ∈ MaximumElementaryAt p (C.Phase i) := by
    by_cases hij : i = j
    · subst i; simpa [E] using! hA
    · simpa [E, Function.update_of_ne hij] using! hbase i
  have hF (i : ι) : F i ∈ MaximumElementaryAt p (C.Phase i) := by
    by_cases hij : i = j
    · subst i; simpa [F] using! hB
    · simpa [F, Function.update_of_ne hij] using! hbase i
  have hgenE (i : ι) : K i ⊔ (E i ⊓ frattini (C.Phase i)) = E i := by
    by_cases hij : i = j
    · subst i; simpa [K, E] using! hgA
    · simp [K, E, Function.update_of_ne hij]
  have hgenF (i : ι) : K i ⊔ (F i ⊓ frattini (C.Phase i)) = F i := by
    by_cases hij : i = j
    · subst i; simpa [K, F] using! hgB
    · simp [K, F, Function.update_of_ne hij]
  let step := advance C moving D
  have transported (T : PhaseSubgroups C)
      (hT : ∀ i, T i ∈ MaximumElementaryAt p (C.Phase i))
      (hg : ∀ i, K i ⊔ (T i ⊓ frattini (C.Phase i)) = T i)
      (n : ℕ) (i : ι) :
      (step^[n] K i) ⊔ ((step^[n] T i) ⊓ frattini (C.Phase i)) = step^[n] T i := by
    let V (k : ι) := T k ⊓ frattini (C.Phase k)
    exact join_trace_of_split
      (common_factor_iterate C moving D hP preserve T K V hT (fun _ => inf_le_right)
        (fun k => (hg k).symm) n i)
      (innerImages_le_frattini C hP V (fun _ => inf_le_right) n i)
  have recover (n : ℕ) :
      (∀ i, step^[n] E i ⊓ I i = step^[n] F i ⊓ I i) → ∀ i, E i ⊓ I i = F i ⊓ I i := by
    induction n with
    | zero => exact id
    | succ n ih =>
      intro he
      apply ih
      intro i
      obtain ⟨l, rfl⟩ := C.prev.surjective i
      have hl := he l
      simp only [Function.iterate_succ_apply'] at hl
      exact reflects l _ _ _
        (advance_elementary C moving D preserve E hE n (C.prev l))
        (advance_elementary C moving D preserve F hF n (C.prev l))
        (transported E hE hgenE n (C.prev l)) (transported F hF hgenF n (C.prev l)) hl
  obtain ⟨n, _, hn⟩ := exists_nilpotent_power C hstable
  have heq := collapse_at_nilpotent_power C moving D hP preserve E F K hE hF hgenE hgenF hn
  have hin := recover n (fun i => congrArg (fun S => S ⊓ I i) (congrFun heq i)) j
  simpa [E,F] using! hin

theorem uniqueness_at_phase [Finite ι] {p : ℕ} [Fact p.Prime]
    (hP : ∀ i, IsPGroup p (C.Phase i))
    (preserve : ∀ i (E : Subgroup (C.Phase (C.prev i))),
      E ∈ MaximumElementaryAt p (C.Phase (C.prev i)) →
      D i ⊔ (if moving i then E ⊓ frattini (C.Phase (C.prev i)) else E).map (C.edge i) ∈
        MaximumElementaryAt p (C.Phase i))
    (reflects : ∀ i (E F K : Subgroup (C.Phase (C.prev i))),
      E ∈ MaximumElementaryAt p (C.Phase (C.prev i)) →
      F ∈ MaximumElementaryAt p (C.Phase (C.prev i)) →
      K ⊔ (E ⊓ frattini (C.Phase (C.prev i))) = E →
      K ⊔ (F ⊓ frattini (C.Phase (C.prev i))) = F →
      D i ⊔ (if moving i then E ⊓ frattini (C.Phase (C.prev i)) else E).map (C.edge i) =
        D i ⊔ (if moving i then F ⊓ frattini (C.Phase (C.prev i)) else F).map (C.edge i) → E = F)
    (hstable : ∀ i, C.stablePhase i = ⊥)
    (j : ι) {A B K₀ : Subgroup (C.Phase j)}
    (hA : A ∈ MaximumElementaryAt p (C.Phase j)) (hB : B ∈ MaximumElementaryAt p (C.Phase j))
    (hgA : K₀ ⊔ (A ⊓ frattini (C.Phase j)) = A)
    (hgB : K₀ ⊔ (B ⊓ frattini (C.Phase j)) = B) : A = B := by
  have localTrace := fun i (E F K : Subgroup (C.Phase (C.prev i))) hE hF hgE hgF =>
    reflects i E F K hE hF hgE hgF
  have result := trace_constant_at_phase C moving D (fun _ => ⊤) hP preserve (by
    intro i E F K hE hF hgE hgF he
    simp only [inf_top_eq] at he ⊢
    exact localTrace i E F K hE hF hgE hgF he) hstable j hA hB hgA hgB
  simpa only [inf_top_eq] using! result

end MannTwo.MixedTrace

namespace MannPeriodic.TwoFixedLineCycle
open Subgroup MannOdd MannOdd.RelativeCocycles MannOdd.Transport MannPeriodic.TwoFixedLine
open MannTwo.MixedTrace MannTwo.TraceGeometry
universe u
variable {ι : Type u} (C : Cycle.{u,0} ι)

private abbrev Fam (i : ι) := MaximumElementaryAt 2 (C.Phase i)

private theorem map_frattini_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (frattini G).map e.toMonoidHom = frattini H := by
  refine le_antisymm (map_le_iff_le_comap.mpr (frattini_le_comap_frattini_of_surjective e.surjective)) ?_
  intro x hx
  exact ⟨e.symm x,frattini_le_comap_frattini_of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective hx,e.apply_symm_apply x⟩

private theorem ordinary_trace [Finite ι] (D : PhaseSubgroups C)
    (σ : ∀ i, Fam C (C.prev i) → Fam C i)
    (law : ∀ i E, (σ i E).val = D i ⊔ E.val.map (C.edge i))
    (reflects : ∀ i E F, (σ i E).val ⊓ frattini (C.Phase i) = (σ i F).val ⊓ frattini (C.Phase i) →
      E.val ⊓ frattini (C.Phase (C.prev i)) = F.val ⊓ frattini (C.Phase (C.prev i)))
    (zero : ∀ i, C.stablePhase i = ⊥) (j : ι) (A B : Fam C j) :
    A.val ⊓ frattini (C.Phase j) = B.val ⊓ frattini (C.Phase j) := by
  classical
  let step (X : ∀ i, Fam C i) (i : ι) := σ i (X (C.prev i))
  have formula (n : ℕ) : ∃ H : PhaseSubgroups C, ∀ (X : ∀ i, Fam C i) (i : ι),
      ((step^[n] X) i).val = H i ⊔ innerImages C (fun j => (X j).val) n i := by
    induction n with
    | zero => exact ⟨fun _ => ⊥,fun X i => (bot_sup_eq (X i).val).symm⟩
    | succ n ih =>
      obtain ⟨H,h⟩ := ih
      refine ⟨fun i => D i ⊔ (H (C.prev i)).map (C.edge i),fun X i => ?_⟩
      rw [Function.iterate_succ_apply']
      change (σ i _).val = _
      rw [law,h,Subgroup.map_sup]
      exact (sup_assoc _ _ _).symm
  have recover (X Y : ∀ i, Fam C i) (n : ℕ)
      (eqs : ∀ i, ((step^[n] X) i).val ⊓ frattini (C.Phase i) =
        ((step^[n] Y) i).val ⊓ frattini (C.Phase i)) :
      ∀ i, (X i).val ⊓ frattini (C.Phase i) = (Y i).val ⊓ frattini (C.Phase i) := by
    induction n with
    | zero => exact eqs
    | succ n ih =>
      apply ih
      intro i
      obtain ⟨l,rfl⟩ := C.prev.surjective i
      apply reflects l
      simpa only [Function.iterate_succ_apply'] using! eqs l
  let base (i : ι) : Fam C i := ⟨_,(Thompson.maximum_nonempty (G := C.Phase i) 2).choose_spec⟩
  let X := Function.update base j A
  let Y := Function.update base j B
  obtain ⟨n,_,hn⟩ := exists_nilpotent_power C zero
  obtain ⟨H,hH⟩ := formula n
  have eqs (i : ι) : ((step^[n] X) i).val = ((step^[n] Y) i).val := by
    rw [hH X,hH Y,innerImages_eq_bot C _ hn,innerImages_eq_bot C _ hn]
  simpa [X,Y] using! recover X Y n (fun i =>
    congrArg (· ⊓ frattini (C.Phase i)) (eqs i)) j

private def actorProduct {P : Type} [Group P] [Finite P]
    (hs : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (E : Subgroup P) :=
  LineDetection.shearSubgroup hs ⊔ E.map MulAut.conj

private def successor (hP : ∀ i, IsPGroup 2 (C.Phase i))
    (hs : ∀ i, elementaryCenter (⊤ : Subgroup (C.Phase i)) 2 ≤ frattini (C.Phase i))
    (cap : ∀ i, RankCap 2 (C.Phase i)) (line : ∀ i, FixedLine 2 (C.Phase i))
    (i : ι) (E : Fam C (C.prev i)) : Fam C i :=
  ⟨(actorProduct (hs _) E.val).map (C.mark i).symm.toMonoidHom,
    maximum_map (C.mark i).symm (shear_product_maximum (hs _) (hP _) (cap _) (line _) E.val E.property)⟩

theorem common_frattini_intersection [Finite ι]
    (hP : ∀ i, IsPGroup 2 (C.Phase i))
    (hs : ∀ i, elementaryCenter (⊤ : Subgroup (C.Phase i)) 2 ≤ frattini (C.Phase i))
    (cap : ∀ i, RankCap 2 (C.Phase i)) (lines : ∀ i, Nonempty (FixedLine 2 (C.Phase i)))
    (zero : ∀ i, C.stablePhase i = ⊥) (j : ι)
    (E F : Subgroup (C.Phase j)) (hE : E ∈ MaximumElementaryAt 2 (C.Phase j))
    (hF : F ∈ MaximumElementaryAt 2 (C.Phase j)) :
    E ⊓ frattini (C.Phase j) = F ⊓ frattini (C.Phase j) := by
  let line (i : ι) := (lines i).some
  let D (i : ι) := (LineDetection.shearSubgroup (hs (C.prev i))).map (C.mark i).symm.toMonoidHom
  let σ := successor C hP hs cap line
  apply ordinary_trace C D σ _ _ zero j ⟨E,hE⟩ ⟨F,hF⟩
  · intro i A
    change (actorProduct _ A.val).map (C.mark i).symm.toMonoidHom = _
    rw [actorProduct,Subgroup.map_sup,Subgroup.map_map]
    rfl
  · intro i A B he
    let e := (C.mark i).symm
    apply fixed_trace_reflects (hs _) (hP _) ((hP i).of_equiv (C.mark i)) (cap _) (line _)
      A.property B.property
    apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [Subgroup.map_inf _ _ _ e.injective,Subgroup.map_inf _ _ _ e.injective,map_frattini_equiv]
    exact he

private theorem thompson_head_le_two {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (hs : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (l : FixedLine 2 P) : Nat.card ((Thompson.thompson 2 P).map (QuotientGroup.mk' (frattini P))) ≤ 2 := by
  let q := QuotientGroup.mk' (frattini P)
  have hout : l.detected.map q ≠ ⊥ := fun h =>
    l.outside (((Subgroup.map_eq_bot_iff _).mp h).trans (QuotientGroup.ker_mk' _).le)
  have hl : (Thompson.thompson 2 P).map q ≤ l.detected.map q := by
    apply map_le_iff_le_comap.mpr
    apply sSup_le
    intro E hE
    apply map_le_iff_le_comap.mp
    by_cases he : E.map q = ⊥
    · rw [he]; exact bot_le
    · exact (l.common E hE _ l.maximum he hout).le
  exact (card_le_of_le hl).trans (Nat.le_of_dvd (by decide)
    (FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hs cap l.detected l.maximum))

private theorem join_maps (hP : ∀ i, IsPGroup 2 (C.Phase i))
    (hs : ∀ i, elementaryCenter (⊤ : Subgroup (C.Phase i)) 2 ≤ frattini (C.Phase i))
    (cap : ∀ i, RankCap 2 (C.Phase i)) (line : ∀ i, FixedLine 2 (C.Phase i))
    (i : ι) : (Thompson.thompson 2 (C.Phase (C.prev i))).map (C.edge i) ≤
      Thompson.thompson 2 (C.Phase i) := by
  apply map_thompson_le_of_cover
  intro E hE
  let B := successor C hP hs cap line i ⟨E,hE⟩
  refine ⟨B.val,B.property,?_⟩
  change E.map (C.edge i) ≤ (actorProduct _ E).map (C.mark i).symm.toMonoidHom
  rw [actorProduct,Subgroup.map_sup,Subgroup.map_map]
  exact le_sup_right

private theorem exists_trivial_head_edge [Finite ι] [Nonempty ι]
    (hP : ∀ i, IsPGroup 2 (C.Phase i))
    (hs : ∀ i, elementaryCenter (⊤ : Subgroup (C.Phase i)) 2 ≤ frattini (C.Phase i))
    (cap : ∀ i, RankCap 2 (C.Phase i)) (line : ∀ i, FixedLine 2 (C.Phase i))
    (zero : ∀ i, C.stablePhase i = ⊥) :
    ∃ i, (Thompson.thompson 2 (C.Phase (C.prev i))).map (C.edge i) ≤ frattini (C.Phase i) := by
  classical
  let J (i : ι) := Thompson.thompson 2 (C.Phase i)
  let Φ (i : ι) := frattini (C.Phase i)
  by_contra! hn
  have push (i : ι) (x : C.Phase (C.prev i)) (hx : x ∈ J (C.prev i))
      (ho : x ∉ Φ (C.prev i)) : C.edge i x ∉ Φ i := by
    intro him
    apply hn i
    have gen := generates_over_index_two_image (Φ _) (J _) x hx ho
      (thompson_head_le_two (hP _) (hs _) (cap _) (line _))
    change (J (C.prev i)).map (C.edge i) ≤ Φ i
    rw [← gen,Subgroup.map_sup]
    apply sup_le
    · apply map_le_iff_le_comap.mpr
      exact zpowers_le.mpr him
    · exact (map_mono (f := C.edge i) inf_le_right).trans (map_frattini_le (hP _) (hP _) _)
  have initial (i : ι) : ∃ x : C.Phase i, x ∈ J i ∧ x ∉ Φ i := by
    obtain ⟨x,hx,hout⟩ := not_le_iff_exists_mem_notMem.mp (line i).outside
    exact ⟨x,Thompson.maximum_le (line i).maximum hx,hout⟩
  choose x hx hxo using initial
  have stays (n : ℕ) (i : ι) :
      (C.fold^n) x i ∈ J i ∧ (C.fold^n) x i ∉ Φ i := by
    induction n generalizing i with
    | zero => exact ⟨hx i,hxo i⟩
    | succ n ih =>
      rw [pow_succ']
      obtain ⟨hin,hout⟩ := ih (C.prev i)
      exact ⟨join_maps C hP hs cap line i (mem_map_of_mem _ hin),push i _ hin hout⟩
  obtain ⟨n,_,hkill⟩ := exists_nilpotent_power C zero
  let i : ι := Classical.choice ‹Nonempty ι›
  have h := (stays n i).2
  rw [hkill x] at h
  exact h (Φ i).one_mem

theorem exists_absorbing_phase [Finite ι] [Nonempty ι]
    (hP : ∀ i, IsPGroup 2 (C.Phase i))
    (hs : ∀ i, elementaryCenter (⊤ : Subgroup (C.Phase i)) 2 ≤ frattini (C.Phase i))
    (cap : ∀ i, RankCap 2 (C.Phase i)) (lines : ∀ i, Nonempty (FixedLine 2 (C.Phase i)))
    (zero : ∀ i, C.stablePhase i = ⊥) :
    ∃ i, ∀ F ∈ MaximumElementaryAt 2 (MulAut (C.Phase i)),
      (Thompson.thompson 2 (C.Phase i)).map MulAut.conj ≤ F := by
  classical
  let line (j : ι) := (lines j).some
  obtain ⟨j,hj⟩ := exists_trivial_head_edge C hP hs cap line zero
  refine ⟨C.prev j,fun F hF => map_le_iff_le_comap.mpr ?_⟩
  apply sSup_le
  intro E hE
  let B := successor C hP hs cap line j ⟨E,hE⟩
  let e := (C.mark j).symm
  have htrace := common_frattini_intersection C hP hs cap lines zero j B.val (F.map e.toMonoidHom)
    B.property (maximum_map e hF)
  intro x hx
  have hb : C.edge j x ∈ B.val :=
    mem_map_of_mem e.toMonoidHom (mem_sup_right (mem_map_of_mem MulAut.conj hx))
  have hφ := hj (mem_map_of_mem (C.edge j) (Thompson.maximum_le hE hx))
  have hm : C.edge j x ∈ F.map e.toMonoidHom := (htrace ▸ (show C.edge j x ∈ B.val ⊓ frattini _ from ⟨hb,hφ⟩)).1
  obtain ⟨a,ha,he⟩ := hm
  change MulAut.conj x ∈ F
  exact (show a = MulAut.conj x from e.injective he) ▸ ha

theorem phase_intersection_data {P : Type} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (hs : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P)
    (cap : RankCap 2 P) (line : FixedLine 2 P)
    (many : ¬ Subsingleton (MaximumElementaryAt 2 P))
    (common : ∀ E F : Subgroup P, E ∈ MaximumElementaryAt 2 P → F ∈ MaximumElementaryAt 2 P →
      E ⊓ frattini P = F ⊓ frattini P)
    (E : Subgroup P) (hE : E ∈ MaximumElementaryAt 2 P) :
    ¬ E ≤ frattini P ∧ E ⊓ frattini P = elementaryCenter (Thompson.thompson 2 P) 2 ∧
      (elementaryCenter (Thompson.thompson 2 P) 2).relIndex E = 2 := by
  classical
  let T := elementaryCenter (Thompson.thompson 2 P) 2
  let φ := frattini P
  let q := QuotientGroup.mk' φ
  have hout : ¬ E ≤ φ := by
    intro hin
    have e' : E ≤ line.detected :=
      (inf_eq_left.mpr hin).ge.trans ((common E _ hE line.maximum).le.trans inf_le_left)
    have he := eq_of_le_of_card_ge e' (hE.2 _ line.maximum.1)
    exact line.outside (he ▸ hin)
  have tmem (F : Subgroup P) (hF : F ∈ MaximumElementaryAt 2 P) : T ≤ F :=
    StrictTransport.elementaryCenter_le_maximum hF (Thompson.maximum_le hF)
  have hT : T ≤ φ := by
    intro x hx
    by_contra h
    apply many
    constructor
    intro A B
    apply Subtype.ext
    have gen (M : MaximumElementaryAt 2 P) := generates_over_index_two_image φ M.val x
      (tmem M.val M.property hx) h (Nat.le_of_dvd (by decide : 0 < 2)
        (FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hs cap M.val M.property))
    rw [← gen A,← gen B,common A.val B.val A.property B.property]
  have eqT : E ⊓ φ = T := by
    apply le_antisymm _ (le_inf (tmem E hE) hT)
    change E ⊓ φ ≤ elementaryCenter (Thompson.thompson 2 P) 2
    rw [← Thompson.intersection_eq_elementaryCenter]
    exact le_sInf fun F hF => (common E F hE hF).le.trans inf_le_left
  refine ⟨hout,eqT,?_⟩
  change T.relIndex E = 2
  have hker : q.ker = φ := QuotientGroup.ker_mk' _
  have him : E.map q ≠ ⊥ := fun hh => hout (((Subgroup.map_eq_bot_iff E).mp hh).trans hker.le)
  rw [← eqT,inf_relIndex_left,← hker,relIndex_ker]
  exact ((Nat.dvd_prime Nat.prime_two).mp
    (FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hs cap E hE)).resolve_left
    (fun h => him ((E.map q).eq_bot_of_card_eq h))

end MannPeriodic.TwoFixedLineCycle

namespace MannPeriodic.AbsorbingLocal
open Module groupCohomology Subgroup MannOdd RelativeCocycles Restriction PeriodicAutomorphismSequences.Elementary
open MannOdd.Transport MannOdd.StrictTransport
local notation "k" => ZMod 2

theorem relative_maximum_of_transvection {P : Type} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (cap : RankCap 2 P) (E : Subgroup P) [E.Normal]
    (hE : E ∈ MaximumElementaryAt 2 P) (T : Subgroup P) (hi : T.relIndex E = 2)
    (y : P) (hy : ∀ a ∈ T, Commute y a) (ho : orderOf (QuotientGroup.mk' E y) = 2)
    (hp : zpowers (QuotientGroup.mk' E y) ≠ ⊤) :
    relativeGroup E 2 ∈ MaximumElementaryAt 2 (MulAut P) := by
  classical
  let A := relativeRepresentation E 2
  let c := QuotientGroup.mk' E y
  let D := zpowers c
  letI := Fintype.ofFinite (P ⧸ E)
  have hf := TwoMovingClosure.norm_rank_le_one E T hi y hy ho
  have hn := cyclicSubgroup_normRank (hP.to_quotient E) A c
  have hidx : 2 ≤ D.index := D.one_lt_index_of_ne_top hp
  have hh : finrank k A.ρ.invariants ≤ finrank k (H1 A) := by
    by_contra! ho'
    have hprod := Nat.mul_le_mul_left D.index (show finrank k (H1 A) + 1 ≤ finrank k A.ρ.invariants from ho')
    rw [Nat.mul_add,Nat.mul_one] at hprod
    change D.index * _ ≤ finrank k (LinearMap.range (cyclicNorm A c)) + D.index * _ at hn
    change finrank k (LinearMap.range (cyclicNorm A c)) ≤ 1 at hf
    omega
  have hc := cocycleDimension A
  have hsize : Nat.card E ≤ Nat.card (relativeGroup E 2) := by
    rw [RankDropGeometry.card_coefficient E hE.1, RankDropGeometry.card_cocycles_actor (p:=2)]
    exact Nat.pow_le_pow_right (by decide) (show finrank k A ≤ finrank k (cocycles₁ A) from by omega)
  exact ⟨RankDropGeometry.elementary_relative E,fun F hF => (cap E hE F hF).trans hsize⟩

open Residual

private theorem quotient_index_ne_two {P : Type} [Group P] [Finite P]
    (E : Subgroup P) (hE : E ∈ MaximumElementaryAt 2 P) (line : TwoFixedLine.FixedLine 2 P)
    (many : ¬Subsingleton (MaximumElementaryAt 2 P))
    (allout : ∀ F ∈ MaximumElementaryAt 2 P, ¬ F ≤ frattini P)
    (common : ∀ F ∈ MaximumElementaryAt 2 P, F ⊓ frattini P = E ⊓ frattini P) : E.index ≠ 2 := by
  intro hi
  have hΦ : frattini P ≤ E := frattini_le_coatom (TwoMovingSplit.maximal_of_index_two E hi)
  let π := QuotientGroup.mk' (frattini P)
  have hnon (F : Subgroup P) (hF : F ∈ MaximumElementaryAt 2 P) : F.map π ≠ ⊥ := by
    intro h
    exact allout F hF (by simpa only [π,QuotientGroup.ker_mk'] using! (map_eq_bot_iff F).mp h)
  have he : ∀ F : MaximumElementaryAt 2 P, F.val = E := by
    intro F
    have hF : frattini P ≤ F.val := by
      have h := common F.val F.property
      rw [inf_eq_right.mpr hΦ] at h
      exact (inf_eq_right.mp h)
    have h := congrArg (Subgroup.comap π) (line.common F.val F.property E hE (hnon _ F.property) (hnon _ hE))
    rwa [comap_map_eq_self (show π.ker ≤ F.val by rw [show π.ker = frattini P from QuotientGroup.ker_mk' _]; exact hF),
      comap_map_eq_self (show π.ker ≤ E by rw [show π.ker = frattini P from QuotientGroup.ker_mk' _]; exact hΦ)] at h
  exact many ⟨fun F K => Subtype.ext ((he F).trans (he K).symm)⟩

theorem no_absorbing_fixed_line {P : Type} [Group P] [Finite P] [Nontrivial P]
    (hP : IsPGroup 2 P) (hSoc : U 2 P ≤ frattini P) (cap : RankCap 2 P)
    (line : TwoFixedLine.FixedLine 2 P) (many : ¬Subsingleton (MaximumElementaryAt 2 P))
    (common : ∀ E F : Subgroup P, E ∈ MaximumElementaryAt 2 P → F ∈ MaximumElementaryAt 2 P →
      E ⊓ frattini P = F ⊓ frattini P)
    (absorbs : ∀ F ∈ MaximumElementaryAt 2 (MulAut P), (J 2 P).map MulAut.conj ≤ F) : False := by
  classical
  let B := T 2 P
  let S := J 2 P
  let q := QuotientGroup.mk' B
  let D := S.map q
  obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := P) 2
  have data := TwoFixedLineCycle.phase_intersection_data hP hSoc cap line many common
  obtain ⟨_,_,hi⟩ := data E hE
  have hbe : B ≤ E := elementaryCenter_le_maximum hE (Thompson.maximum_le hE)
  have hcount := (B.subgroupOf E).index_mul_card
  rw [Nat.card_congr (subgroupOfEquivOfLe hbe).toEquiv] at hcount
  change B.relIndex E * Nat.card B = Nat.card E at hcount
  have hcard : Nat.card E = 2 * Nat.card B := by rwa [hi,eq_comm] at hcount
  have hB : IsElementaryAt 2 B := ⟨fun _ hv => hv.2.2,fun _ hv _ hw => (hv.2.1 _ hw.1).eq⟩
  have hBn : B ≠ ⊥ := by
    obtain ⟨z,_,hc,ho⟩ := UniqueMaximum.exists_central_prime_order 2 hP (⊤ : Subgroup P) top_ne_bot
    have hu : z ∈ U 2 P := ⟨mem_top _,fun g _ => (mem_center_iff.mp hc g).symm,ho ▸ pow_orderOf_eq_one z⟩
    have hjz := Thompson.maximum_le hE (elementaryCenter_le_maximum hE le_top hu)
    have hb : z ∈ B := ⟨hjz,fun g _ => (mem_center_iff.mp hc g).symm,hu.2.2⟩
    intro eq
    have h1 : z = 1 := show z ∈ (⊥ : Subgroup P) from eq ▸ hb
    simp [h1] at ho
  have hnD : ¬ IsCyclic D := by
    intro hd
    letI := hd
    let V := Additive (modPAbelianization 2 D)
    let χ : D →* Multiplicative V := modPProjection 2 D
    letI : IsCyclic (Multiplicative V) := isCyclic_of_surjective χ (modPProjection_surjective 2 D)
    have hlow := ElementaryQuotients.two_le_thompson_generator_rank hP many
    change 2 ≤ finrank k V at hlow
    exact (not_le_of_gt hlow) (finrank_le_one_of_isCyclic_multiplicative 2 V)
  have hfix (d : D) (b : relativeRepresentation B 2) : (relativeRepresentation B 2).ρ d.val b = b := by
    obtain ⟨j,hj,hjv⟩ := d.property
    rw [← hjv]
    apply Additive.toMul.injective
    apply Subtype.ext
    change j*b.toMul.val*j⁻¹=b.toMul.val
    exact mul_inv_eq_iff_eq_mul.mpr (b.toMul.property.1.2.1 j hj).symm.eq
  have hFB := relative_maximum_of_trivial_subgroup hP cap B hB E hE hcard hBn D hnD hfix
  have dis (j : P) (hj : j ∈ S) (g : P) : MulAut.conj j g * g⁻¹ ∈ B :=
    ((mem_relativeGroup_iff B 2 _).mp (absorbs _ hFB (mem_map_of_mem MulAut.conj hj))).2 g |>.1
  haveI : E.Normal := ⟨fun j hj g => by
    have h := E.mul_mem (E.inv_mem (hbe (dis j (Thompson.maximum_le hE hj) g))) hj
    convert h using 1
    simp only [MulAut.conj_apply]
    group⟩
  letI : Nontrivial (MaximumElementaryAt 2 P) := not_subsingleton_iff_nontrivial.mp many
  obtain ⟨F,hFE⟩ := exists_ne (⟨E,hE⟩ : MaximumElementaryAt 2 P)
  have hnle : ¬ F.val ≤ E := fun h => hFE (Subtype.ext (eq_of_le_of_card_ge h (F.property.2 E hE.1)))
  obtain ⟨y,hy,hyE⟩ := not_le_iff_exists_mem_notMem.mp hnle
  have hyS : y ∈ S := Thompson.maximum_le F.property hy
  let π := QuotientGroup.mk' E
  have ho : orderOf (π y) = 2 := orderOf_eq_prime (by rw [←map_pow, F.property.1.1 y hy, map_one])
    (fun h => hyE ((QuotientGroup.eq_one_iff _).mp h))
  have hq : zpowers (π y) ≠ ⊤ := by
    intro top
    have hc := (Nat.card_zpowers (π y)).trans ho
    rw [top, Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup (P ⧸ E)) ≃* _).toEquiv] at hc
    exact quotient_index_ne_two E hE line many (fun H hH => (data H hH).1)
      (fun H hH => common H E hH hE) hc
  have hFEmax := relative_maximum_of_transvection hP cap E hE B hi y
    (fun z hz => (hz.2.1 y hyS).symm) ho hq
  have hz := (mem_relativeGroup_iff E 2 _).mp (absorbs _ hFEmax (mem_map_of_mem MulAut.conj hyS))
  exact hyE (mem_maximum_of_commuting hE (F.property.1.1 _ hy) fun x hx =>
    mul_inv_eq_iff_eq_mul.mp (hz.1 x hx))

theorem no_all_fixed {ι : Type*} [Finite ι] [Nonempty ι] (C : Cycle.{_,0} ι)
    (hP : ∀ j, IsPGroup 2 (C.Phase j)) (hN : ∀ j, Nontrivial (C.Phase j))
    (hSoc : ∀ j, U 2 (C.Phase j) ≤ frattini (C.Phase j)) (cap : ∀ j, RankCap 2 (C.Phase j))
    (lines : ∀ j, Nonempty (TwoFixedLine.FixedLine 2 (C.Phase j)))
    (many : ∀ j, ¬Subsingleton (MaximumElementaryAt 2 (C.Phase j)))
    (zero : ∀ j, C.stablePhase j = ⊥) : False := by
  obtain ⟨j,hj⟩ := TwoFixedLineCycle.exists_absorbing_phase C hP hSoc cap lines zero
  haveI := hN j
  apply no_absorbing_fixed_line (hP j) (hSoc j) (cap j) (lines j).some (many j) _ hj
  exact TwoFixedLineCycle.common_frattini_intersection C hP hSoc cap lines zero j

end MannPeriodic.AbsorbingLocal

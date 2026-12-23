import FiniteAutomorphismCycles.FrattiniLines

/-! Compare fixed lines and the action of two generating involutions. -/

open scoped IsMulCommutative

noncomputable section
open Module groupCohomology
open MannOdd.RelativeCocycles MannOdd.Restriction MannOdd.LineLifting
open MannOdd.RelativeRestriction MannOdd.StrictTransport MannOdd.Transport
open MannOdd.FrattiniLineModule MannOdd.RepReindex
open MannOdd
namespace MannPeriodic.FrattiniLineBounds
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]

private def gen : Line p × Multiplicative E := (Multiplicative.ofAdd 1,1)

omit [Module (ZMod p) E] in
private theorem line_pow (a : Line p) : (gen (p := p) (E := E)) ^ a.toAdd.val = (a,1) := by
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    change a.toAdd.val • (1 : ZMod p) = a.toAdd
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  · change (1 : Multiplicative E) ^ _ = 1
    rw [one_pow]

omit [Module (ZMod p) E] in
private theorem fixedLine_eq_ker (B : Rep.{0} (ZMod p) (Line p × Multiplicative E)) :
    fixedLine B = LinearMap.ker (motion B gen) := by
  ext v
  constructor
  · intro hv
    exact sub_eq_zero.mpr (hv (Multiplicative.ofAdd 1))
  · intro hv a
    have he : B.ρ gen v = v := sub_eq_zero.mp (show B.ρ gen v - v = 0 from hv)
    have hn (n : ℕ) : B.ρ (gen ^ n) v = v := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', map_mul]
        change B.ρ gen (B.ρ (gen ^ n) v) = v
        rw [ih, he]
    change B.ρ (a,1) v = v
    exact (line_pow (E := E) a ▸ hn a.toAdd.val)

private theorem cardp (M : Type) [AddCommGroup M] [Module (ZMod p) M] [FiniteDimensional (ZMod p) M] :
    Nat.card M = p ^ finrank (ZMod p) M := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

variable {P : Type} [Group P] [Finite P]

theorem line_motion_or_bounds [FiniteDimensional (ZMod p) E]
    (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P) (cap : RankCap p P)
    (T : MaximumElementaryAt p P) (e : (Line p × Multiplicative E) ≃* (P ⧸ frattini P))
    (hline : T.val.map (QuotientGroup.mk' (frattini P)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative E))).range) :
    (∀ (r : Line p) (v : frattiniCoefficients e), (frattiniCoefficients e).ρ (r,1) v = v) ∨
    (finrank (ZMod p) (frattiniCoefficients e ⧸ fixedLine (frattiniCoefficients e)) = 1 ∧
      finrank (ZMod p) (H1 (frattiniCoefficients e)) ≤ finrank (ZMod p) (frattiniCoefficients e).ρ.invariants) := by
  classical
  let X := frattini P
  let q := QuotientGroup.mk' X
  let A := relativeRepresentation X p
  let B := frattiniCoefficients e
  letI : Finite B := inferInstanceAs (Finite (relativeRepresentation X p))
  haveI : Finite (Multiplicative E) := Module.finite_of_finite (ZMod p) (M := E)
  let j := e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative E))
  have hJ : Function.Injective j := e.injective.comp (fun _ _ he => congrArg Prod.fst he)
  have hcardI : Nat.card (T.val.map q) = p := hline ▸
    ((Nat.card_congr (MonoidHom.ofInjective hJ).toEquiv).symm.trans (Nat.card_zmod p))
  have hgen : e gen ∈ T.val.map q := hline ▸ (show e gen ∈ j.range from ⟨Multiplicative.ofAdd 1,rfl⟩)
  obtain ⟨x, hx, hxmap⟩ := hgen
  let M := LinearMap.range (motion B gen)
  have hcod : finrank (ZMod p) (B ⧸ fixedLine B) = finrank (ZMod p) M := by
    have h := (motion B gen).finrank_range_add_finrank_ker
    have hq : finrank (ZMod p) (B ⧸ fixedLine B) + finrank (ZMod p) (fixedLine B) = finrank (ZMod p) B :=
      (fixedLine B).finrank_quotient_add_finrank
    have hm : finrank (ZMod p) M + finrank (ZMod p) (fixedLine B) = finrank (ZMod p) B := by
      rw [fixedLine_eq_ker]; exact h
    omega
  by_cases hm : finrank (ZMod p) M = 0
  · haveI : Subsingleton (B ⧸ fixedLine B) := Module.finrank_zero_iff.mp (hcod.trans hm)
    left
    intro r v
    have hmk : (fixedLine B).mkQ v = 0 := Subsingleton.elim _ _
    exact ((Submodule.Quotient.mk_eq_zero _).mp hmk) r
  have bounds := SmallDefect.motion_and_cohomology_order_bound p (fun T D hD => cap _ T.property D hD) X T x hx
  change Nat.card (LinearMap.range (motion A (q x))) ≤ Nat.card (T.val.map q) ∧
    Nat.card (LinearMap.range (motion A (q x))) * Nat.card (H1 A) ≤
      Nat.card (T.val.map q) * Nat.card (elementaryCenter (⊤ : Subgroup P) p) at bounds
  rw [hxmap, hcardI] at bounds
  change Nat.card M ≤ p ∧ Nat.card M * Nat.card (H1 A) ≤ p * _ at bounds
  have hM : Nat.card M = p := by
    apply le_antisymm bounds.1
    rw [cardp (p := p) M]
    simpa only [pow_one] using! (Nat.pow_le_pow_right hp.out.pos (show 1 ≤ finrank (ZMod p) M by omega))
  have hdimM : finrank (ZMod p) M = 1 := by
    apply (Nat.pow_right_injective hp.out.one_lt)
    change p ^ finrank (ZMod p) M = p ^ 1
    rw [← cardp (p := p) M, hM, pow_one]
  have hupper := bounds.2
  rw [hM] at hupper
  have hdiv := Nat.le_of_mul_le_mul_left hupper hp.out.pos
  have huu := card_relative_invariants_eq_card_elementaryCenter X p hSoc
  rw [← huu] at hdiv
  change Nat.card (H1 A) ≤ Nat.card A.ρ.invariants at hdiv
  rw [cardp (p := p) (H1 A), cardp (p := p) A.ρ.invariants] at hdiv
  have hco : finrank (ZMod p) (H1 B) ≤ finrank (ZMod p) B.ρ.invariants := by
    change finrank (ZMod p) (H1 (restrictRep e.toMonoidHom A)) ≤ finrank (ZMod p) (restrictRep e.toMonoidHom A).ρ.invariants
    rw [restrictEquiv_H1_finrank, restrictEquiv_fixed_finrank]
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hdiv
  exact Or.inr ⟨hcod.trans hdimM, hco⟩

theorem maximum_line_centralizes [Nontrivial E] [FiniteDimensional (ZMod p) E]
    (hodd : 2 < p) (hP : IsPGroup p P) (hAut : IsPGroup p (MulAut P)) (cap : RankCap p P)
    (T : MaximumElementaryAt p P) (e : (Line p × Multiplicative E) ≃* (P ⧸ frattini P))
    (hline : T.val.map (QuotientGroup.mk' (frattini P)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative E))).range)
    (hzero : finrank (ZMod p) (H1 (restrictRep (MonoidHom.inr (Line p) (Multiplicative E))
      (fixedLineRep (frattiniCoefficients e)))) = 0)
    (g : P) (r : Line p) (hg : QuotientGroup.mk' (frattini P) g = e (r,1))
    (b : elementaryCenter (frattini P) p) : Commute g (b : P) := by
  obtain hfix | ⟨hcod,hco⟩ := line_motion_or_bounds
    (elementaryCenter_le_frattini (by omega : p ≠ 2) hP hAut) cap T e hline
  · have h := hfix r (Additive.ofMul b)
    change quotientAction (frattini P) p (e (r,1)) b = b at h
    rw [← hg] at h
    exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val h)
  · exact frattini_line_centralizes hodd e hcod.le hzero hco g r hg b

theorem frattiniCenter_le_maximum_of_complement_H1_zero [Nontrivial E] [FiniteDimensional (ZMod p) E]
    (hodd : 2 < p) (hP : IsPGroup p P) (hAut : IsPGroup p (MulAut P)) (cap : RankCap p P)
    (T : MaximumElementaryAt p P) (e : (Line p × Multiplicative E) ≃* (P ⧸ frattini P))
    (hline : T.val.map (QuotientGroup.mk' (frattini P)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative E))).range)
    (hzero : finrank (ZMod p) (H1 (restrictRep (MonoidHom.inr (Line p) (Multiplicative E))
      (fixedLineRep (frattiniCoefficients e)))) = 0) :
    elementaryCenter (frattini P) p ≤ T.val := by
  intro b hb
  apply mem_maximum_of_commuting T.property hb.2.2
  intro g hg
  have ht : QuotientGroup.mk' (frattini P) g ∈ T.val.map (QuotientGroup.mk' (frattini P)) := ⟨g,hg,rfl⟩
  rw [hline] at ht
  obtain ⟨r, hr⟩ := ht
  exact (maximum_line_centralizes hodd hP hAut cap T e hline hzero g r hr.symm ⟨b,hb⟩).symm

theorem frattiniCenter_le_maximum_of_moving_acyclic [Nontrivial E] [FiniteDimensional (ZMod p) E]
    (hodd : 2 < p) (hP : IsPGroup p P) (hAut : IsPGroup p (MulAut P)) (cap : RankCap p P)
    (T : MaximumElementaryAt p P) (e : (Line p × Multiplicative E) ≃* (P ⧸ frattini P))
    (hline : T.val.map (QuotientGroup.mk' (frattini P)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative E))).range)
    (hzero : (∃ g ∈ T.val, ∃ b : elementaryCenter (frattini P) p, ¬Commute g (b:P)) →
      finrank (ZMod p) (H1 (restrictRep (MonoidHom.inr (Line p) (Multiplicative E))
        (fixedLineRep (frattiniCoefficients e)))) = 0) :
    elementaryCenter (frattini P) p ≤ T.val := by
  by_cases h : ∃ g ∈ T.val, ∃ b : elementaryCenter (frattini P) p, ¬Commute g (b:P)
  · exact frattiniCenter_le_maximum_of_complement_H1_zero hodd hP hAut cap T e hline (hzero h)
  · intro b hb
    apply mem_maximum_of_commuting T.property hb.2.2
    intro g hg
    exact (by_contra fun hh => h ⟨g, hg, ⟨b,hb⟩, fun hh' => hh hh'.symm⟩)

end MannPeriodic.FrattiniLineBounds
end

noncomputable section
open Module
open MannOdd.LineLifting
namespace MannOdd.LineCoordinates
variable {p : ℕ} [hp : Fact p.Prime]

private def productMultiplicative {E V : Type} [AddCommGroup E] [Module (ZMod p) E]
    [CommGroup V] [Module (ZMod p) (Additive V)]
    (f : (ZMod p × E) ≃ₗ[ZMod p] Additive V) : (Line p × Multiplicative E) ≃* V where
  toFun x := Additive.toMul (f (x.1.toAdd,x.2.toAdd))
  invFun y := (Multiplicative.ofAdd (f.symm (Additive.ofMul y)).1,
    Multiplicative.ofAdd (f.symm (Additive.ofMul y)).2)
  left_inv x := by
    change (Multiplicative.ofAdd (f.symm (f (x.1.toAdd,x.2.toAdd))).1,
      Multiplicative.ofAdd (f.symm (f (x.1.toAdd,x.2.toAdd))).2) = x
    rw [f.symm_apply_apply]
    rfl
  right_inv y := by exact congrArg Additive.toMul (f.apply_symm_apply (Additive.ofMul y))
  map_mul' x y := congrArg Additive.toMul (map_add f (x.1.toAdd,x.2.toAdd) (y.1.toAdd,y.2.toAdd))

theorem exists_elementary_line_coordinates (V : Type) [CommGroup V] [Finite V]
    [Module (ZMod p) (Additive V)] (L : Subgroup V) (hcard : Nat.card L = p) (hproper : L ≠ ⊤) :
    ∃ C : Submodule (ZMod p) (Additive V), Nontrivial C ∧
      ∃ e : (Line p × Multiplicative C) ≃* V,
        L = (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative C))).range := by
  let W := AddSubgroup.toZModSubmodule p (L.toAddSubgroup)
  have hW : finrank (ZMod p) W = 1 := by
    apply Nat.pow_right_injective hp.out.one_lt
    change p ^ finrank (ZMod p) W = p ^ 1
    have he := Module.natCard_eq_pow_finrank (K := ZMod p) (V := W)
    rw [Nat.card_zmod] at he
    exact he.symm.trans (hcard.trans (pow_one p).symm)
  obtain ⟨C, hC⟩ := W.exists_isCompl
  have hne : Nontrivial C := by
    apply Submodule.nontrivial_iff_ne_bot.mpr
    intro h
    apply hproper
    have he := hC.sup_eq_top
    rw [h, sup_bot_eq] at he
    exact top_unique fun x _ => (show (Additive.ofMul x) ∈ W by rw [he]; exact Submodule.mem_top)
  let f : ZMod p ≃ₗ[ZMod p] W := LinearEquiv.ofFinrankEq _ _ ((finrank_self _).trans hW.symm)
  let l := (f.prodCongr (LinearEquiv.refl (ZMod p) C)).trans (Submodule.prodEquivOfIsCompl W C hC)
  let e := productMultiplicative l
  refine ⟨C,hne,e,?_⟩
  ext x
  constructor
  · intro hx
    let w : W := ⟨Additive.ofMul x,hx⟩
    refine ⟨Multiplicative.ofAdd (f.symm w), ?_⟩
    change Additive.toMul ((f (f.symm w) : Additive V) + ((0 : C) : Additive V)) = x
    rw [f.apply_symm_apply, Submodule.coe_zero, add_zero]
    rfl
  · rintro ⟨a, rfl⟩
    change Additive.toMul ((f a.toAdd : Additive V) + ((0 : C) : Additive V)) ∈ L
    rw [Submodule.coe_zero, add_zero]
    exact (f a.toAdd).2

variable {P : Type} [Group P] [Finite P]

theorem exists_frattini_line_coordinates (hP : IsPGroup p P) (L : Subgroup (P ⧸ frattini P))
    (hcard : Nat.card L = p) (hproper : L ≠ ⊤) :
    ∃ C : Submodule (ZMod p) (Additive (PeriodicAutomorphismSequences.Elementary.modPAbelianization p P)),
      Nontrivial C ∧ ∃ e : (Line p × Multiplicative C) ≃* (P ⧸ frattini P),
        L = (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative C))).range := by
  let η := frattiniQuotientEquiv hP
  let L' := L.map η.toMonoidHom
  have hc' : Nat.card L' = p := (Nat.card_congr (η.subgroupMap L).toEquiv).symm.trans hcard
  have hn' : L' ≠ ⊤ := by
    intro h
    apply hproper
    apply top_unique
    intro x _
    have ht : η x ∈ L' := h ▸ Subgroup.mem_top _
    obtain ⟨y,hy,he⟩ := ht
    exact η.injective he ▸ hy
  obtain ⟨C,hC,e,he⟩ := exists_elementary_line_coordinates _ L' hc' hn'
  refine ⟨C,hC,e.trans η.symm,?_⟩
  ext x
  constructor
  · intro hx
    have hm : η x ∈ L' := ⟨x,hx,rfl⟩
    rw [he] at hm
    obtain ⟨a, ha⟩ := hm
    exact ⟨a, (congrArg η.symm ha).trans (η.symm_apply_apply x)⟩
  · rintro ⟨a,rfl⟩
    have hm : e (a,1) ∈ L' := he ▸ ⟨a,rfl⟩
    obtain ⟨x,hx,hx'⟩ := hm
    exact ((congrArg η.symm hx').symm.trans (η.symm_apply_apply x)).symm ▸ hx

end MannOdd.LineCoordinates
end

noncomputable section
namespace MannOdd.LineComparison
open Subgroup Transport RelativeCocycles LineLifting FrattiniLineModule LineImplementers
open Restriction Module groupCohomology
variable {G V : Type} [Group G] [AddCommGroup V] {p : ℕ} [Fact p.Prime]
variable (e : (Line p × Multiplicative V) ≃* (G ⧸ frattini G))

def complementProjection : G →* Multiplicative V :=
  (MonoidHom.snd (Line p) (Multiplicative V)).comp (e.symm.toMonoidHom.comp (QuotientGroup.mk' (frattini G)))

abbrev preimageLine : Subgroup G := (complementProjection e).ker

private theorem projection_of_lift (r : Line p) (v : Multiplicative V) {g : G}
    (hg : QuotientGroup.mk' (frattini G) g = e (r, v)) : complementProjection e g = v := by
  change (e.symm (QuotientGroup.mk' (frattini G) g)).2 = v
  rw [hg, e.symm_apply_apply]

private theorem projection_surj : Function.Surjective (complementProjection e) := by
  intro v
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (frattini G) (e (1, v))
  exact ⟨g, projection_of_lift e 1 v hg⟩

theorem mem_preimageLine (g : G) : g ∈ preimageLine e ↔
    ∃ r : Line p, QuotientGroup.mk' (frattini G) g = e (r,1) := by
  constructor
  · intro hg
    let z := e.symm (QuotientGroup.mk' (frattini G) g)
    have hz : z.2 = 1 := hg
    exact ⟨z.1, (e.apply_symm_apply _).symm.trans (congrArg e (Prod.ext rfl hz))⟩
  · rintro ⟨r, hr⟩
    exact projection_of_lift e r 1 hr

theorem frattini_le_preimageLine : frattini G ≤ preimageLine e := by
  intro g hg
  apply (mem_preimageLine e g).2
  refine ⟨1, ?_⟩
  exact ((QuotientGroup.eq_one_iff _).2 hg).trans e.map_one.symm

def quotientEquiv : (G ⧸ preimageLine e) ≃* Multiplicative V :=
  QuotientGroup.quotientKerEquivOfSurjective (complementProjection e) (projection_surj e)

private def small (w : coefficients (frattini G) (preimageLine e) p) : elementaryCenter (frattini G) p :=
  ⟨w.val, w.property.1, fun g hg => w.property.2.2.1 g (frattini_le_preimageLine e hg), w.property.2.2.2⟩

private def fixedElement (w : Additive (coefficients (frattini G) (preimageLine e) p)) :
    fixedLine (frattiniCoefficients e) :=
  ⟨Additive.ofMul (small e w.toMul), fun r => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (frattini G) (e (r,1))
    change quotientAction (frattini G) p (e (r,1)) (small e w.toMul) = small e w.toMul
    rw [← hg]
    apply Subtype.ext
    change g * w.toMul.val * g⁻¹ = w.toMul.val
    exact mul_inv_eq_iff_eq_mul.mpr (w.toMul.property.2.2.1 g ((mem_preimageLine e _).2 ⟨r,hg⟩)).eq.symm⟩

private def lineElement (w : fixedLine (frattiniCoefficients e)) :
    Additive (coefficients (frattini G) (preimageLine e) p) :=
  Additive.ofMul ⟨w.1.toMul.val, w.1.toMul.property.1,
    frattini_le_preimageLine e w.1.toMul.property.1, fun g hg => by
      obtain ⟨r, hr⟩ := (mem_preimageLine e g).1 hg
      have hh := w.property r
      change quotientAction (frattini G) p (e (r,1)) w.1.toMul = w.1.toMul at hh
      rw [← hr] at hh
      exact (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hh)).symm,
    w.1.toMul.property.2.2⟩

def coefficientEquiv : Additive (coefficients (frattini G) (preimageLine e) p) ≃ₗ[ZMod p]
    fixedLine (frattiniCoefficients e) :=
  let f : Additive (coefficients (frattini G) (preimageLine e) p) →+ fixedLine (frattiniCoefficients e) :=
    { toFun := fixedElement e, map_zero' := rfl, map_add' := fun _ _ => rfl }
  LinearEquiv.ofBijective (f.toZModLinearMap p) ⟨fun _ _ h =>
    Subtype.ext (congrArg (fun z : fixedLine (frattiniCoefficients e) => z.1.toMul.val) h),
    fun b => ⟨lineElement e b, rfl⟩⟩

theorem fixedLine_H1_eq [Finite G] :
    finrank (ZMod p) (H1 (modRepresentation (action (frattini G) (preimageLine e) p) p)) =
      finrank (ZMod p) (H1 (restrictRep (MonoidHom.inr (Line p) (Multiplicative V))
        (fixedLineRep (frattiniCoefficients e)))) := by
  let R := modRepresentation (action (frattini G) (preimageLine e) p) p
  let T := restrictRep (MonoidHom.inr (Line p) (Multiplicative V)) (fixedLineRep (frattiniCoefficients e))
  letI : Finite (Multiplicative V) := Finite.of_surjective _ (projection_surj e)
  letI : Finite R := inferInstanceAs (Finite (Additive (coefficients (frattini G) (preimageLine e) p)))
  letI : Finite T := Finite.of_equiv R (coefficientEquiv e).toEquiv
  apply RepReindex.H1_finrank_eq (quotientEquiv e) R T (coefficientEquiv e)
  intro q w
  let s := quotientEquiv e q
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (frattini G) (e (1,s))
  have hF : QuotientGroup.mk' (preimageLine e) g = q := by
    apply (quotientEquiv e).injective
    exact projection_of_lift e 1 s hg
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Subtype.ext
  change ((action (frattini G) (preimageLine e) p q w.toMul : coefficients _ _ p) : G) =
    ((quotientAction (frattini G) p (e (1,s)) (small e w.toMul) : elementaryCenter _ p) : G)
  rw [← hg, ← hF]
  rfl

theorem image_preimageLine : (preimageLine e).map (QuotientGroup.mk' (frattini G)) =
    (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative V))).range := by
  ext a
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨r,hr⟩ := (mem_preimageLine e g).1 hg
    exact ⟨r, hr.symm⟩
  · rintro ⟨r,rfl⟩
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (frattini G) (e (r,1))
    exact ⟨g,(mem_preimageLine e g).2 ⟨r,hg⟩,hg⟩

variable [Module (ZMod p) V]
end MannOdd.LineComparison
end

section
open MannOdd
namespace MannPeriodic.LineComparison
open Subgroup Transport RelativeCocycles LineLifting FrattiniLineModule MannOdd.LineComparison
open Restriction Module groupCohomology
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
variable {V : Type} [AddCommGroup V] (e : (Line p × Multiplicative V) ≃* (G ⧸ frattini G))

private theorem image_conditions (E : Subgroup G)
    (himage : E.map (QuotientGroup.mk' (frattini G)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative V))).range) :
    (¬ E ≤ frattini G) ∧ E ≤ preimageLine e := by
  let q := QuotientGroup.mk' (frattini G)
  have hn : ¬ E ≤ frattini G := by
    intro hle
    have hb : E.map q = ⊥ := (Subgroup.map_eq_bot_iff E).2 (by simpa only [q, QuotientGroup.ker_mk'] using! hle)
    obtain ⟨r, hr⟩ := exists_ne (1 : Line p)
    have hm : e (r,1) ∈ E.map q := himage ▸ ⟨r, rfl⟩
    have h1 : e (r,1) = 1 := Subgroup.mem_bot.1 (hb ▸ hm)
    have h2 : (r,(1 : Multiplicative V)) = 1 := e.injective (h1.trans e.map_one.symm)
    exact hr (congrArg Prod.fst h2)
  have heF : E ≤ preimageLine e := by
    intro x hx
    have hm := Subgroup.mem_map_of_mem q hx
    rw [show E.map q = _ from himage] at hm
    obtain ⟨r, hr⟩ := hm
    exact (mem_preimageLine e x).2 ⟨r, hr.symm⟩
  exact ⟨hn,heF⟩

theorem complement_H1_rank_le_one_of_socle_le [Finite G] (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G) (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G)
    (himage : E.map (QuotientGroup.mk' (frattini G)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative V))).range) :
    finrank (ZMod p) (H1 (restrictRep (MonoidHom.inr (Line p) (Multiplicative V))
      (fixedLineRep (frattiniCoefficients e)))) ≤ 1 := by
  obtain ⟨hn,heF⟩ := image_conditions e E himage
  rw [← fixedLine_H1_eq]
  exact MannPeriodic.LineImplementers.frattini_H1_rank_le_one_of_socle_le _ p hG hSoc cap E hE hn (frattini_le_preimageLine e) heF

theorem complement_H1_zero_of_moves_of_socle_le [Finite G] (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G) (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G)
    (himage : E.map (QuotientGroup.mk' (frattini G)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative V))).range)
    (hmove : ¬ elementaryCenter (frattini G) p ≤ Subgroup.centralizer (preimageLine e : Set G)) :
    finrank (ZMod p) (H1 (restrictRep (MonoidHom.inr (Line p) (Multiplicative V))
      (fixedLineRep (frattiniCoefficients e)))) = 0 := by
  obtain ⟨hn,heF⟩ := image_conditions e E himage
  exact (fixedLine_H1_eq e).symm.trans (MannPeriodic.LineImplementers.frattini_H1_zero_of_moves_of_socle_le (preimageLine e) p
    hG hSoc cap E hE hn (frattini_le_preimageLine e) heF (himage.trans (image_preimageLine e).symm) hmove)

theorem complement_H1_zero_of_moves [Finite G] (hp₂ : p ≠ 2) (hG : IsPGroup p G)
    (hAut : IsPGroup p (MulAut G)) (cap : RankCap p G) (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G)
    (himage : E.map (QuotientGroup.mk' (frattini G)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative V))).range)
    (hmove : ¬ elementaryCenter (frattini G) p ≤ Subgroup.centralizer (preimageLine e : Set G)) :
    finrank (ZMod p) (H1 (restrictRep (MonoidHom.inr (Line p) (Multiplicative V))
      (fixedLineRep (frattiniCoefficients e)))) = 0 :=
  complement_H1_zero_of_moves_of_socle_le e hG (elementaryCenter_le_frattini hp₂ hG hAut) cap E hE himage hmove

theorem exists_generator_lift_of_complement_H1_pos_of_socle_le [Finite G] (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G) (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G)
    (himage : E.map (QuotientGroup.mk' (frattini G)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative V))).range)
    (hpos : 0 < finrank (ZMod p) (H1 (restrictRep (MonoidHom.inr (Line p) (Multiplicative V))
      (fixedLineRep (frattiniCoefficients e))))) (r : Line p) :
    ∃ x : G, x ∈ E ∧ x ^ p = 1 ∧ (∀ y ∈ frattini G, Commute x y) ∧
      QuotientGroup.mk' (frattini G) x = e (r,1) := by
  obtain ⟨hn,heF⟩ := image_conditions e E himage
  rw [← fixedLine_H1_eq e] at hpos
  have him := MannPeriodic.LineImplementers.centralizer_image_eq_of_H1_pos_of_socle_le (preimageLine e) p hG hSoc cap E hE hn
    (frattini_le_preimageLine e) heF hpos
  have hval : e (r,1) ∈ (E ⊓ Subgroup.centralizer (frattini G : Set G)).map (QuotientGroup.mk' (frattini G)) := by
    rw [him, himage]
    exact ⟨r,rfl⟩
  obtain ⟨x,hx,hg⟩ := hval
  exact ⟨x, hx.1, hE.1.1 x hx.1, fun y hy => (Subgroup.mem_centralizer_iff.mp hx.2 y hy).symm, hg⟩

variable [Module (ZMod p) V]

theorem frattiniCenter_le_of_coordinates [Finite G] [Nontrivial V] [FiniteDimensional (ZMod p) V]
    (hodd : 2 < p) (hG : IsPGroup p G) (hAut : IsPGroup p (MulAut G)) (cap : RankCap p G)
    (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G)
    (himage : E.map (QuotientGroup.mk' (frattini G)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative V))).range) :
    elementaryCenter (frattini G) p ≤ E := by
  apply FrattiniLineBounds.frattiniCenter_le_maximum_of_moving_acyclic hodd hG hAut cap ⟨E,hE⟩ e himage
  rintro ⟨g,hg,b,hb⟩
  apply complement_H1_zero_of_moves e (by omega) hG hAut cap E hE himage
  intro hfixed
  have hm := Subgroup.mem_map_of_mem (QuotientGroup.mk' (frattini G)) hg
  rw [himage] at hm
  obtain ⟨r, hr⟩ := hm
  have hf := (mem_preimageLine e g).2 ⟨r,hr.symm⟩
  exact hb (Subgroup.mem_centralizer_iff.mp (hfixed b.property) g hf)

theorem frattiniCenter_le_every_maximum [Finite G] (hodd : 2 < p)
    (hG : IsPGroup p G) (hAut : IsPGroup p (MulAut G)) (cap : RankCap p G) (E : Subgroup G)
    (hE : E ∈ MaximumElementaryAt p G) : elementaryCenter (frattini G) p ≤ E := by
  by_cases hinside : E ≤ frattini G
  · exact StrictTransport.elementaryCenter_le_maximum hE hinside
  let q := QuotientGroup.mk' (frattini G)
  let L := E.map q
  by_cases htop : L = ⊤
  · have hpre := Subgroup.comap_map_eq q E
    change L.comap q = E ⊔ q.ker at hpre
    rw [htop, Subgroup.comap_top, show q.ker = frattini G from QuotientGroup.ker_mk' _] at hpre
    rw [frattini_nongenerating hpre.symm]
    exact le_top
  have hne : L ≠ ⊥ := by
    intro hb
    exact hinside (by simpa only [q, QuotientGroup.ker_mk'] using! (Subgroup.map_eq_bot_iff E).1 hb)
  have hdvd := FrattiniImage.card_frattini_image_dvd_prime (by omega) hG hAut cap E hE
  have hcard : Nat.card L = p := ((Nat.dvd_prime (Fact.out : Nat.Prime p)).1 hdvd).resolve_left
    ((Subgroup.one_lt_card_iff_ne_bot L).2 hne).ne'
  obtain ⟨C, hC, ε, hε⟩ := LineCoordinates.exists_frattini_line_coordinates hG L hcard htop
  letI : Nontrivial C := hC
  exact frattiniCenter_le_of_coordinates ε hodd hG hAut cap E hE hε

end MannPeriodic.LineComparison
end

namespace MannPeriodic.TwoFixedLine
open Subgroup MannOdd MannOdd.RelativeCocycles MannOdd.Transport
open MannOdd.StrictTransport MannOdd.OuterQuotient
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

structure FixedLine (p : ℕ) (G : Type) [Group G] [Finite G] where
  detected : Subgroup G
  maximum : detected ∈ MaximumElementaryAt p G
  outside : ¬ detected ≤ frattini G
  common : CommonLine.CommonImage p (frattini G)
  fixed : elementaryCenter (frattini G) p ≤ centralizer (detected : Set G)

omit hp in

theorem coefficients_le_maximum (line : FixedLine p G)
    (K : Subgroup G) (hK : K ∈ MaximumElementaryAt p G) :
    elementaryCenter (frattini G) p ≤ K := by
  by_cases hinside : K ≤ frattini G
  · exact elementaryCenter_le_maximum hK hinside
  let q := QuotientGroup.mk' (frattini G)
  have hzero (H : Subgroup G) (hH : ¬ H ≤ frattini G) : H.map q ≠ ⊥ := by
    intro h
    apply hH
    simpa only [q, QuotientGroup.ker_mk'] using! (Subgroup.map_eq_bot_iff H).mp h
  have hmap := line.common K hK line.detected line.maximum (hzero K hinside)
    (hzero line.detected line.outside)
  intro b hb
  apply mem_maximum_of_commuting hK hb.2.2
  intro y hy
  obtain ⟨e, he, hy'⟩ := hmap ▸ Subgroup.mem_map_of_mem q hy
  have hk : e⁻¹ * y ∈ frattini G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (e⁻¹ * y) = 1
    rw [map_mul, map_inv, hy', inv_mul_cancel]
  have hbe : Commute b e := (Subgroup.mem_centralizer_iff.mp (line.fixed hb) e he).symm
  simpa only [mul_inv_cancel_left] using! hbe.mul_right (hb.2.1 _ hk)

theorem root_mem_maximum (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G)
    (line : FixedLine p G) (K : Subgroup G) (hK : K ∈ MaximumElementaryAt p G)
    (z : G) (hz : z ∈ upperCentralSeries G 2) (hpow : z ^ p = 1) : z ∈ K :=
  CommonLine.root_mem_of_common_image _ (coefficients_le_maximum line) line.common
    (fun E hE => Nat.le_of_dvd hp.out.pos
      (FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hG hSoc cap E hE))
    K hK z hpow (CommonLine.zTwo_root_centralizes_frattini z hz hpow)

variable (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G)

omit hp [Finite G] in
private theorem fixes_frattini : fixesPointwise (LineDetection.shearSubgroup hSoc) (frattini G) := by
  rintro _ ⟨f,rfl⟩ x hx
  change (f (QuotientGroup.mk' (frattini G) x) : G) * x = x
  have hq : QuotientGroup.mk' (frattini G) x = 1 := (QuotientGroup.eq_one_iff x).2 hx
  rw [hq, map_one, Subgroup.coe_one, one_mul]

omit hp [Finite G] in
private theorem shear_centralizes : LineDetection.shearSubgroup hSoc ≤
    centralizer (innerAut G : Set (MulAut G)) := by
  rintro _ ⟨f,rfl⟩
  apply (mem_centralizer_inner_iff _).mpr
  intro x
  let u := f (QuotientGroup.mk' (frattini G) x)
  change (u : G) * x * x⁻¹ ∈ center G
  rw [mul_assoc, mul_inv_cancel, mul_one]
  exact mem_center_iff.mpr (fun y => (u.property.2.1 y (mem_top y)).eq.symm)

omit hp [Finite G] in
private theorem shear_elementary : IsElementaryAt p (LineDetection.shearSubgroup hSoc) := by
  constructor
  · rintro _ ⟨f,rfl⟩
    exact CentralCharacters.shear_pow_eq_one _ _
      (fun u => mem_center_iff.mpr fun x => (u.property.2.1 x (mem_top x)).eq.symm)
      (fun u => (QuotientGroup.eq_one_iff _).2 (hSoc u.property)) p
      (fun u => Subtype.ext u.property.2.2) f
  · rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
    exact ((Commute.all f g).map _).eq

omit hp [Finite G] in
private theorem commutes_inner (K : Subgroup G) :
    ∀ d ∈ LineDetection.shearSubgroup hSoc, ∀ c ∈ K.map MulAut.conj, Commute d c := by
  rintro d hd _ ⟨x, _, rfl⟩
  exact (Subgroup.mem_centralizer_iff.mp (shear_centralizes hSoc hd) _ ⟨x,rfl⟩).symm

theorem fixed_line_matching (hG : IsPGroup p G) (cap : RankCap p G)
    (line : FixedLine p G) (K : Subgroup G) (hK : K ∈ MaximumElementaryAt p G)
    {x : G} (hx : x ∈ frattini G) (hpow : x ^ p = 1)
    (hc : MulAut.conj x ∈ LineDetection.shearSubgroup hSoc ⊔ K.map MulAut.conj) : x ∈ K := by
  let M := LineDetection.shearSubgroup hSoc
  change MulAut.conj x ∈ ((M ⊔ K.map MulAut.conj : Subgroup (MulAut G)) : Set _) at hc
  rw [coe_sup_of_commuting M _ (commutes_inner hSoc K)] at hc
  obtain ⟨d, hd, _, ⟨y, hy, rfl⟩, he⟩ := hc
  have hdiff : MulAut.conj (x * y⁻¹) ∈ M := by
    rw [map_mul, map_inv, ← he, mul_assoc, mul_inv_cancel, mul_one]
    exact hd
  have hz : x * y⁻¹ ∈ upperCentralSeries G 2 :=
    (CommonLine.conj_mem_centralizer_iff _).mp (shear_centralizes hSoc hdiff)
  have hzx : Commute (x * y⁻¹) x :=
    mul_inv_eq_iff_eq_mul.mp (fixes_frattini hSoc _ hdiff x hx)
  have hxy : Commute x y⁻¹ := by
    simpa only [inv_mul_cancel_left] using! ((Commute.refl x).inv_right.mul_right hzx.symm)
  have hzpow : (x * y⁻¹) ^ p = 1 := by
    rw [hxy.mul_pow, hpow, inv_pow, hK.1.1 y hy, inv_one, one_mul]
  have hzK := root_mem_maximum hG hSoc cap line K hK _ hz hzpow
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using! K.mul_mem hzK hy

theorem shear_product_maximum (hG : IsPGroup p G) (cap : RankCap p G)
    (line : FixedLine p G) (K : Subgroup G) (hK : K ∈ MaximumElementaryAt p G) :
    LineDetection.shearSubgroup hSoc ⊔ K.map MulAut.conj ∈ MaximumElementaryAt p (MulAut G) := by
  obtain ⟨D,hDM,hd,hc,hfaithful,horder,_⟩ :=
    LineDetection.exists_detecting_shears_of_socle_le hG hSoc cap line.detected line.maximum line.outside
  have hdis : D ⊓ K.map MulAut.conj = ⊥ := by
    apply eq_bot_iff.mpr
    rintro a ⟨ha, x, hx, rfl⟩
    have hz := (CommonLine.conj_mem_centralizer_iff x).mp (shear_centralizes hSoc (hDM ha))
    have hxD := root_mem_maximum hG hSoc cap line line.detected line.maximum x hz (hK.1.1 x hx)
    have htriv := MannOdd.LineDetection.detects_inner_intersection D line.detected line.maximum.1 hfaithful
    exact htriv ▸ (show MulAut.conj x ∈ D ⊓ line.detected.map MulAut.conj from ⟨ha, x, hxD, rfl⟩)
  have hsmall := LineDetection.maximum_product_of_disjoint cap D hd hc horder K hK hdis
  have hle : D ⊔ K.map MulAut.conj ≤ LineDetection.shearSubgroup hSoc ⊔ K.map MulAut.conj :=
    sup_le_sup_right hDM _
  exact ⟨elementary_sup_of_commuting (shear_elementary hSoc) (elementary_map _ hK.1)
    (commutes_inner hSoc K), fun B hB => (hsmall.2 B hB).trans (Subgroup.card_le_of_le hle)⟩

theorem fixed_trace_reflects (hG : IsPGroup p G) (hAut : IsPGroup p (MulAut G))
    (cap : RankCap p G) (line : FixedLine p G) {E F : Subgroup G}
    (hE : E ∈ MaximumElementaryAt p G) (hF : F ∈ MaximumElementaryAt p G)
    (h : (LineDetection.shearSubgroup hSoc ⊔ E.map MulAut.conj) ⊓ frattini (MulAut G) =
         (LineDetection.shearSubgroup hSoc ⊔ F.map MulAut.conj) ⊓ frattini (MulAut G)) :
    E ⊓ frattini G = F ⊓ frattini G := by
  have hmap {x : G} (hx : x ∈ frattini G) : MulAut.conj x ∈ frattini (MulAut G) := by
    rw [frattini_eq_modP_ker hAut]
    change PeriodicAutomorphismSequences.Elementary.modPProjection p (MulAut G) (MulAut.conj x) = 1
    rw [← ElementaryQuotients.generatorMap_projection, show PeriodicAutomorphismSequences.Elementary.modPProjection p G x = 1
      from frattini_le_modP_ker hx, map_one]
  have recov (K L : Subgroup G) (hK : K ∈ MaximumElementaryAt p G) (hL : L ∈ MaximumElementaryAt p G)
      (hh : (LineDetection.shearSubgroup hSoc ⊔ K.map MulAut.conj) ⊓ frattini (MulAut G) ≤
            (LineDetection.shearSubgroup hSoc ⊔ L.map MulAut.conj) ⊓ frattini (MulAut G)) :
      K ⊓ frattini G ≤ L ⊓ frattini G := by
    intro x hx
    have hi := hh (show MulAut.conj x ∈ (LineDetection.shearSubgroup hSoc ⊔ K.map MulAut.conj) ⊓
      frattini (MulAut G) from ⟨Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ hx.1), hmap hx.2⟩)
    exact ⟨fixed_line_matching hSoc hG cap line L hL hx.2 (hK.1.1 x hx.1) hi.1, hx.2⟩
  exact le_antisymm (recov E F hE hF h.le) (recov F E hF hE h.ge)

end MannPeriodic.TwoFixedLine

namespace MannPeriodic.TwoInvolutions
open Subgroup MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Thompson
variable {G : Type*} [Group G]

private theorem inv_of_sq {x : G} (hx : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using! hx)

theorem rotation_cosets {x y : G} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hg : closure ({x, y} : Set G) = ⊤) (g : G) :
    g ∈ zpowers (x * y) ∨ g * x ∈ zpowers (x * y) := by
  let R := zpowers (x * y)
  have hxx : x * x = 1 := (pow_two x).symm.trans hx
  have hyx : y * x ∈ R := by
    simpa only [mul_inv_rev, inv_of_sq hx, inv_of_sq hy] using! R.inv_mem (mem_zpowers (x*y))
  have step (a s : G) (hs : s ∈ ({x, y} : Set G))
      (ha : a ∈ R ∨ a * x ∈ R) : a * s ∈ R ∨ a * s * x ∈ R := by
    rcases Set.mem_insert_iff.mp hs with rfl | hh
    · rcases ha with h | h
      · right; simpa only [mul_assoc, hxx, mul_one] using! h
      · exact Or.inl h
    · rw [Set.mem_singleton_iff.mp hh]
      rcases ha with h | h
      · exact Or.inr (by simpa only [mul_assoc] using! R.mul_mem h hyx)
      · left
        have he : a * x * (x * y) = a * y := by
          rw [← mul_assoc, mul_assoc a x x, hxx, mul_one]
        exact he ▸ R.mul_mem h (mem_zpowers (x*y))
  apply closure_induction_right (s := ({x, y} : Set G))
    (p := fun a _ => a ∈ R ∨ a * x ∈ R) (Or.inl R.one_mem)
    (fun a _ s hs => step a s hs) ?_ (hg.ge (mem_top g))
  intro a _ s hs ha
  have he : s⁻¹ = s := by
    rcases Set.mem_insert_iff.mp hs with rfl | hh
    · exact inv_of_sq hx
    · exact Set.mem_singleton_iff.mp hh ▸ inv_of_sq hy
  rw [he]
  exact step a s hs ha

theorem frattini_le_rotations {x y : G} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hg : closure ({x, y} : Set G) = ⊤) : frattini G ≤ zpowers (x * y) := by
  let R := zpowers (x*y)
  by_cases ht : R = ⊤
  · change frattini G ≤ R
    rw [ht]; exact le_top
  apply frattini_le_coatom
  apply SetLike.isCoatom_iff.mpr
  refine ⟨ht, ?_⟩
  intro H g hRH hgR hgH
  have hgx := (rotation_cosets hx hy hg g).resolve_left hgR
  have hxH : x ∈ H := by simpa using! H.mul_mem (H.inv_mem hgH) (hRH hgx)
  have hyH : y ∈ H := by simpa using! H.mul_mem (H.inv_mem hxH) (hRH (mem_zpowers (x*y)))
  apply top_unique
  rw [← hg, closure_le]
  simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using! And.intro hxH hyH

theorem cyclic_frattini_of_two_involutions {x y : G}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hg : closure ({x, y} : Set G) = ⊤) :
    IsCyclic (frattini G) := by
  letI : IsCyclic (zpowers (x * y)) := (zpowers (x * y)).isCyclic_iff_exists_zpowers_eq.mpr ⟨_,rfl⟩
  exact Subgroup.isCyclic_of_le (frattini_le_rotations hx hy hg)

theorem cyclic_normal_killed_two_le_center [Finite G] (B : Subgroup G) [B.Normal]
    [IsCyclic B] (hpow : KilledBy 2 B) : B ≤ center G := by
  obtain ⟨z,hz⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := B)).mp inferInstance
  have hdiv : Nat.card B ∣ 2 := hz ▸ orderOf_dvd_of_pow_eq_one
    (show z ^ 2 = 1 from Subtype.ext (hpow z z.property))
  rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
  · rw [B.eq_bot_of_card_eq h]
    exact bot_le
  obtain ⟨w, _, hu⟩ := (Nat.card_eq_two_iff' (1 : B)).mp h
  intro b hb
  by_cases he : b = 1
  · exact he ▸ (center G).one_mem
  apply mem_center_iff.mpr
  intro g
  let b' : B := ⟨b,hb⟩
  let c : B := MulAut.conjNormal g b'
  have hb' : b' ≠ 1 := fun hh => he (congrArg Subtype.val hh)
  have hc : c ≠ 1 := by
    intro hh
    exact he ((MulAut.conj g).injective ((congrArg Subtype.val hh).trans (MulAut.conj g).map_one.symm))
  have hs := congrArg Subtype.val ((hu c hc).trans (hu b' hb').symm)
  change g * b * g⁻¹ = b at hs
  exact (mul_inv_eq_iff_eq_mul.mp hs)

theorem frattini_socle_le_center_of_two_involutions [Finite G] {x y : G}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hg : closure ({x, y} : Set G) = ⊤) :
    elementaryCenter (frattini G) 2 ≤ center G := by
  letI := cyclic_frattini_of_two_involutions hx hy hg
  letI := Subgroup.isCyclic_of_le (elementaryCenter_le (frattini G) 2)
  exact cyclic_normal_killed_two_le_center _ (fun _ h => h.2.2)

theorem pair_generates_of_small_order [Finite G] {x y : G} (hcard : Nat.card G ≤ 4)
    (hx : x ≠ 1) (hy : y ≠ 1) (hne : x ≠ y) : closure ({x,y} : Set G) = ⊤ := by
  let H := closure ({x,y} : Set G)
  let a : H := ⟨x,Subgroup.subset_closure (Set.mem_insert x _)⟩
  let b : H := ⟨y,Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  letI : Fintype H := Fintype.ofFinite H
  have h3 : 2 < Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.two_lt_card_iff.mpr ⟨a,b,1,fun e => hne (congrArg Subtype.val e),
      fun e => hx (congrArg Subtype.val e),fun e => hy (congrArg Subtype.val e)⟩
  change H = ⊤
  by_contra ht
  have hi := H.one_lt_index_of_ne_top ht
  have hm := Nat.mul_le_mul (show 2 ≤ H.index from hi) (show 3 ≤ Nat.card H from h3)
  rw [H.index_mul_card] at hm
  omega

theorem generate_of_distinct_heads [Finite G] (hcard : Nat.card (G ⧸ frattini G) ≤ 4)
    {x y : G} (hxF : x ∉ frattini G) (hyF : y ∉ frattini G)
    (hne : QuotientGroup.mk' (frattini G) x ≠ QuotientGroup.mk' (frattini G) y) :
    closure ({x,y} : Set G) = ⊤ := by
  let q := QuotientGroup.mk' (frattini G)
  have hqx : q x ≠ 1 := fun he => hxF ((QuotientGroup.eq_one_iff x).mp he)
  have hqy : q y ≠ 1 := fun he => hyF ((QuotientGroup.eq_one_iff y).mp he)
  have htop := pair_generates_of_small_order hcard hqx hqy hne
  let H := closure ({x,y} : Set G)
  have hmap : H.map q = ⊤ := by
    apply top_unique
    rw [← htop, closure_le]
    have hxH : x ∈ H := Subgroup.subset_closure (Set.mem_insert x _)
    have hyH : y ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simpa only [Set.insert_subset_iff,Set.singleton_subset_iff] using!
      And.intro (mem_map_of_mem q hxH) (mem_map_of_mem q hyH)
  have hb := congrArg (Subgroup.comap q) hmap
  rw [Subgroup.comap_map_eq, Subgroup.comap_top, QuotientGroup.ker_mk'] at hb
  exact frattini_nongenerating hb

theorem same_head_of_moving_socle [Finite G] (hcard : Nat.card (G ⧸ frattini G) ≤ 4)
    (hmove : ¬ elementaryCenter (frattini G) 2 ≤ center G)
    {x y : G} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hxF : x ∉ frattini G) (hyF : y ∉ frattini G) :
    QuotientGroup.mk' (frattini G) x = QuotientGroup.mk' (frattini G) y := by
  by_contra hne
  exact hmove (frattini_socle_le_center_of_two_involutions hx hy
    (generate_of_distinct_heads hcard hxF hyF hne))

theorem common_nonzero_frattini_image [Finite G] (hcard : Nat.card (G ⧸ frattini G) ≤ 4)
    (hmove : ¬ elementaryCenter (frattini G) 2 ≤ center G)
    {E F : Subgroup G} (hE : KilledBy 2 E) (hF : KilledBy 2 F)
    (he : ¬ E ≤ frattini G) (hf : ¬ F ≤ frattini G) :
    E.map (QuotientGroup.mk' (frattini G)) = F.map (QuotientGroup.mk' (frattini G)) := by
  let q := QuotientGroup.mk' (frattini G)
  have incl (A B : Subgroup G) (ha : KilledBy 2 A) (hb : KilledBy 2 B)
      (hout : ¬ B ≤ frattini G) : A.map q ≤ B.map q := by
    obtain ⟨y,hyB,hy⟩ := not_le_iff_exists_mem_notMem.mp hout
    rintro _ ⟨x,hx,rfl⟩
    by_cases h : x ∈ frattini G
    · rw [show q x = 1 from (QuotientGroup.eq_one_iff x).mpr h]
      exact (B.map q).one_mem
    · exact ⟨y,hyB,(same_head_of_moving_socle hcard hmove (ha _ hx) (hb _ hyB) h hy).symm⟩
  exact le_antisymm (incl E F hE hF hf) (incl F E hF hE he)

private theorem commute_of_three_squares {x y : G}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hxy : (x*y)^2 = 1) :
    Commute x y := by
  have h := inv_of_sq hxy
  simp only [mul_inv_rev,inv_of_sq hx,inv_of_sq hy] at h
  exact h.symm

theorem equal_outside_maxima_of_index_two [Finite G]
    (W : Subgroup G) (hW : IsElementaryAt 2 W)
    (hi : W.relIndex (thompson 2 G) = 2)
    {E F : Subgroup G} (hE : E ∈ MaximumElementaryAt 2 G) (hF : F ∈ MaximumElementaryAt 2 G)
    (he : ¬ E ≤ W) (hf : ¬ F ≤ W) : E = F := by
  let J := thompson 2 G
  have hprod {a b : G} (ha : a ∈ J) (hb : b ∈ J) (haW : a ∉ W) (hbW : b ∉ W) :
      a*b ∈ W := by
    change (⟨a,ha⟩ : J) * ⟨b,hb⟩ ∈ W.subgroupOf J
    exact (mul_mem_iff_of_index_two hi).mpr ⟨fun h => (haW h).elim,fun h => (hbW h).elim⟩
  obtain ⟨z,hz,hzW⟩ := not_le_iff_exists_mem_notMem.mp he
  obtain ⟨t,ht,htW⟩ := not_le_iff_exists_mem_notMem.mp hf
  have commute_out (a : G) (ha : a ∈ E) (b : G) (hb : b ∈ F) (haW : a ∉ W) (hbW : b ∉ W) :
      Commute a b := commute_of_three_squares (hE.1.1 _ ha) (hF.1.1 _ hb)
        (hW.1 _ (hprod (maximum_le hE ha) (maximum_le hF hb) haW hbW))
  have hle : E ≤ F := by
    intro a ha
    apply MannOdd.StrictTransport.mem_maximum_of_commuting hF (hE.1.1 _ ha)
    intro b hb
    by_cases haW : a ∈ W
    · by_cases hbW : b ∈ W
      · exact hW.2 _ haW _ hbW
      · have h1 : Commute a (z*b) := hW.2 _ haW _ (hprod (maximum_le hE hz) (maximum_le hF hb) hzW hbW)
        have h2 : Commute a z := hE.1.2 _ ha _ hz
        simpa only [inv_mul_cancel_left] using! h2.inv_right.mul_right h1
    · by_cases hbW : b ∈ W
      · have h1 : Commute b (t*a) := hW.2 _ hbW _ (hprod (maximum_le hF ht) (maximum_le hE ha) htW haW)
        have h2 : Commute b t := hF.1.2 _ hb _ ht
        have h3 := h2.inv_right.mul_right h1
        exact (show Commute b a by simpa only [inv_mul_cancel_left] using! h3).symm
      · exact commute_out _ ha _ hb haW hbW
  exact Subgroup.eq_of_le_of_card_ge hle (hE.2 _ hF.1)

theorem characteristic_outside_maximum_of_index_two [Finite G]
    (W : Subgroup G) [W.Characteristic] (hW : IsElementaryAt 2 W)
    (hi : W.relIndex (thompson 2 G) = 2)
    {E : Subgroup G} (hE : E ∈ MaximumElementaryAt 2 G) (he : ¬ E ≤ W) : E.Characteristic := by
  apply Subgroup.characteristic_iff_map_eq.mpr
  intro α
  apply equal_outside_maxima_of_index_two W hW hi (maximum_map α hE) hE _ he
  intro hm
  apply he
  rw [← (characteristic_iff_map_eq.mp (inferInstance : W.Characteristic)) α] at hm
  exact (Subgroup.map_le_map_iff_of_injective α.injective).mp hm

theorem frattini_relIndex_thompson_of_moving_socle [Finite G]
    (hcard : Nat.card (G ⧸ frattini G) ≤ 4) (hmove : ¬ elementaryCenter (frattini G) 2 ≤ center G)
    {E : Subgroup G} (hE : E ∈ MaximumElementaryAt 2 G) (hout : ¬ E ≤ frattini G) :
    (frattini G).relIndex (thompson 2 G) = 2 := by
  let q := QuotientGroup.mk' (frattini G)
  obtain ⟨x,hxE,hx⟩ := not_le_iff_exists_mem_notMem.mp hout
  let L := zpowers (q x)
  have hin : (thompson 2 G).map q ≤ L := by
    apply Subgroup.map_le_iff_le_comap.mpr
    apply sSup_le
    intro F hF y hy
    change q y ∈ L
    by_cases hyF : y ∈ frattini G
    · rw [show q y = 1 from (QuotientGroup.eq_one_iff y).mpr hyF]
      exact L.one_mem
    · rw [show q y = q x from same_head_of_moving_socle hcard hmove
        (hF.1.1 _ hy) (hE.1.1 _ hxE) hyF hx]
      exact mem_zpowers _
  have heq : (thompson 2 G).map q = L :=
    le_antisymm hin (zpowers_le.mpr (mem_map_of_mem q (maximum_le hE hxE)))
  have hker : q.ker = frattini G := QuotientGroup.ker_mk' _
  rw [← hker, relIndex_ker, heq, Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [← map_pow,hE.1.1 _ hxE,map_one])
    (fun he => hx ((QuotientGroup.eq_one_iff x).mp he))

theorem frattini_eq_of_small_elementary_kernel [Finite G] (W : Subgroup G)
    (hw : W ≤ frattini G) (hb : elementaryCenter (frattini G) 2 ≤ W)
    (hsize : Nat.card W ≤ Nat.card (elementaryCenter (frattini G) 2))
    (hc : centralizer (W : Set G) ≤ W) : frattini G = W := by
  have eqB := Subgroup.eq_of_le_of_card_ge hb hsize
  apply le_antisymm _ hw
  intro g hg
  apply hc
  intro b hbW
  have hbB : b ∈ elementaryCenter (frattini G) 2 := eqB.symm ▸ hbW
  exact hbB.2.1 g hg

theorem moving_thompson_index_two [Finite G] (W : Subgroup G)
    (hcard : Nat.card (G ⧸ frattini G) ≤ 4) (hmove : ¬ elementaryCenter (frattini G) 2 ≤ center G)
    (hw : W ≤ frattini G) (hb : elementaryCenter (frattini G) 2 ≤ W)
    (hB : 8 ≤ Nat.card (elementaryCenter (frattini G) 2)) (hc : centralizer (W : Set G) ≤ W)
    {E : Subgroup G} (hE : E ∈ MaximumElementaryAt 2 G) (hout : ¬ E ≤ frattini G)
    (hdich : W.relIndex (thompson 2 G) = 2 ∨ Nat.card W ≤ 8) :
    W.relIndex (thompson 2 G) = 2 := by
  rcases hdich with done | hsmall
  · exact done
  · rw [← frattini_eq_of_small_elementary_kernel W hw hb (hsmall.trans hB) hc]
    exact frattini_relIndex_thompson_of_moving_socle hcard hmove hE hout

theorem characteristic_outside_maximum_of_moving_dichotomy [Finite G] (W : Subgroup G)
    (hW : W ∈ MaximumElementaryAt 2 G) (hw : W ≤ frattini G)
    (hunique : ∀ F ∈ MaximumElementaryAt 2 G, F ≤ frattini G → F = W)
    (hcard : Nat.card (G ⧸ frattini G) ≤ 4) (hmove : ¬ elementaryCenter (frattini G) 2 ≤ center G)
    (hb : elementaryCenter (frattini G) 2 ≤ W)
    (hB : 8 ≤ Nat.card (elementaryCenter (frattini G) 2)) (hc : centralizer (W : Set G) ≤ W)
    (hdich : W.relIndex (thompson 2 G) = 2 ∨ Nat.card W ≤ 8)
    {E : Subgroup G} (hE : E ∈ MaximumElementaryAt 2 G) (hout : ¬ E ≤ frattini G) :
    E.Characteristic := by
  letI : W.Characteristic := Subgroup.characteristic_iff_map_eq.mpr fun α =>
    hunique _ (maximum_map α hW) ((Subgroup.map_mono hw).trans
      (Subgroup.characteristic_iff_map_eq.mp (inferInstance : (frattini G).Characteristic) α).le)
  have hi := moving_thompson_index_two W hcard hmove hw hb hB hc hE hout hdich
  exact characteristic_outside_maximum_of_index_two W hW.1 hi hE (fun h => hout (h.trans hw))

end MannPeriodic.TwoInvolutions

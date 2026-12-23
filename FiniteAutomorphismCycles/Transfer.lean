import FiniteAutomorphismCycles.MovingLines

/-! Transfer regular characters and compare the kernels of the iterated inner maps. -/

open scoped IsMulCommutative

open scoped commutatorElement

noncomputable section
namespace MannTwo.RegularCharacter
open CategoryTheory Module groupCohomology MannOdd.Restriction
universe u
variable {k H Q : Type u} [Field k] [Group H] [Group Q]

abbrev quotientFunctions (π : H →* Q) := restrictRep π (cofree k Q k)

private theorem char_mul (χ : cocycles₁ (Rep.trivial k Q k)) (x y : Q) :
    χ (x*y) = χ y + χ x := (mem_cocycles₁_iff _).mp χ.property x y

variable (π : H →* Q) (N : Rep k H) (i : quotientFunctions (k := k) π ⟶ N)
variable (q : N ⟶ Rep.trivial k H k)

private theorem exists_displacement (hi : Function.Injective i.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap) (n : N) :
    ∃ η : cocycles₁ (quotientFunctions (k := k) π), ∀ g, i.hom (η g) = N.ρ g n - n := by
  have hη (g : H) : N.ρ g n - n ∈ LinearMap.range i.hom.toLinearMap := by
    erw [hex, LinearMap.mem_ker, map_sub, Rep.hom_comm_apply]
    exact sub_self _
  choose f hf using hη
  change ∀ g, i.hom (f g) = N.ρ g n - n at hf
  refine ⟨⟨f, (mem_cocycles₁_iff _).mpr ?_⟩, hf⟩
  intro g h
  apply hi
  rw [map_add, Rep.hom_comm_apply, hf, hf, hf, map_sub, map_mul]
  change N.ρ g (N.ρ h n) - n = (N.ρ g (N.ρ h n) - N.ρ g n) + (N.ρ g n - n)
  abel

private def liftCocycle (n : N) (η : cocycles₁ (quotientFunctions (k := k) π))
    (hη : ∀ g, i.hom (η g) = N.ρ g n - n) (χ : cocycles₁ (Rep.trivial k Q k)) :
    cocycles₁ N := by
  let f (g : H) : quotientFunctions (k := k) π := fun x => η g x * χ (x * π g)
  have hf (g h : H) : f (g*h) = χ (π h) • η g +
      (quotientFunctions (k := k) π).ρ g (f h) + f g := by
    funext x
    have hc : η (g*h) x = η h (x * π g) + η g x :=
      congrFun ((mem_cocycles₁_iff _).mp η.property g h) x
    change η (g*h) x * χ (x * π (g*h)) =
      χ (π h) * η g x + η h (x * π g) * χ ((x * π g) * π h) + η g x * χ (x * π g)
    rw [hc, π.map_mul g h, ← mul_assoc x (π g) (π h), char_mul χ (x * π g) (π h)]
    ring
  refine ⟨fun g => χ (π g) • n + i.hom (f g), (mem_cocycles₁_iff _).mpr ?_⟩
  intro g h
  have hn : N.ρ g n = i.hom (η g) + n := (eq_sub_iff_add_eq.mp (hη g)).symm
  rw [π.map_mul g h, char_mul, add_smul, hf, map_add, map_add, map_smul, Rep.hom_comm_apply,
    map_add, map_smul, hn, smul_add]
  abel

private theorem liftCocycle_projects
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap) (n : N) (hn : q.hom n = 1)
    (η : cocycles₁ (quotientFunctions (k := k) π)) (hη : ∀ g, i.hom (η g) = N.ρ g n - n)
    (χ : cocycles₁ (Rep.trivial k Q k)) (g : H) :
    q.hom (liftCocycle π N i n η hη χ g) = χ (π g) := by
  have hq0 (v : quotientFunctions (k := k) π) : q.hom (i.hom v) = 0 :=
    (LinearMap.mem_ker.mp (hex ▸ (show i.hom v ∈ LinearMap.range i.hom.toLinearMap from ⟨v, rfl⟩)))
  change q.hom (χ (π g) • n + i.hom (show quotientFunctions (k := k) π from fun x => η g x * χ (x * π g))) = _
  rw [map_add, map_smul, hn, hq0, add_zero]
  exact mul_one _

theorem exists_lift (hi : Function.Injective i.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    (hq : Function.Surjective q.hom)
    (χ : cocycles₁ (Rep.trivial k Q k)) :
    ∃ z : cocycles₁ N, ∀ g, q.hom (z g) = χ (π g) := by
  obtain ⟨n, hn⟩ := hq 1
  obtain ⟨η, hη⟩ := exists_displacement π N i q hi hex n
  exact ⟨liftCocycle π N i n η hη χ, liftCocycle_projects π N i q hex n hn η hη χ⟩

theorem character_card_le_H1 [Finite H] [Finite N]
    (hπ : Function.Surjective π) (hi : Function.Injective i.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap) (hq : Function.Surjective q.hom) :
    Nat.card (cocycles₁ (Rep.trivial k Q k)) ≤ Nat.card (H1 N) := by
  classical
  letI : Finite (H1 N) := Finite.of_surjective (H1π N) ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  choose z hz using exists_lift π N i q hi hex hq
  apply Nat.card_le_card_of_injective (fun χ => H1π N (z χ))
  intro χ ψ he
  change H1π N (z χ) = H1π N (z ψ) at he
  have hzero : H1π N (z χ - z ψ) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨a, ha⟩ := (H1π_eq_zero_iff _).mp hzero
  apply cocycles₁_ext
  intro x
  obtain ⟨g,rfl⟩ := hπ x
  have hg := congrArg q.hom (congrFun ha g)
  change q.hom (N.ρ g a - a) = q.hom (z χ g - z ψ g) at hg
  rw [map_sub, Rep.hom_comm_apply, map_sub, hz, hz] at hg
  change q.hom a - q.hom a = χ (π g) - ψ (π g) at hg
  rw [sub_self] at hg
  exact sub_eq_zero.mp hg.symm

theorem four_le_character_card {Q : Type} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) (hnc : ¬ IsCyclic Q) :
    4 ≤ Nat.card (cocycles₁ (Rep.trivial (ZMod 2) Q (ZMod 2))) := by
  let k := ZMod 2
  let V := Additive (PeriodicAutomorphismSequences.Elementary.modPAbelianization 2 Q)
  let projection := PeriodicAutomorphismSequences.Elementary.modPProjection 2 Q
  let character (f : V →ₗ[k] k) : cocycles₁ (Rep.trivial k Q k) :=
    ⟨fun x => f (Additive.ofMul (projection x)), (mem_cocycles₁_iff _).mpr (by
      intro x y
      change f (Additive.ofMul (projection (x*y))) = f (Additive.ofMul (projection y)) +
        f (Additive.ofMul (projection x))
      rw [map_mul]
      exact (f.map_add (Additive.ofMul (projection x)) (Additive.ofMul (projection y))).trans (add_comm _ _))⟩
  have hinj : Function.Injective character := by
    intro f g he
    apply LinearMap.ext
    intro v
    obtain ⟨x,hx⟩ := PeriodicAutomorphismSequences.Elementary.modPProjection_surjective 2 Q v.toMul
    have h := congrArg (fun c : cocycles₁ (Rep.trivial k Q k) => c x) he
    change f (Additive.ofMul (projection x)) = g (Additive.ofMul (projection x)) at h
    simpa only [projection, hx] using! h
  have hdim : 2 ≤ finrank k V := by
    by_contra! small
    exact hnc (PeriodicAutomorphismSequences.Elementary.isCyclic_of_modP_finrank_le_one 2 hQ (show finrank k V ≤ 1 from by omega))
  have hc : Nat.card (V →ₗ[k] k) = 2 ^ finrank k V := by
    rw [Module.natCard_eq_pow_finrank (K := k), Module.finrank_linearMap, finrank_self, Nat.mul_one, show Nat.card k = 2 from Nat.card_zmod 2]
  calc
    4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ finrank k V := Nat.pow_le_pow_right (by decide) hdim
    _ = Nat.card (V →ₗ[k] k) := hc.symm
    _ ≤ _ := Nat.card_le_card_of_injective character hinj

theorem four_le_H1_of_noncyclic_quotient {H Q : Type} [Group H] [Group Q] [Finite H] [Finite Q]
    (π : H →* Q) (N : Rep (ZMod 2) H) [Finite N] (hQ : IsPGroup 2 Q) (hnc : ¬ IsCyclic Q)
    (i : quotientFunctions (k := ZMod 2) π ⟶ N) (q : N ⟶ Rep.trivial (ZMod 2) H (ZMod 2))
    (hπ : Function.Surjective π) (hi : Function.Injective i.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap) (hq : Function.Surjective q.hom) :
    4 ≤ Nat.card (H1 N) :=
  (four_le_character_card hQ hnc).trans (character_card_le_H1 π N i q hπ hi hex hq)

private theorem quotient_line {H : Type} [Group H] {T N : Rep (ZMod 2) H}
    [FiniteDimensional (ZMod 2) N] (i : T ⟶ N)
    (hcod : finrank (ZMod 2) (N ⧸ LinearMap.range i.hom.toLinearMap) = 1) :
    ∃ q : N ⟶ Rep.trivial (ZMod 2) H (ZMod 2), Function.Surjective q.hom ∧
      LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap := by
  let C := quotientRange i
  letI : FiniteDimensional (ZMod 2) C :=
    inferInstanceAs (FiniteDimensional (ZMod 2) (N ⧸ LinearMap.range i.hom.toLinearMap))
  let e : C ≃ₗ[ZMod 2] ZMod 2 := LinearEquiv.ofFinrankEq _ _ (hcod.trans (finrank_self _).symm)
  have e1 (a : ZMod 2) (ha : a ≠ 0) : a = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) a ha
  let j : C ⟶ Rep.trivial (ZMod 2) H (ZMod 2) := {
    hom'.toLinearMap := e.toLinearMap
    hom'.isIntertwining' := fun g => by
      ext c
      change e (C.ρ g c) = e c
      by_cases hz : c = 0
      · simp [hz]
      · have hn : C.ρ g c ≠ 0 := by
          intro he
          have h : C.ρ g⁻¹ (C.ρ g c) = c := by
            change (C.ρ g⁻¹ * C.ρ g) c = c
            rw [← map_mul, inv_mul_cancel, map_one]
            rfl
          rw [he, map_zero] at h
          exact hz h.symm
        exact (e1 _ (fun h => hn (e.map_eq_zero_iff.mp h))).trans
          (e1 _ (fun h => hz (e.map_eq_zero_iff.mp h))).symm }
  let proj := quotientRangeMap i
  refine ⟨proj ≫ j, e.surjective.comp (quotientRangeMap_surjective i), ?_⟩
  ext v
  have h := congrArg (fun S : Submodule (ZMod 2) N => v ∈ S) (quotientRangeMap_exact i)
  change (v ∈ LinearMap.range i.hom.toLinearMap) = (proj.hom v = 0) at h
  change (v ∈ LinearMap.range i.hom.toLinearMap) ↔ e (proj.hom v) = 0
  rw [h, e.map_eq_zero_iff]

open Subgroup MannOdd.Transport MannOdd.StrictTransport MannOdd.RelativeCocycles

theorem four_le_central_socle_of_regular_hyperplane {P Q : Type}
    [Group P] [Finite P] [Group Q] [Finite Q] (hQ : IsPGroup 2 Q) (hnc : ¬ IsCyclic Q)
    (X : Subgroup P) [X.Normal] (cap : MannPeriodic.RankCap 2 P) (E : MaximumElementaryAt 2 P)
    (hEX : E.val ≤ X) (π : (P ⧸ X) →* Q) (hπ : Function.Surjective π)
    (i : quotientFunctions (k := ZMod 2) π ⟶ relativeRepresentation X 2)
    (hi : Function.Injective i.hom)
    (hcod : finrank (ZMod 2) ((relativeRepresentation X 2) ⧸ LinearMap.range i.hom.toLinearMap) = 1) :
    4 ≤ Nat.card (elementaryCenter (⊤ : Subgroup P) 2) := by
  obtain ⟨q,hq,hex⟩ := quotient_line i hcod
  have hlow := four_le_H1_of_noncyclic_quotient π (relativeRepresentation X 2) hQ hnc i q hπ hi hex hq
  have hhigh := MannPeriodic.SmallDefect.relative_cohomology_order_bound 2
    (fun K A hA => cap K.val K.property A hA) X E.val hEX
    (elementaryCenter_le_maximum E.property hEX) E.property.1 E
  exact hlow.trans (Nat.le_of_mul_le_mul_left hhigh Nat.card_pos)

end MannTwo.RegularCharacter
end

noncomputable section
namespace MannTwo.RegularTrace
open CategoryTheory Module Subgroup MannOdd MannOdd.Transport MannOdd.StrictTransport
open MannOdd.RelativeCocycles MannOdd.Restriction MannTwo.TraceGeometry MannTwo.MovingMaximum
open MannTwo.RegularCharacter
variable {P : Type} [Group P] [Finite P]

omit [Finite P] in
private theorem lower_socle {C J : Subgroup P}
    (hCJ : C ≤ J) (hTC : elementaryCenter J 2 ≤ C) :
    elementaryCenter J 2 ≤ elementaryCenter C 2 :=
  fun _ hz => ⟨hTC hz, fun c hc => hz.2.1 c (hCJ hc), hz.2.2⟩

theorem index_two_extra_root (C : Subgroup P) [C.Normal]
    (hCJ : C ≤ Thompson.thompson 2 P) (hTC : elementaryCenter (Thompson.thompson 2 P) 2 ≤ C)
    (hindex : Nat.card ((Thompson.thompson 2 P).map (QuotientGroup.mk' C)) = 2)
    (hextra : ¬ elementaryCenter C 2 ≤ elementaryCenter (Thompson.thompson 2 P) 2) :
    (∃ E ∈ MaximumElementaryAt 2 P, E ≤ C) ∧
      Nat.card (elementaryCenter C 2) = 2 * Nat.card (elementaryCenter (Thompson.thompson 2 P) 2) := by
  let J := Thompson.thompson 2 P
  let T := elementaryCenter J 2
  let N := elementaryCenter C 2
  let q := QuotientGroup.mk' C
  have hTN : T ≤ N := lower_socle hCJ hTC
  have hJC : ¬ J ≤ C := by
    intro hj
    have he : J.map q = ⊥ := (map_eq_bot_iff J).mpr
      (by simpa only [q, QuotientGroup.ker_mk'] using! hj)
    change Nat.card (J.map q) = 2 at hindex
    rw [he, show Nat.card (⊥ : Subgroup (P ⧸ C)) = 1 from Nat.card_unique] at hindex
    omega
  obtain ⟨E,hE,hout⟩ : ∃ E ∈ MaximumElementaryAt 2 P, ¬ E ≤ C := by
    by_contra! hin
    exact hJC (sSup_le hin)
  have hEJ : E ≤ J := Thompson.maximum_le hE
  have hsz : Nat.card (E.map q) ≤ 2 := (card_le_of_le (map_mono hEJ)).trans_eq hindex
  have hn : E.map q ≠ ⊥ := fun hh => hout
    (by simpa only [q, QuotientGroup.ker_mk'] using! (map_eq_bot_iff E).mp hh)
  have hsz' : Nat.card (E.map q) = 2 := le_antisymm hsz ((one_lt_card_iff_ne_bot _).mpr hn)
  have hEq : E.map q = J.map q :=
    eq_of_le_of_card_ge (map_mono hEJ) (hindex.trans hsz'.symm).le
  have hgen : E ⊔ C = J := by
    have h := generated_over_kernel q hEJ hEq.ge
    rw [show q.ker = C from QuotientGroup.ker_mk' C, show J ⊓ C = C from inf_eq_right.mpr hCJ] at h
    exact h
  have hTE : T ≤ E := elementaryCenter_le_maximum hE hEJ
  have hNT : N ⊓ E = T := by
    apply le_antisymm _ (le_inf hTN hTE)
    intro z hz
    have hcen : J ≤ centralizer ({z} : Set P) := by
      rw [← hgen]
      exact sup_le
        (fun a ha => mem_centralizer_singleton_iff.mpr (hE.1.2 _ ha _ hz.2))
        (fun a ha => mem_centralizer_singleton_iff.mpr (hz.1.2.1 a ha).symm.eq)
    exact ⟨hCJ hz.1.1, fun a ha =>
      (show Commute a z from mem_centralizer_singleton_iff.mp (hcen ha)).symm, hz.1.2.2⟩
  have hNE : ¬ N ≤ E := fun hh => hextra ((le_inf le_rfl hh).trans hNT.le)
  let D := E ⊓ C
  let R := N ⊔ D
  have hR : R ∈ MaximumElementaryAt 2 P := inside_replacement C E hE hsz (fun _ => hNE)
  have hRC : R ≤ C := sup_le (elementaryCenter_le C 2) inf_le_right
  have hend : Nat.card R = Nat.card E := le_antisymm (hE.2 _ hR.1) (hR.2 _ hE.1)
  have hDr : N ⊓ D = T :=
    le_antisymm ((inf_le_inf_left N (show D ≤ E from inf_le_left)).trans hNT.le)
      (le_inf hTN (le_inf hTE hTC))
  have hcomm (n : P) (hn : n ∈ N) (d : P) (hd : d ∈ D) : Commute n d := hn.2.1 _ hd.2
  have hc := card_sup_mul_card_inf N D (le_normalizer_of_commuting hcomm)
  change Nat.card R * Nat.card ↥(N ⊓ D) = Nat.card N * Nat.card D at hc
  have hED : 2 * Nat.card D = Nat.card E := hsz' ▸ RelativeRestriction.card_quotient_image_mul_inf C E
  rw [hDr, hend, ← hED] at hc
  refine ⟨⟨R, hR, hRC⟩, ?_⟩
  change Nat.card N = 2 * Nat.card T
  refine Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card D from Nat.card_pos) ?_
  exact hc.symm.trans (by ac_rfl)

def nextQuotient {C J : Subgroup P} [C.Normal] [J.Normal] (h : C ≤ J) :
    (P ⧸ C) →* (P ⧸ J) :=
  QuotientGroup.lift C (QuotientGroup.mk' J) (by simpa only [QuotientGroup.ker_mk'] using! h)

omit [Finite P] in
theorem nextQuotient_surjective {C J : Subgroup P} [C.Normal] [J.Normal] (h : C ≤ J) :
    Function.Surjective (nextQuotient h) := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective J x
  exact ⟨QuotientGroup.mk' C g,rfl⟩

private abbrev k := ZMod 2

def includeCoefficient {C J : Subgroup P} [C.Normal] [J.Normal] (hCJ : C ≤ J)
    (hTN : elementaryCenter J 2 ≤ elementaryCenter C 2) :
    restrictRep (nextQuotient hCJ) (relativeRepresentation J 2) ⟶ relativeRepresentation C 2 where
  hom'.toLinearMap := ((Subgroup.inclusion hTN).toAdditive.toZModLinearMap 2)
  hom'.isIntertwining' := fun g => by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective C g
    rfl

def inflHom {H Q : Type} [Group H] [Group Q] (π : H →* Q)
    {T N : Rep k Q} (f : T ⟶ N) : restrictRep π T ⟶ restrictRep π N where
  hom'.toLinearMap := f.hom.toLinearMap
  hom'.isIntertwining' := fun g => f.hom.isIntertwining' (π g)

private theorem card_pow (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    Nat.card V = 2 ^ finrank k V := by
  rw [Module.natCard_eq_pow_finrank (K := k), show Nat.card k = 2 from Nat.card_zmod 2]

theorem socle_eq_at_index_two (hP : IsPGroup 2 P) (cap : MannPeriodic.RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ Thompson.thompson 2 P))
    (hU : Nat.card (elementaryCenter (⊤ : Subgroup P) 2) ≤ 2)
    (reg : cofree k (P ⧸ Thompson.thompson 2 P) k ⟶ relativeRepresentation (Thompson.thompson 2 P) 2)
    (hreg : Function.Bijective reg.hom)
    (C : Subgroup P) [C.Normal] (hCJ : C ≤ Thompson.thompson 2 P)
    (hTC : elementaryCenter (Thompson.thompson 2 P) 2 ≤ C)
    (hindex : Nat.card ((Thompson.thompson 2 P).map (QuotientGroup.mk' C)) = 2) :
    elementaryCenter C 2 = elementaryCenter (Thompson.thompson 2 P) 2 := by
  let J := Thompson.thompson 2 P
  let T := elementaryCenter J 2
  let N := relativeRepresentation C 2
  have hTN : T ≤ elementaryCenter C 2 := lower_socle hCJ hTC
  apply le_antisymm _ hTN
  by_contra hextra
  obtain ⟨⟨E,hE,hEC⟩,hsize⟩ := index_two_extra_root C hCJ hTC hindex hextra
  let π := nextQuotient hCJ
  let i : quotientFunctions (k := k) π ⟶ N := inflHom π reg ≫ includeCoefficient hCJ hTN
  have hi : Function.Injective i.hom := (Subgroup.inclusion_injective hTN).comp hreg.injective
  let S := LinearMap.range i.hom.toLinearMap
  have hcS : Nat.card S = Nat.card T :=
    (Nat.card_congr (LinearEquiv.ofInjective i.hom.toLinearMap hi).toEquiv).symm.trans
      (Nat.card_congr (Equiv.ofBijective reg.hom hreg))
  have hpow : 2 ^ finrank k N = 2 ^ (finrank k S + 1) := by
    rw [pow_succ, ← card_pow N, ← card_pow S, hcS, Nat.mul_comm]
    exact hsize
  have hdim := Nat.pow_right_injective (by decide : 1 < 2) hpow
  have hqty := S.finrank_quotient_add_finrank
  have hcod : finrank k (N ⧸ S) = 1 := by omega
  have h4 := four_le_central_socle_of_regular_hyperplane (hP.to_quotient J) hnc
    C cap ⟨E,hE⟩ hEC π (nextQuotient_surjective hCJ) i hi hcod
  omega

private theorem scalarRegular_of_H1_zero {Q : Type} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) (A : Rep k Q) [FiniteDimensional k A]
    (hfixed : finrank k A.ρ.invariants = 1) (hH1 : finrank k (groupCohomology.H1 A) = 0) :
    ∃ j : cofree k Q k ⟶ A, Function.Bijective j.hom := by
  obtain ⟨f,hf⟩ := LineLifting.cofree_of_H1_zero hQ A hH1
  let v : A.ρ.invariants ≃ₗ[k] k := LinearEquiv.ofFinrankEq _ _ (hfixed.trans (finrank_self _).symm)
  let c : A ≃ₗ[k] (Q → A.ρ.invariants) := LinearEquiv.ofBijective f.hom.toLinearMap hf
  let e : A ≃ₗ[k] (Q → k) := c.trans (LinearEquiv.piCongrRight fun _ : Q => v)
  have act (g : Q) (a : A) : e (A.ρ g a) = (cofree k Q k).ρ g (e a) := by
    funext x
    change v ((f.hom (A.ρ g a)) x) = v ((f.hom a) (x*g))
    rw [Rep.hom_comm_apply]
    rfl
  let j : cofree k Q k ⟶ A := {
    hom'.toLinearMap := e.symm.toLinearMap
    hom'.isIntertwining' := fun g => by
      ext a
      change e.symm ((cofree k Q k).ρ g a) = A.ρ g (e.symm a)
      apply e.injective
      erw [e.apply_symm_apply, act, e.apply_symm_apply] }
  exact ⟨j,e.symm.bijective⟩

theorem regular_model (hP : IsPGroup 2 P)
    (hU : Nat.card (elementaryCenter (⊤ : Subgroup P) 2) = 2)
    (hH1 : finrank (ZMod 2) (groupCohomology.H1 (Thompson.thompsonRep 2 P)) = 0) :
    ∃ f : cofree (ZMod 2) (P ⧸ Thompson.thompson 2 P) (ZMod 2) ⟶ Thompson.thompsonRep 2 P,
      Function.Bijective f.hom := by
  let J := Thompson.thompson 2 P
  let A := relativeRepresentation J 2
  have hUle : elementaryCenter (⊤ : Subgroup P) 2 ≤ J := Thompson.centralRoots_le_thompson
  have hu := (card_relative_invariants_eq_card_elementaryCenter J 2 hUle).trans hU
  have hd : finrank k A.ρ.invariants = 1 := Nat.pow_right_injective (by decide : 1 < 2)
    (show (2 : ℕ) ^ finrank k A.ρ.invariants = 2 ^ 1 from (card_pow _).symm.trans (hu.trans (pow_one _).symm))
  exact scalarRegular_of_H1_zero (hP.to_quotient J) A hd hH1

theorem socle_eq_of_acyclic_thompson (hP : IsPGroup 2 P) (cap : MannPeriodic.RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ Thompson.thompson 2 P))
    (hU : Nat.card (elementaryCenter (⊤ : Subgroup P) 2) = 2)
    (hH1 : finrank (ZMod 2) (groupCohomology.H1 (Thompson.thompsonRep 2 P)) = 0)
    (C : Subgroup P) [C.Normal] (hCJ : C ≤ Thompson.thompson 2 P)
    (hTC : elementaryCenter (Thompson.thompson 2 P) 2 ≤ C)
    (hindex : Nat.card ((Thompson.thompson 2 P).map (QuotientGroup.mk' C)) = 2) :
    elementaryCenter C 2 = elementaryCenter (Thompson.thompson 2 P) 2 := by
  obtain ⟨f,hf⟩ := regular_model hP hU hH1
  exact socle_eq_at_index_two hP cap hnc hU.le f hf C hCJ hTC hindex

theorem invariant_character_root_mem (hP : IsPGroup 2 P) (cap : MannPeriodic.RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ Thompson.thompson 2 P))
    (hU : Nat.card (elementaryCenter (⊤ : Subgroup P) 2) = 2)
    (hH1 : finrank (ZMod 2) (groupCohomology.H1 (Thompson.thompsonRep 2 P)) = 0)
    (x : P) (hx : x ∈ Thompson.thompson 2 P) (hx2 : x ^ 2 = 1)
    (χ : Thompson.thompson 2 P →* elementaryCenter (⊤ : Subgroup P) 2)
    (hχ : ∀ j, (χ j : P) = ⁅x,(j : P)⁆)
    (hnormal : (Thompson.thompson 2 P ⊓ centralizer ({x} : Set P)).Normal) :
    x ∈ elementaryCenter (Thompson.thompson 2 P) 2 := by
  let J := Thompson.thompson 2 P
  let T := elementaryCenter J 2
  let C := J ⊓ centralizer ({x} : Set P)
  letI : C.Normal := hnormal
  have hCJ : C ≤ J := inf_le_left
  have hTC : T ≤ C := fun t ht => ⟨ht.1,mem_centralizer_singleton_iff.mpr (ht.2.1 x hx).eq⟩
  by_cases hall : J ≤ C
  · exact ⟨hx, fun j hj => (show Commute j x from mem_centralizer_singleton_iff.mp (hall hj).2).symm, hx2⟩
  let q := QuotientGroup.mk' C
  let f := q.comp J.subtype
  have hr : f.range = J.map q := by
    ext b
    exact ⟨fun ⟨j,h⟩ => ⟨j.val,j.property,h⟩, fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩
  have hk : f.ker = χ.ker := by
    ext j
    change (q j.val = 1) ↔ χ j = 1
    constructor
    · intro hj0
      have hj : (j : P) ∈ C := (QuotientGroup.eq_one_iff (j : P)).mp hj0
      apply Subtype.ext
      change (χ j : P) = 1
      rw [hχ, commutatorElement_eq_one_iff_mul_comm]
      exact (mem_centralizer_singleton_iff.mp hj.2).symm
    · intro hj
      apply (QuotientGroup.eq_one_iff (j : P)).mpr
      refine ⟨j.property, mem_centralizer_singleton_iff.mpr ?_⟩
      have he : ⁅x,j.val⁆ = 1 := (hχ j).symm.trans (congrArg Subtype.val hj)
      exact (commutatorElement_eq_one_iff_mul_comm.mp he).symm
  have hle : Nat.card (J.map q) ≤ 2 := by
    rw [← hr, ← Subgroup.index_ker f, hk, Subgroup.index_ker]
    exact (Nat.card_le_card_of_injective χ.range.subtype χ.range.subtype_injective).trans_eq hU
  have hn : J.map q ≠ ⊥ := fun he =>
    hall (by simpa only [q, QuotientGroup.ker_mk'] using! (map_eq_bot_iff J).mp he)
  have hc2 := le_antisymm hle ((one_lt_card_iff_ne_bot _).mpr hn)
  have hs := socle_eq_of_acyclic_thompson hP cap hnc hU hH1 C hCJ hTC hc2
  apply hs.le
  exact ⟨⟨hx,mem_centralizer_singleton_iff.mpr rfl⟩,
    fun j hj => (show Commute j x from mem_centralizer_singleton_iff.mp hj.2).symm,hx2⟩

theorem regular_involution_mem (hP : IsPGroup 2 P) (cap : MannPeriodic.RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ Thompson.thompson 2 P))
    (hU : Nat.card (elementaryCenter (⊤ : Subgroup P) 2) = 2)
    (hH1 : finrank (ZMod 2) (groupCohomology.H1 (Thompson.thompsonRep 2 P)) = 0)
    (x : P) (hx : x ∈ Thompson.thompson 2 P) (hx2 : x ^ 2 = 1)
    (hAll : ∀ g : P, ⁅x,g⁆ ∈ elementaryCenter (Thompson.thompson 2 P) 2)
    (hJoin : ∀ j ∈ Thompson.thompson 2 P, ⁅x,j⁆ ∈ elementaryCenter (⊤ : Subgroup P) 2) :
    x ∈ elementaryCenter (Thompson.thompson 2 P) 2 := by
  let J := Thompson.thompson 2 P
  let χ : J →* elementaryCenter (⊤ : Subgroup P) 2 := {
    toFun := fun j => ⟨⁅x,(j : P)⁆,hJoin j j.property⟩
    map_one' := Subtype.ext (commutatorElement_one_right x)
    map_mul' := fun a b => by
      apply Subtype.ext
      change ⁅x,(a : P) * (b : P)⁆ = ⁅x,(a : P)⁆ * ⁅x,(b : P)⁆
      have comm : Commute (a : P) ⁅x,(b : P)⁆ := ((hJoin _ b.property).2.1 a.val (mem_top _)).symm
      calc
        _ = ⁅x,(a : P)⁆ * ((a : P) * ⁅x,(b : P)⁆ * (a : P)⁻¹) := by group
        _ = _ := by rw [comm.eq, mul_assoc ⁅x,(b : P)⁆, mul_inv_cancel, mul_one] }
  apply invariant_character_root_mem hP cap hnc hU hH1 x hx hx2 χ (fun _ => rfl)
  refine ⟨?_⟩
  intro c hc g
  have hmem : g*c*g⁻¹ ∈ J := (inferInstance : J.Normal).conj_mem c hc.1 g
  refine ⟨hmem, mem_centralizer_singleton_iff.mpr ?_⟩
  let a := MulAut.conj x
  let t := ⁅x,g⁆
  have hag : a g = t*g := by change x*g*x⁻¹ = ⁅x,g⁆ * g; group
  have hac : a c = c := by
    change x*c*x⁻¹ = c
    rw [← mem_centralizer_singleton_iff.mp hc.2, mul_assoc, mul_inv_cancel, mul_one]
  have hm : a (g*c*g⁻¹) = g*c*g⁻¹ := by
    rw [map_mul, map_mul, map_inv, hag, hac]
    calc
      _ = t * (g*c*g⁻¹) * t⁻¹ := by group
      _ = _ := by rw [((hAll g).2.1 _ hmem).eq, mul_assoc, mul_inv_cancel, mul_one]
  exact (mul_inv_eq_iff_eq_mul.mp hm).symm

end MannTwo.RegularTrace
end

namespace MannPeriodic.Residual
open MannOdd MannOdd.Transport MannOdd.StrictTransport MannOdd.RelativeCocycles Subgroup
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [Finite P]

omit [Finite P] [Fact p.Prime] in
private theorem elementaryCenter_self :
    elementaryCenter (T p P) p = T p P := by
  apply le_antisymm (elementaryCenter_le _ _)
  intro t ht
  exact ⟨ht,fun x hx => ht.2.1 x hx.1,ht.2.2⟩

omit [Finite P] [Fact p.Prime] in
private theorem relativeGroup_le :
    relativeGroup (J p P) p ≤ relativeGroup (T p P) p := by
  intro a ha
  obtain ⟨hf,hd⟩ := (mem_relativeGroup_iff _ _ _).mp ha
  exact (mem_relativeGroup_iff _ _ _).mpr
    ⟨fun t ht => hf t ht.1,fun g => (elementaryCenter_self (p := p) (P := P)).symm ▸ hd g⟩

private theorem disjoint_of_prime_order {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (b : G) (hb : orderOf b = p) (hbH : b ∉ H) :
    Disjoint H (zpowers b) := by
  let B := zpowers b
  letI : Fact (Nat.card B).Prime := ⟨((Nat.card_zpowers b).trans hb).symm ▸ Fact.out⟩
  have hne : H.subgroupOf B ≠ ⊤ := by
    intro ht
    exact hbH (show (⟨b,mem_zpowers b⟩ : B) ∈ H.subgroupOf B from ht ▸ mem_top _)
  have hz := (H.subgroupOf B).eq_bot_or_eq_top_of_prime_card.resolve_right hne
  apply disjoint_iff_inf_le.mpr
  rintro x ⟨hx,hy⟩
  have hm : (⟨x,hy⟩ : B) ∈ H.subgroupOf B := hx
  rw [hz] at hm
  exact congrArg Subtype.val (show (⟨x,hy⟩ : B) = 1 from hm)

noncomputable def liftedActorsOfAutomorphism (β : MulAut P) (L : Subgroup P)
    (hLU : L ≤ U p P) (hL : Nat.card L = p)
    (hfix : ∀ t ∈ T p P, β t = t) (hdisp : ∀ x : P, β x * x⁻¹ ∈ T p P)
    (hjoin : ∀ j ∈ J p P, β j * j⁻¹ ∈ L)
    (hmoves : ∃ j ∈ J p P, β j ≠ j)
    (hsize : Nat.card (relativeGroup (J p P) p) * p = Nat.card (T p P)) :
    LiftedActors p P := by
  let F := relativeGroup (J p P) p
  let B := zpowers β
  let D := F ⊔ B
  have hβ : β ∈ relativeGroup (T p P) p :=
    (mem_relativeGroup_iff _ _ _).mpr ⟨hfix,fun x => (elementaryCenter_self (p := p) (P := P)).symm ▸ hdisp x⟩
  have hbF : β ∉ F := by
    obtain ⟨j,hj,hm⟩ := hmoves
    exact fun h => hm (((mem_relativeGroup_iff _ _ _).mp h).1 j hj)
  have hb : orderOf β = p := orderOf_eq_prime (relativeGroup_pow_eq_one _ p hβ)
    (fun he => hbF (he ▸ F.one_mem))
  have hD : D ≤ relativeGroup (T p P) p := sup_le relativeGroup_le (zpowers_le.mpr hβ)
  have hcomm (a : MulAut P) (ha : a ∈ F) (b : MulAut P) (hb' : b ∈ B) : Commute a b :=
    relativeGroup_commute _ _ (hD (mem_sup_left ha)) (hD (mem_sup_right hb'))
  have hcard : Nat.card D = Nat.card (T p P) := by
    have h := card_sup_mul_card_inf F B (le_normalizer_of_commuting hcomm)
    have hi : F ⊓ B = ⊥ := (disjoint_of_prime_order F β hb hbF).eq_bot
    rw [hi, Subgroup.card_bot, Nat.mul_one, Nat.card_zpowers, hb] at h
    exact h.trans hsize
  have hinner : (T p P).map MulAut.conj ≤ F := by
    have hi := relativeGroup_inf_innerImage (J p P) (T p P) p (elementaryCenter_le _ _) le_rfl
      (fun _ ht => ht.2.2)
    exact hi ▸ inf_le_left
  have hLT : L ≤ T p P := by
    intro x hx
    have h := hLU hx
    exact ⟨Thompson.centralRoots_le_thompson h, fun y _ => h.2.1 y (mem_top _), h.2.2⟩
  refine ⟨D, ⟨fun _ ha => relativeGroup_pow_eq_one _ p (hD ha),
    fun _ ha _ hb' => (relativeGroup_commute _ p (hD ha) (hD hb')).eq⟩,
    hcard, hinner.trans le_sup_left, fun a ha x => ?_, L,hLU,hL,fun a ha j hj => ?_⟩
  · have h := ((mem_relativeGroup_iff (T p P) p a).mp (hD ha)).2 x
    exact (elementaryCenter_le _ _) h
  · change a ∈ ((F ⊔ B : Subgroup (MulAut P)) : Set _) at ha
    rw [coe_sup_of_commuting F B hcomm] at ha
    obtain ⟨f,hf,b,hb',rfl⟩ := ha
    obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hb'
    let d := β j * j⁻¹
    have hd : d ∈ L := hjoin j hj
    have hfd : f d = d := ((mem_relativeGroup_iff _ _ _).mp hf).1 d (hLT hd).1
    have hfj : f j = j := ((mem_relativeGroup_iff _ _ _).mp hf).1 j hj
    have hbD : β d = d := hfix d (hLT hd)
    have hβj : β j = d * j := by simp [d,mul_assoc]
    have hpow (n : ℕ) : (β ^ n) j = d ^ n * j := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ']
        change β ((β ^ n) j) = _
        calc
          _ = d ^ n * β j := by rw [ih, map_mul, map_pow, hbD]
          _ = d ^ n * (d * j) := congrArg (fun x => d ^ n * x) hβj
          _ = _ := by
            rw [pow_succ d n]
            exact (mul_assoc (d ^ n) d j).symm
    change f ((β ^ n) j) * j⁻¹ ∈ L
    rw [hpow, map_mul, map_pow, hfd, hfj, mul_assoc, mul_inv_cancel, mul_one]
    exact L.pow_mem hd n

end MannPeriodic.Residual

noncomputable section
namespace MannTwo.RegularTransfer
open Module groupCohomology Subgroup MannOdd MannOdd.Transport MannOdd.StrictTransport
open MannOdd.RelativeCocycles MannPeriodic MannPeriodic.Residual MannTwo.TraceGeometry
open scoped Pointwise
variable {P : Type} [Group P] [Finite P]

omit [Finite P] in
private def joinCharacter (A : LiftedActors 2 P) (a : MulAut P) (ha : a ∈ A.D) :
    J 2 P →* U 2 P where
  toFun j := ⟨a j.val * j.val⁻¹, A.central (A.onJoin a ha j.val j.property)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' j l := by
    apply Subtype.ext
    let u := a l.val * l.val⁻¹
    have hu := A.central (A.onJoin a ha l.val l.property)
    have h : Commute j.val⁻¹ u := (hu.2.1 j.val⁻¹ (mem_top _)).symm
    change a (j.val*l.val) * (j.val*l.val)⁻¹ = (a j.val*j.val⁻¹)*u
    rw [map_mul, mul_inv_rev]
    calc
      _ = a j.val * u * j.val⁻¹ := by dsimp [u]; group
      _ = _ := by rw [mul_assoc, ← h.eq, ← mul_assoc]

omit [Finite P] in
private theorem invariant_character (A : LiftedActors 2 P) (a : MulAut P) (ha : a ∈ A.D)
    (g : P) (j : J 2 P) :
    joinCharacter A a ha (MulAut.conjNormal g j) = joinCharacter A a ha j := by
  apply Subtype.ext
  let u := a j.val * j.val⁻¹
  let t := a g*g⁻¹
  let v := g*j.val*g⁻¹
  have hg : a g = t*g := by simp [t,mul_assoc]
  have hj : a j.val = u*j.val := by simp [u,mul_assoc]
  have hm : v ∈ J 2 P := (inferInstance : (J 2 P).Normal).conj_mem _ j.property g
  have hc : Commute t v := (A.displacement a ha g).2.1 _ hm
  have hcu : Commute (t*g) u := ((A.central (A.onJoin a ha _ j.property)).2.1 _ (mem_top _)).symm
  change a (g*j.val*g⁻¹) * v⁻¹ = u
  rw [map_mul, map_mul, map_inv, hg, hj]
  calc
    _ = ((t*g)*u)*j.val*(t*g)⁻¹*v⁻¹ := by group
    _ = u*(t*v*t⁻¹)*v⁻¹ := by rw [hcu.eq]; dsimp [v]; group
    _ = u := by rw [hc.eq, mul_assoc v, mul_inv_cancel, mul_one, mul_assoc, mul_inv_cancel, mul_one]

theorem fixes_trace (hP : IsPGroup 2 P) (A : LiftedActors 2 P) (a : MulAut P) (ha : a ∈ A.D)
    (x : P) (hx : x ∈ traceSubgroup (J 2 P)) : a x = x := by
  let χ := joinCharacter A a ha
  have hker : traceSubgroup (J 2 P) ≤ χ.ker.map (J 2 P).subtype := by
    apply sup_le
    · apply map_mono
      have hf := map_frattini_le (hP.to_subgroup (J 2 P)) (hP.to_subgroup (U 2 P)) χ
      rw [elementary_frattini_eq_bot (p := 2)] at hf
      exact (Subgroup.map_eq_bot_iff _).mp (le_bot_iff.mp hf)
    · apply commutator_le.mpr
      intro g _ j hj
      let b : J 2 P := ⟨j,hj⟩
      refine ⟨MulAut.conjNormal g b*b⁻¹, ?_, rfl⟩
      change χ (MulAut.conjNormal g b*b⁻¹) = 1
      rw [map_mul, map_inv, show χ (MulAut.conjNormal g b) = χ b from invariant_character A a ha g b,
        mul_inv_cancel]
  obtain ⟨j,hj,rfl⟩ := hker hx
  apply mul_inv_eq_one.mp
  exact congrArg Subtype.val (show χ j = 1 from hj)

omit [Finite P] in
theorem commutes_inner (A : LiftedActors 2 P)
    (a : MulAut P) (ha : a ∈ A.D) (j : P) (hj : j ∈ J 2 P) :
    Commute a (MulAut.conj j) := by
  change a * MulAut.conj j = MulAut.conj j * a
  ext v
  change a (j*v*j⁻¹) = j*a v*j⁻¹
  rw [map_mul, map_mul, map_inv]
  let u := a j*j⁻¹
  have hu := A.central (A.onJoin a ha j hj)
  have hc : Commute u (j*a v*j⁻¹) := hu.2.1 _ (mem_top _)
  rw [show a j = u*j by simp [u,mul_assoc]]
  calc
    _ = u*(j*a v*j⁻¹)*u⁻¹ := by group
    _ = _ := mul_inv_eq_iff_eq_mul.mpr hc.eq

private def centerKernel : ((center P).subgroupOf (T 2 P)) ≃ U 2 P where
  toFun x := ⟨x.1.1, mem_top _, fun y _ => (mem_center_iff.mp x.2 y).symm, x.1.2.2.2⟩
  invFun x := ⟨⟨x.1, Thompson.centralRoots_le_thompson x.2,
    fun y _ => x.2.2.1 y (mem_top _), x.2.2.2⟩,
    mem_center_iff.mpr (fun y => (x.2.2.1 y (mem_top _)).symm.eq)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem inner_root (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank (ZMod 2) (H1 (Thompson.thompsonRep 2 P)) = 0)
    (A : LiftedActors 2 P) {x : P} (hx : x ∈ J 2 P) (hx2 : x^2 = 1)
    (ha : MulAut.conj x ∈ A.D) : x ∈ T 2 P :=
  RegularTrace.regular_involution_mem hP cap hnc hU hH x hx hx2
    (A.displacement _ ha) (fun j hj => A.central (A.onJoin _ ha j hj))

theorem maximum_product (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank (ZMod 2) (H1 (Thompson.thompsonRep 2 P)) = 0)
    (A : LiftedActors 2 P) (E : Subgroup P) (hE : E ∈ MaximumElementaryAt 2 P) :
    A.D ⊔ E.map MulAut.conj ∈ MaximumElementaryAt 2 (MulAut P) ∧
      Nat.card ↥(A.D ⊔ E.map MulAut.conj) = Nat.card E := by
  have hJ := Thompson.maximum_le hE
  have hi : A.D ⊓ E.map MulAut.conj = (T 2 P).map MulAut.conj := by
    apply le_antisymm
    · rintro _ ⟨ha,x,hx,rfl⟩
      exact ⟨x,inner_root hP cap hnc hU hH A (hJ hx) (hE.1.1 _ hx) ha,rfl⟩
    · exact le_inf A.containsInner (map_mono (elementaryCenter_le_maximum hE hJ))
  have com : ∀ a ∈ A.D, ∀ b ∈ E.map MulAut.conj, Commute a b := by
    rintro a ha _ ⟨j,hj,rfl⟩
    exact commutes_inner A a ha j (hJ hj)
  have he := elementary_sup_of_commuting A.elementary (elementary_map _ hE.1) com
  have hsup := card_sup_mul_card_inf A.D (E.map MulAut.conj) (le_normalizer_of_commuting com)
  have hCE := card_innerImage_times_kernel E
  have hCT := card_innerImage_times_kernel (T 2 P)
  rw [hi, A.size, ← hCT, Nat.card_congr (centerKernel (P := P))] at hsup
  rw [Nat.card_congr (centerPartEquiv E hE)] at hCE
  have hc : Nat.card ↥(A.D ⊔ E.map MulAut.conj) = Nat.card E := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (T 2 P).map MulAut.conj))
    calc
      _ = Nat.card ((T 2 P).map MulAut.conj)*Nat.card (U 2 P)*Nat.card (E.map MulAut.conj) := hsup
      _ = (Nat.card (E.map MulAut.conj)*Nat.card (U 2 P))*Nat.card ((T 2 P).map MulAut.conj) := by ac_rfl
      _ = _ := by rw [hCE]
  exact ⟨⟨he,fun F hF => (cap E hE F hF).trans_eq hc.symm⟩,hc⟩

theorem trace_matching (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank (ZMod 2) (H1 (Thompson.thompsonRep 2 P)) = 0)
    (A : LiftedActors 2 P) {E F : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P)
    (hF : F ∈ MaximumElementaryAt 2 P) {x : P} (hx : x ∈ E ⊓ traceSubgroup (J 2 P))
    (ha : MulAut.conj x ∈ A.D ⊔ F.map MulAut.conj) : x ∈ F := by
  have com : ∀ a ∈ A.D, ∀ b ∈ F.map MulAut.conj, Commute a b := by
    rintro a hab _ ⟨j,hj,rfl⟩
    exact commutes_inner A a hab j (Thompson.maximum_le hF hj)
  change MulAut.conj x ∈ ((A.D ⊔ F.map MulAut.conj : Subgroup (MulAut P)) : Set _) at ha
  rw [coe_sup_of_commuting _ _ com] at ha
  obtain ⟨a,had,_,⟨y,hy,rfl⟩,he⟩ := ha
  have hz : MulAut.conj (x*y⁻¹) ∈ A.D := by
    rw [map_mul, map_inv, ← he, mul_assoc, mul_inv_cancel, mul_one]
    exact had
  have hxz : Commute (x*y⁻¹) x := mul_inv_eq_iff_eq_mul.mp (fixes_trace hP A _ hz x hx.2)
  have hxy : Commute x y⁻¹ := by
    simpa only [inv_mul_cancel_left] using! ((Commute.refl x).inv_right.mul_right hxz.symm)
  have hpow : (x*y⁻¹)^2 = 1 := by
    rw [hxy.mul_pow, hE.1.1 x hx.1, inv_pow, hF.1.1 y hy, inv_one, one_mul]
  have hroot := inner_root hP cap hnc hU hH A
    ((J 2 P).mul_mem (Thompson.maximum_le hE hx.1) ((J 2 P).inv_mem (Thompson.maximum_le hF hy)))
    hpow hz
  have fact := F.mul_mem ((elementaryCenter_le_maximum hF (Thompson.maximum_le hF)) hroot) hy
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using! fact

theorem trace_reflects (hP : IsPGroup 2 P) (hA : IsPGroup 2 (MulAut P)) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank (ZMod 2) (H1 (Thompson.thompsonRep 2 P)) = 0)
    (A : LiftedActors 2 P) {E F : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P)
    (hF : F ∈ MaximumElementaryAt 2 P)
    (heq : (A.D ⊔ E.map MulAut.conj) ⊓ traceSubgroup (J 2 (MulAut P)) =
      (A.D ⊔ F.map MulAut.conj) ⊓ traceSubgroup (J 2 (MulAut P))) :
    E ⊓ traceSubgroup (J 2 P) = F ⊓ traceSubgroup (J 2 P) := by
  have hc := map_thompson_le_of_cover MulAut.conj (p := 2) (fun K hK =>
    ⟨A.D ⊔ K.map MulAut.conj, (maximum_product hP cap hnc hU hH A K hK).1, le_sup_right⟩)
  have ht := map_traceSubgroup_le hP hA MulAut.conj hc
  have one {X Y : Subgroup P} (hX : X ∈ MaximumElementaryAt 2 P)
      (hY : Y ∈ MaximumElementaryAt 2 P)
      (h : (A.D ⊔ X.map MulAut.conj) ⊓ traceSubgroup (J 2 (MulAut P)) ≤
        (A.D ⊔ Y.map MulAut.conj) ⊓ traceSubgroup (J 2 (MulAut P))) :
      X ⊓ traceSubgroup (J 2 P) ≤ Y ⊓ traceSubgroup (J 2 P) := by
    intro x hx
    have hm := h (show MulAut.conj x ∈ (A.D ⊔ X.map MulAut.conj) ⊓ traceSubgroup (J 2 (MulAut P))
      from ⟨mem_sup_right (mem_map_of_mem _ hx.1), ht (mem_map_of_mem _ hx.2)⟩)
    exact ⟨trace_matching hP cap hnc hU hH A hX hY hx hm.1,hx.2⟩
  exact le_antisymm (one hE hF heq.le) (one hF hE heq.ge)

theorem exists_actor (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (hmany : ¬ Subsingleton (MaximumElementaryAt 2 P))
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank (ZMod 2) (H1 (Thompson.thompsonRep 2 P)) = 0) :
    Nonempty (LiftedActors 2 P) := by
  let M := Thompson.thompsonRep 2 P
  have hq : 3 ≤ Nat.card (P ⧸ J 2 P) := by
    by_contra! hsmall
    by_cases he : Nat.card (P ⧸ J 2 P) = 2
    · exact hnc (isCyclic_of_prime_card he)
    · exact hnc (isCyclic_of_card_le_orderOf (1 : P ⧸ J 2 P) (by rw [orderOf_one]; omega))
  have hu := (card_relative_invariants_eq_card_elementaryCenter (J 2 P) 2
    Thompson.centralRoots_le_thompson).trans hU
  have hd : finrank (ZMod 2) M.ρ.invariants = 1 := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    change (2 : ℕ) ^ finrank (ZMod 2) M.ρ.invariants = 2 ^ 1
    have hm := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := M.ρ.invariants)
    rw [Nat.card_zmod] at hm
    exact hm.symm.trans (hu.trans (pow_one _).symm)
  have hdef : finrank (ZMod 2) (H1 M) < finrank (ZMod 2) M.ρ.invariants := by
    change finrank (ZMod 2) (H1 M) = 0 at hH
    omega
  obtain ⟨_,_,hsize,h2⟩ := SmallDefect.thompson_positive_defect hP
    (fun E K hK => cap E.val E.property K hK) hmany hq hdef
  obtain ⟨β,L,hLU,hL,hf,ht,hj,hm⟩ := LiftedCharacter.exists_lifted_automorphism hP hmany h2
  exact ⟨liftedActorsOfAutomorphism β L hLU hL hf ht hj hm
    (LiftedCharacter.card_relative_defect_one hsize)⟩

end MannTwo.RegularTransfer
end

namespace MannPeriodic.Cycle
open Subgroup MannOdd TwoRoots
universe u v
variable {ι : Type u} (C : Cycle.{u,v} ι)

def stableCentralizerRoots (p : ℕ) (i : ι) :=
  {x : C.Phase i // x ^ p = 1 ∧ x ∈ centralizer (C.stablePhase i : Set (C.Phase i))}

instance (p : ℕ) (i : ι) : Finite (C.stableCentralizerRoots p i) :=
  inferInstanceAs (Finite (Subtype _))

private theorem conj_on_centralizer {G : Type*} [Group G] {S : Subgroup G} {x : G}
    (hx : x ∈ centralizer (S : Set G)) (s : S) : MulAut.conj x (s : G) = s := by
  change x * s * x⁻¹ = s
  rw [← hx s s.property]
  group

private theorem shift_commutator {G : Type*} [Group G] (a b x y : G)
    (hab : Commute a b) (ha : ∀ g ∈ ({x,y} : Set G), Commute a g)
    (hb : ∀ g ∈ ({x,y} : Set G), Commute b g) :
    ⁅a * x, b * y⁆ = ⁅x, y⁆ := by
  have hax := ha x (by simp)
  have hay := ha y (by simp)
  have hbx := hb x (by simp)
  have hby := hb y (by simp)
  have h2 := (hbx.mul_right hby).mul_right hbx.inv_right
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev]
  calc
    a*x*(b*y)*(x⁻¹*a⁻¹)*(y⁻¹*b⁻¹) = a*(x*(b*y)*x⁻¹)*a⁻¹*(y⁻¹*b⁻¹) := by group
    _ = x*(b*y)*x⁻¹*(y⁻¹*b⁻¹) := by
      rw [((hax.mul_right (hab.mul_right hay)).mul_right hax.inv_right).eq]; group
    _ = b*(x*y*x⁻¹*y⁻¹)*b⁻¹ := by rw [← mul_assoc x b y, ← hbx.eq]; group
    _ = x*y*x⁻¹*y⁻¹ := by rw [(h2.mul_right hby.inv_right).eq]; group

private theorem exists_centralizer_root_shift [Finite ι] {p : ℕ} [Fact p.Prime]
    (hP : ∀ j, IsPGroup p (C.Phase j))
    (i : ι) (hs : Nontrivial (C.stablePhase (C.prev i))) :
    ∃ f : C.stableCentralizerRoots p (C.prev i) → C.stableCentralizerRoots p i,
      Function.Injective f ∧
      (∀ x, (∀ s : C.stablePhase (C.prev i), C.mark i (f x).val (s : C.Phase _) = s) →
        (f x).val = C.edge i x.val) ∧
      (∀ x y, ⁅(f x).val, (f y).val⁆ = C.edge i ⁅x.val, y.val⁆) := by
  classical
  let P := C.Phase (C.prev i)
  let S := C.stablePhase (C.prev i)
  letI : IsCyclic S := C.isCyclic_stablePhase p hP _
  letI : Nontrivial S := hs
  obtain ⟨s, hsgen⟩ := IsCyclic.exists_generator (α := S)
  have hdiv : p ∣ orderOf s := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hsgen]
    exact ((hP _).to_subgroup S).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨r, hr, hz⟩ := C.exists_stablePhase_retract (C.prev i)
  let T := C.stableCentralizerRoots p (C.prev i)
  letI : Nonempty T := ⟨⟨1, one_pow p, (centralizer _).one_mem⟩⟩
  let v (x : T) := C.edge i x.val
  let ref (x : T) : T := Function.invFun v (v x)
  have href (x : T) : v (ref x) = v x := Function.apply_invFun_apply
  let z (x : T) : center P := ⟨x.val * (ref x).val⁻¹, by
    apply (C.edge_eq_one_iff i _).mp
    rw [map_mul, map_inv]
    exact mul_inv_eq_one.mpr (href x).symm⟩
  have zrep (x : T) : ((z x : center P) : P) * (ref x).val = x.val := by
    change (x.val * (ref x).val⁻¹) * (ref x).val = x.val
    group
  have hzpow (x : T) : z x ^ p = 1 := by
    have hc : Commute ((z x : center P) : P) (ref x).val :=
      (Subgroup.mem_center_iff.mp (z x).property _).symm
    have hh := congrArg (fun y : P => y ^ p) (zrep x)
    change ((z x : P) * (ref x).val) ^ p = x.val ^ p at hh
    rw [hc.mul_pow, (ref x).property.1, mul_one, x.property.1] at hh
    exact Subtype.ext hh
  let χ (x : T) : S →* center P := monoidHomOfForallMemZpowers hsgen
    ((orderOf_dvd_of_pow_eq_one (hzpow x)).trans hdiv)
  have hχ (x : T) : χ x s = z x := monoidHomOfForallMemZpowers_apply_gen ..
  let sh := CentralCharacters.shearHom (center P).subtype r (fun w => w.property) hz
  let d (x : T) := (C.mark i).symm (sh (χ x))
  have hd (x : T) : C.mark i (d x) = sh (χ x) := (C.mark i).apply_symm_apply _
  have dcomm (x : T) (y : P) : Commute (d x) (C.edge i y) := by
    apply (C.mark i).injective
    rw [map_mul, map_mul, hd, C.mark_edge]
    apply commutes_conj_of_central_displacement
    intro g
    change (χ x (r g) : P) * g * g⁻¹ ∈ center P
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using! (χ x (r g)).property
  have dpow (x : T) : d x ^ p = 1 := by
    have he : (χ x) ^ p = 1 := (MonoidHom.eq_iff_eq_on_generator hsgen _ _).mpr (by
      simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, hχ] using! hzpow x)
    change ((C.mark i).symm (sh (χ x))) ^ p = 1
    rw [← map_pow, ← map_pow, he, map_one, map_one]
  let f (x : T) : C.stableCentralizerRoots p i := ⟨d x * v x, by
    constructor
    · rw [(dcomm x x.val).mul_pow, dpow, one_mul]
      rw [← map_pow, x.property.1, map_one]
    · apply (centralizer _).mul_mem
      · intro t ht
        rw [← C.stablePhase_map_edge i] at ht
        obtain ⟨y, _, rfl⟩ := ht
        exact (dcomm x y).eq.symm
      · intro t ht
        rw [← C.stablePhase_map_edge i] at ht
        obtain ⟨y, hy, rfl⟩ := ht
        exact ((show Commute y x.val from x.property.2 y hy).map (C.edge i)).eq⟩
  have eval (x : T) : C.mark i (f x).val (s : P) = (z x : P) * s := by
    change C.mark i (d x * C.edge i x.val) (s : P) = _
    rw [map_mul, hd, C.mark_edge, MulAut.mul_apply, conj_on_centralizer x.property.2 s]
    change (χ x (r (s : P)) : P) * (s : P) = _
    rw [hr, hχ]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y h
    have he := congrArg (fun t : C.stableCentralizerRoots p i => C.mark i t.val (s : P)) h
    change C.mark i (f x).val (s : P) = C.mark i (f y).val (s : P) at he
    rw [eval, eval] at he
    have hze : z x = z y := Subtype.ext (mul_right_cancel he)
    have hdxy : d x = d y := congrArg (fun b => (C.mark i).symm (sh b))
      ((MonoidHom.eq_iff_eq_on_generator hsgen _ _).mpr ((hχ x).trans (hze.trans (hχ y).symm)))
    have hg := congrArg Subtype.val h
    change d x * v x = d y * v y at hg
    rw [hdxy] at hg
    have hrep : ref x = ref y := congrArg (Function.invFun v) (mul_left_cancel hg)
    apply Subtype.ext
    rw [← zrep x, ← zrep y, hze, hrep]
  · intro x hx
    have he := (eval x).symm.trans (hx s)
    have hone : z x = 1 := Subtype.ext (mul_right_cancel (he.trans (one_mul (s : P)).symm))
    have hχone : χ x = 1 := (MonoidHom.eq_iff_eq_on_generator hsgen _ _).mpr ((hχ x).trans hone)
    change (C.mark i).symm (sh (χ x)) * v x = _
    rw [hχone, map_one, map_one, one_mul]
  · intro x y
    change ⁅d x * v x, d y * v y⁆ = _
    rw [shift_commutator, map_commutatorElement]
    · exact ((Commute.all (χ x) (χ y)).map ((C.mark i).symm.toMonoidHom.comp sh))
    · intro g hg
      rcases (show g = v x ∨ g = v y by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using! hg) with rfl | rfl
      exacts [dcomm x x.val, dcomm x y.val]
    · intro g hg
      rcases (show g = v x ∨ g = v y by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using! hg) with rfl | rfl
      exacts [dcomm y x.val, dcomm y y.val]

private theorem exists_bijective_centralizer_root_shifts [Finite ι] {p : ℕ} [Fact p.Prime]
    (hP : ∀ j, IsPGroup p (C.Phase j)) {j : ι} (hs : Nontrivial (C.stablePhase j)) :
    ∃ f : ∀ i, C.stableCentralizerRoots p (C.prev i) → C.stableCentralizerRoots p i,
      (∀ i, Function.Bijective (f i)) ∧
      (∀ i x, (∀ s : C.stablePhase (C.prev i), C.mark i (f i x).val (s : C.Phase _) = s) →
        (f i x).val = C.edge i x.val) ∧
      (∀ i x y, ⁅(f i x).val, (f i y).val⁆ = C.edge i ⁅x.val, y.val⁆) := by
  classical
  have hsall (i : ι) : Nontrivial (C.stablePhase (C.prev i)) :=
    (C.nonempty_stablePhase_equiv j (C.prev i)).some.toEquiv.nontrivial_congr.mp hs
  choose f hinj hfix hmap using fun i => C.exists_centralizer_root_shift hP i (hsall i)
  let k (i : ι) := Nat.card (C.stableCentralizerRoots p i)
  have le (i : ι) : k (C.prev i) ≤ k i := Nat.card_le_card_of_injective _ (hinj i)
  have const (i l : ι) : k l ≤ k i :=
    C.all_of_predecessor_step (fun t => k t ≤ k i) (le_refl _) (fun t h => (le t).trans h) l
  exact ⟨f, fun i => (Nat.bijective_iff_injective_and_card _).mpr
    ⟨hinj i, le_antisymm (le i) (const (C.prev i) i)⟩, hfix, hmap⟩

theorem inner_root_of_fixes_stablePhase [Finite ι] {p : ℕ} [Fact p.Prime]
    (hP : ∀ j, IsPGroup p (C.Phase j)) (i : ι)
    (hS : Nontrivial (C.stablePhase (C.prev i)))
    (a : MulAut (C.Phase (C.prev i))) (ha : a ^ p = 1)
    (hfix : ∀ s : C.stablePhase (C.prev i), a (s : C.Phase _) = s) :
    ∃ x : C.Phase (C.prev i), x ^ p = 1 ∧
      x ∈ centralizer (C.stablePhase (C.prev i) : Set _) ∧ MulAut.conj x = a := by
  obtain ⟨f, hbij, hremove, _⟩ := C.exists_bijective_centralizer_root_shifts hP hS
  let b := (C.mark i).symm a
  have hbpow : b ^ p = 1 := by change ((C.mark i).symm a) ^ p = 1; rw [← map_pow, ha, map_one]
  have hbcent : b ∈ centralizer (C.stablePhase i : Set _) := by
    intro s hs
    rw [← C.stablePhase_map_edge i] at hs
    obtain ⟨y, hy, rfl⟩ := hs
    apply (C.mark i).injective
    rw [map_mul, map_mul, C.mark_edge, show C.mark i b = a from (C.mark i).apply_symm_apply a]
    ext g
    change y * a g * y⁻¹ = a (y * g * y⁻¹)
    rw [map_mul, map_mul, map_inv, hfix ⟨y, hy⟩]
  obtain ⟨x, hx⟩ := (hbij i).surjective (⟨b, hbpow, hbcent⟩ : C.stableCentralizerRoots p i)
  have hval : (f i x).val = b := congrArg Subtype.val hx
  have he := hremove i x (by intro s; rw [hval]; exact (congrArg (fun c : MulAut _ => c (s : C.Phase _))
    ((C.mark i).apply_symm_apply a)).trans (hfix s))
  refine ⟨x.val, x.property.1, x.property.2, ?_⟩
  rw [← C.mark_edge i x.val, ← he, hval]
  exact (C.mark i).apply_symm_apply _

theorem stableCentralizerRoots_commute [Finite ι] {p : ℕ} [Fact p.Prime]
    (hP : ∀ j, IsPGroup p (C.Phase j)) {j : ι} (hs : Nontrivial (C.stablePhase j))
    (i : ι) (x y : C.stableCentralizerRoots p i) : Commute x.val y.val := by
  classical
  obtain ⟨f, hbij, _, hcom⟩ := C.exists_bijective_centralizer_root_shifts hP hs
  have liftCom (n : ℕ) (k : ι) (a b : C.stableCentralizerRoots p k) :
      ∃ X Y : (l : ι) → C.Phase l,
        ⁅a.val,b.val⁆ = ⁅(C.fold ^ n) X k, (C.fold ^ n) Y k⁆ := by
    induction n generalizing k with
    | zero =>
      refine ⟨Pi.mulSingle k a.val, Pi.mulSingle k b.val, ?_⟩
      change ⁅a.val,b.val⁆ = ⁅Pi.mulSingle k a.val k, Pi.mulSingle k b.val k⁆
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    | succ n ih =>
      obtain ⟨a', rfl⟩ := (hbij k).surjective a
      obtain ⟨b', rfl⟩ := (hbij k).surjective b
      obtain ⟨X, Y, h⟩ := ih (C.prev k) a' b'
      refine ⟨X, Y, ?_⟩
      rw [hcom, h, map_commutatorElement, pow_succ']
      rfl
  obtain ⟨n, hn, hid, _⟩ := C.exists_coordinate_retract_power
  obtain ⟨X, Y, h⟩ := liftCom n i x y
  have inS (Z : (l : ι) → C.Phase l) : (C.fold ^ n) Z i ∈ C.stablePhase i := by
    refine ⟨(C.fold ^ n) Z, ?_, rfl⟩
    rw [eventualImage_eq C.fold n hn hid]
    exact ⟨Z,rfl⟩
  letI : IsCyclic (C.stablePhase i) := C.isCyclic_stablePhase p hP i
  apply commutatorElement_eq_one_iff_commute.mp
  rw [h]
  exact commutatorElement_eq_one_iff_commute.mpr
    (congrArg Subtype.val (mul_comm (⟨_, inS X⟩ : C.stablePhase i) ⟨_, inS Y⟩))

def stableCentralizerTorsion [Finite ι] {p : ℕ} [Fact p.Prime]
    (hP : ∀ j, IsPGroup p (C.Phase j)) {j : ι} (hs : Nontrivial (C.stablePhase j))
    (i : ι) : Subgroup (C.Phase i) where
  carrier := {x | x ^ p = 1 ∧ x ∈ centralizer (C.stablePhase i : Set (C.Phase i))}
  one_mem' := ⟨one_pow _, (centralizer _).one_mem⟩
  mul_mem' := fun {a b} ha hb => ⟨by
    rw [(C.stableCentralizerRoots_commute hP hs i ⟨a, ha⟩ ⟨b, hb⟩).mul_pow, ha.1, hb.1, mul_one],
    (centralizer (C.stablePhase i : Set (C.Phase i))).mul_mem ha.2 hb.2⟩
  inv_mem' := fun {a} ha => ⟨by rw [inv_pow, ha.1, inv_one],
    (centralizer (C.stablePhase i : Set (C.Phase i))).inv_mem ha.2⟩

theorem stableCentralizerTorsion_elementary [Finite ι] {p : ℕ} [Fact p.Prime]
    (hP : ∀ j, IsPGroup p (C.Phase j)) {j : ι} (hs : Nontrivial (C.stablePhase j)) (i : ι) :
    MannOdd.Transport.IsElementaryAt p (C.stableCentralizerTorsion hP hs i) :=
  ⟨fun _ hx => hx.1, fun x hx y hy => (C.stableCentralizerRoots_commute hP hs i ⟨x,hx⟩ ⟨y,hy⟩).eq⟩

theorem stableCentralizerTorsion_card_eq [Finite ι] {p : ℕ} [Fact p.Prime]
    (hP : ∀ j, IsPGroup p (C.Phase j)) {j : ι} (hs : Nontrivial (C.stablePhase j)) (i l : ι) :
    Nat.card (C.stableCentralizerTorsion hP hs i) = Nat.card (C.stableCentralizerTorsion hP hs l) := by
  obtain ⟨f,hbij,_,_⟩ := C.exists_bijective_centralizer_root_shifts hP hs
  change Nat.card (C.stableCentralizerRoots p i) = Nat.card (C.stableCentralizerRoots p l)
  apply C.all_of_predecessor_step (fun t => Nat.card (C.stableCentralizerRoots p i) =
    Nat.card (C.stableCentralizerRoots p t)) rfl _ l
  intro t h
  exact h.trans (Nat.card_congr (Equiv.ofBijective (f t) (hbij t))).symm

end MannPeriodic.Cycle

namespace MannPeriodic.Cycle
open Subgroup MannOdd PeriodicAutomorphismSequences.Elementary
universe u v
variable {ι : Type u} [Finite ι] (C : Cycle.{u,v} ι)

private theorem commutator_ne_bot_of_nontrivial_stablePhase (i : ι)
    (hS : Nontrivial (C.stablePhase i)) : commutator (C.Phase i) ≠ ⊥ := by
  letI := hS
  obtain ⟨s,hs⟩ := exists_ne (1 : C.stablePhase i)
  obtain ⟨r,hr,hz⟩ := C.exists_stablePhase_retract i
  intro h
  have hcomm : (⊤ : Subgroup (C.Phase i)) ≤ centralizer (⊤ : Subgroup (C.Phase i)) :=
    commutator_eq_bot_iff_le_centralizer.mp h
  have hsZ : (s : C.Phase i) ∈ center (C.Phase i) :=
    Subgroup.mem_center_iff.mpr fun x => hcomm (mem_top (s : C.Phase i)) x (mem_top x)
  exact hs ((hr s).symm.trans (hz ⟨s,hsZ⟩))

private theorem head_eq_retract_of_stable_fixers [Fact p.Prime]
    (hP : ∀ j, IsPGroup p (C.Phase j)) (i : ι)
    (hS : Nontrivial (C.stablePhase (C.prev i)))
    (r : C.Phase (C.prev i) →* C.stablePhase (C.prev i))
    (hr : ∀ s : C.stablePhase (C.prev i), r s = s)
    (hz : ∀ z : center (C.Phase (C.prev i)), r z = 1)
    (x : C.Phase (C.prev i))
    (hfix : ∀ t : C.stableCentralizerRoots p (C.prev i), Commute t.val x) :
    modPProjection p _ x = modPProjection p _ ((r x : C.stablePhase _) : C.Phase _) := by
  let P := C.Phase (C.prev i)
  let S := C.stablePhase (C.prev i)
  let D := Multiplicative (ZMod p)
  have hnonab := C.commutator_ne_bot_of_nontrivial_stablePhase _ hS
  obtain ⟨z, hzD, hzZ, ho⟩ := UniqueMaximum.exists_central_prime_order p (hP _) (commutator P) hnonab
  let L := zpowers z
  let e : D ≃* L := mulEquivOfPrimeCardEq (Nat.card_zmod p) ((Nat.card_zpowers z).trans ho)
  let j := L.subtype.comp e.toMonoidHom
  have hjD (d : D) : j d ∈ commutator P := zpowers_le.mpr hzD (e d).property
  have hjZ (d : D) : j d ∈ center P := zpowers_le.mpr hzZ (e d).property
  let π := modPProjection p P
  let f := π / π.comp (S.subtype.comp r)
  have hSzero (s : S) : f (s : P) = 1 := by
    change π s / π (r s : P) = 1
    rw [hr, div_self']
  have hfj (d : D) : f (j d) = 1 := by
    change π (j d) / π ((r (j d) : S) : P) = 1
    rw [show r (j d) = 1 from hz ⟨_, hjZ d⟩, Subgroup.coe_one, map_one, div_one]
    exact Group.Abelianization.commutator_le_ker π (hjD d)
  have hD (d : D) : d ^ p = 1 := ZModModule.char_nsmul_eq_zero p d.toAdd
  have hfx : f x = 1 := by
    change Additive.ofMul (f x) = 0
    apply (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).mp
    intro φ
    let χ : modPAbelianization p P →* D := φ.toAddMonoidHom.toMultiplicative
    let a := CentralCharacters.shear j f hjZ hfj χ
    have ha : a ^ p = 1 := CentralCharacters.shear_pow_eq_one j f hjZ hfj p hD χ
    have hafix (s : S) : a (s : P) = s := by
      change j (χ (f s)) * (s : P) = s
      rw [hSzero, map_one, map_one, one_mul]
    obtain ⟨t,htpow,htcent,ht⟩ := C.inner_root_of_fixes_stablePhase hP i hS a ha hafix
    have hc := hfix ⟨t, htpow, htcent⟩
    have hax : a x = x := by
      rw [← ht]
      change t * x * t⁻¹ = x
      rw [hc.eq]; group
    change j (χ (f x)) * x = x at hax
    have hone : j (χ (f x)) = j 1 :=
      (mul_right_cancel (hax.trans (one_mul x).symm)).trans j.map_one.symm
    exact congrArg Multiplicative.toAdd (e.injective (Subtype.ext hone))
  exact div_eq_one.mp hfx

theorem center_le_frattini_of_nontrivial_stablePhase {p : ℕ} [Fact p.Prime]
    (hP : ∀ j, IsPGroup p (C.Phase j)) (i : ι) (hS : Nontrivial (C.stablePhase i)) :
    center (C.Phase i) ≤ frattini (C.Phase i) := by
  obtain ⟨k,rfl⟩ := C.prev.surjective i
  obtain ⟨r,hr,hz⟩ := C.exists_stablePhase_retract (C.prev k)
  intro z hzZ
  have he := C.head_eq_retract_of_stable_fixers hP k hS r hr hz z
    (fun t => Subgroup.mem_center_iff.mp hzZ t.val)
  rw [frattini_eq_modP_ker (hP _)]
  change modPProjection p _ z = 1
  rw [he, show r z = 1 from hz ⟨z,hzZ⟩, Subgroup.coe_one, map_one]

theorem stableCentralizerTorsion_head_le [Fact p.Prime]
    (hP : ∀ j, IsPGroup p (C.Phase j)) (i : ι) (hS : Nontrivial (C.stablePhase i)) :
    (C.stableCentralizerTorsion hP hS i).map (modPProjection p _) ≤
      (C.stablePhase i).map (modPProjection p _) := by
  obtain ⟨k,rfl⟩ := C.prev.surjective i
  obtain ⟨r,hr,hz⟩ := C.exists_stablePhase_retract (C.prev k)
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨r x, (r x).property, ?_⟩
  exact (C.head_eq_retract_of_stable_fixers hP k hS r hr hz x
    (fun t => C.stableCentralizerRoots_commute hP hS _ t ⟨x,hx⟩)).symm

end MannPeriodic.Cycle

namespace MannPeriodic.Cycle
open Subgroup MannOdd MannOdd.RelativeCocycles
open CategoryTheory groupCohomology Module
universe u v
variable {ι : Type u} [Finite ι] (C : Cycle.{u,v} ι)
variable {p : ℕ} [Fact p.Prime] (hP : ∀ j, IsPGroup p (C.Phase j))
variable (i : ι) (hs : Nontrivial (C.stablePhase i))

def stableTorsionKernel : Subgroup (C.Phase i) :=
  (C.stableCentralizerTorsion hP hs i).normalCore ⊔ normalClosure (C.stablePhase i : Set _)

instance : (C.stableTorsionKernel hP i hs).Normal := by unfold stableTorsionKernel; infer_instance

theorem stablePhase_le_stableTorsionKernel : C.stablePhase i ≤ C.stableTorsionKernel hP i hs :=
  le_normalClosure.trans le_sup_right

theorem elementaryCenter_stableTorsionKernel :
    elementaryCenter (C.stableTorsionKernel hP i hs) p =
      (C.stableCentralizerTorsion hP hs i).normalCore := by
  let S := C.stablePhase i
  let E := C.stableCentralizerTorsion hP hs i
  let B := E.normalCore
  let K := C.stableTorsionKernel hP i hs
  have hSK : S ≤ K := C.stablePhase_le_stableTorsionKernel hP i hs
  have hBE : B ≤ E := E.normalCore_le
  have hBK : B ≤ K := le_sup_left
  have hE := C.stableCentralizerTorsion_elementary hP hs i
  apply le_antisymm
  · apply normal_le_normalCore.mpr
    intro b hb
    exact ⟨hb.2.2, fun s hsm => (hb.2.1 s (hSK hsm)).symm.eq⟩
  · let α : C.Phase i →* MulAut B := MulAut.conjNormal
    have hk (g : C.Phase i) : g ∈ α.ker ↔ ∀ b : B, Commute g b.val := by
      constructor
      · intro hg b
        have h := congrArg (fun f : MulAut B => ((f b : B) : C.Phase i)) (show α g = 1 from hg)
        exact mul_inv_eq_iff_eq_mul.mp h
      · intro hg
        change α g = 1
        ext b
        exact mul_inv_eq_iff_eq_mul.mpr (hg b)
    have hK : K ≤ α.ker := by
      apply sup_le
      · intro a ha
        exact (hk _).mpr (fun b => hE.2 _ (hBE ha) _ (hBE b.property))
      · apply normalClosure_le_normal
        intro s hsm
        exact (hk _).mpr (fun b => (hBE b.property).2 s hsm)
    intro b hb
    exact ⟨hBK hb, fun g hg => ((hk _).mp (hK hg) ⟨b,hb⟩).symm, hE.1 _ (hBE hb)⟩

theorem central_roots_le_stableTorsionKernel :
    elementaryCenter (⊤ : Subgroup (C.Phase i)) p ≤ C.stableTorsionKernel hP i hs := by
  apply le_trans (b := (C.stableCentralizerTorsion hP hs i).normalCore) _ le_sup_left
  apply normal_le_normalCore.mpr
  intro b hb
  exact ⟨hb.2.2, fun s _ => (hb.2.1 s (mem_top s)).symm.eq⟩

theorem stableTorsionKernel_head_eq :
    (C.stableTorsionKernel hP i hs).map (PeriodicAutomorphismSequences.Elementary.modPProjection p _) =
      (C.stablePhase i).map (PeriodicAutomorphismSequences.Elementary.modPProjection p _) := by
  let π := PeriodicAutomorphismSequences.Elementary.modPProjection p (C.Phase i)
  let S := C.stablePhase i
  let E := C.stableCentralizerTorsion hP hs i
  apply le_antisymm _ (map_mono (C.stablePhase_le_stableTorsionKernel hP i hs))
  apply map_le_iff_le_comap.mpr
  apply sup_le
  · exact E.normalCore_le.trans (map_le_iff_le_comap.mp (C.stableCentralizerTorsion_head_le hP i hs))
  · apply normalClosure_le_normal
    intro x hx
    exact ⟨x,hx,rfl⟩

theorem stableTorsionKernel_ne_top : C.stableTorsionKernel hP i hs ≠ ⊤ := by
  let S := C.stablePhase i
  let π := PeriodicAutomorphismSequences.Elementary.modPProjection p (C.Phase i)
  letI : Nontrivial S := hs
  haveI : Nontrivial (C.Phase i) := S.subtype_injective.nontrivial
  haveI := (hP i).center_nontrivial
  intro h
  have hmap : S.map π = ⊤ := by
    rw [← C.stableTorsionKernel_head_eq hP i hs, h, Subgroup.map_top_of_surjective _ (PeriodicAutomorphismSequences.Elementary.modPProjection_surjective p _)]
  have hS : S = ⊤ := frattini_nongenerating (by
    rw [frattini_eq_modP_ker (hP i), ← Subgroup.comap_map_eq, hmap, comap_top])
  obtain ⟨z,hz⟩ := exists_ne (1 : center (C.Phase i))
  obtain ⟨r,hr,hrz⟩ := C.exists_stablePhase_retract i
  let a : S := ⟨z,hS ▸ mem_top _⟩
  exact hz (Subtype.ext (congrArg (fun t : S => (t : C.Phase i)) ((hr a).symm.trans (hrz z))))

theorem principal_surjective_stableTorsionKernel :
    Function.Surjective (principalHom (quotientAction (C.stableTorsionKernel hP i hs) p)) := by
  obtain ⟨k,rfl⟩ := C.prev.surjective i
  let E := C.stableCentralizerTorsion hP hs (C.prev k)
  let K := C.stableTorsionKernel hP (C.prev k) hs
  have heq : elementaryCenter K p = E.normalCore := C.elementaryCenter_stableTorsionKernel hP _ hs
  intro d
  let a := relativeHom K p d
  have ha : a ∈ relativeGroup K p := ⟨d,rfl⟩
  obtain ⟨hfix, hdisp⟩ := (mem_relativeGroup_iff K p a).mp ha
  obtain ⟨t,htpow,htcent,ht⟩ := C.inner_root_of_fixes_stablePhase hP k hs a
    (relativeGroup_pow_eq_one K p ha)
    (fun s => hfix s (C.stablePhase_le_stableTorsionKernel hP _ hs s.property))
  have htE : t ∈ E := ⟨htpow,htcent⟩
  have htB : t ∈ E.normalCore := by
    intro g
    have hdiff := hdisp g
    rw [heq, ← ht] at hdiff
    have he : g * t * g⁻¹ = (MulAut.conj t g * g⁻¹)⁻¹ * t := by
      rw [MulAut.conj_apply]; group
    rw [he]
    exact E.mul_mem (E.inv_mem (E.normalCore_le hdiff)) htE
  let b : elementaryCenter K p := ⟨t, heq.symm ▸ htB⟩
  exact ⟨b, relativeHom_injective K p ((relativeHom_principal K p b).trans ht)⟩

theorem crossedH1_stableTorsionKernel_subsingleton :
    Subsingleton (crossedH1 (quotientAction (C.stableTorsionKernel hP i hs) p)) := by
  let ρ := quotientAction (C.stableTorsionKernel hP i hs) p
  apply subsingleton_of_forall_eq (1 : crossedH1 ρ)
  intro x
  obtain ⟨d,rfl⟩ := QuotientGroup.mk'_surjective (principalHom ρ).range x
  exact (QuotientGroup.eq_one_iff d).mpr (C.principal_surjective_stableTorsionKernel hP i hs d)

omit [Finite ι] in

theorem conjugate_edge (g : C.Phase i) (x : C.Phase (C.prev i)) :
    g * C.edge i x * g⁻¹ = C.edge i (C.mark i g x) := by
  apply (C.mark i).injective
  rw [map_mul, map_mul, map_inv, C.mark_edge, C.mark_edge]
  ext t
  simp [MulAut.mul_apply, MulAut.conj_apply]

theorem central_automorphism_mem_succeeding_core
    (a : MulAut (C.Phase (C.prev i))) (ha : a ^ p = 1)
    (hcen : ∀ x, a x * x⁻¹ ∈ center (C.Phase (C.prev i))) :
    (C.mark i).symm a ∈ (C.stableCentralizerTorsion hP hs i).normalCore := by
  let b := (C.mark i).symm a
  have hbpow : b ^ p = 1 := by change ((C.mark i).symm a) ^ p = 1; rw [← map_pow,ha,map_one]
  have hb (x : C.Phase (C.prev i)) : Commute b (C.edge i x) := by
    apply (C.mark i).injective
    rw [map_mul,map_mul,C.mark_edge,show C.mark i b = a from (C.mark i).apply_symm_apply _]
    exact commutes_conj_of_central_displacement a hcen x
  intro g
  refine ⟨?_,?_⟩
  · change (MulAut.conj g b) ^ p = 1
    rw [← map_pow,hbpow,map_one]
  · intro t ht
    rw [← C.stablePhase_map_edge i] at ht
    obtain ⟨x,_,rfl⟩ := ht
    let y := (C.mark i g).symm x
    have he : MulAut.conj g (C.edge i y) = C.edge i x := by
      rw [MulAut.conj_apply,C.conjugate_edge,show C.mark i g y = x from (C.mark i g).apply_symm_apply x]
    exact he ▸ ((hb y).symm.map (MulAut.conj g)).eq

section Native
variable (D : Cycle.{u,0} ι) (hD : ∀ j, IsPGroup p (D.Phase j)) (s : Nontrivial (D.stablePhase i))

theorem stableTorsionKernel_cofree :
    let K := D.stableTorsionKernel hD i s
    let A := relativeRepresentation K p
    ∃ f : A ⟶ Restriction.cofree (ZMod p) (D.Phase i ⧸ K) A.ρ.invariants, Function.Bijective f.hom := by
  let K := D.stableTorsionKernel hD i s
  let A := relativeRepresentation K p
  haveI : Subsingleton (crossedH1 (quotientAction K p)) := D.crossedH1_stableTorsionKernel_subsingleton hD i s
  have hcard : Nat.card (H1 A) = 1 :=
    (card_crossedH1_eq_card_relativeH1 K p).symm.trans (Nat.card_of_subsingleton 1)
  haveI : Subsingleton (H1 A) := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact LineLifting.cofree_of_H1_zero ((hD i).to_quotient K) A (Module.finrank_zero_iff.mpr inferInstance)

theorem stableTorsionKernel_translation_coordinates :
    let K := D.stableTorsionKernel hD i s
    let Q := D.Phase i ⧸ K
    let A := relativeRepresentation K p
    let U := elementaryCenter (⊤ : Subgroup (D.Phase i)) p
    ∃ e : A ≃ₗ[ZMod p] (Q → Additive U),
      ∀ (g t : Q) (a : A), e (A.ρ g a) t = e a (t*g) := by
  let K := D.stableTorsionKernel hD i s
  let Q := D.Phase i ⧸ K
  let A := relativeRepresentation K p
  let U := elementaryCenter (⊤ : Subgroup (D.Phase i)) p
  obtain ⟨f,hf⟩ := stableTorsionKernel_cofree i D hD s
  let v : A.ρ.invariants ≃+ Additive U :=
    { (relativeInvariantsEquiv K p (D.central_roots_le_stableTorsionKernel hD i s)).trans Additive.ofMul with
      map_add' _ _ := rfl }
  let u : A.ρ.invariants ≃ₗ[ZMod p] Additive U := { v with map_smul' := ZMod.map_smul v }
  let c : A ≃ₗ[ZMod p] (Q → A.ρ.invariants) := LinearEquiv.ofBijective f.hom.toLinearMap hf
  refine ⟨c.trans (LinearEquiv.piCongrRight fun _ : Q => u), ?_⟩
  intro g t a
  change u ((f.hom (A.ρ g a)) t) = u ((f.hom a) (t*g))
  rw [Rep.hom_comm_apply]
  rfl

private theorem core_fixed_nontrivial :
    Nontrivial (relativeRepresentation (D.stableTorsionKernel hD i s) p).ρ.invariants := by
  let P := D.Phase i
  let K := D.stableTorsionKernel hD i s
  letI : Nontrivial (D.stablePhase i) := s
  letI : Nontrivial P := (D.stablePhase i).subtype_injective.nontrivial
  letI := (hD i).center_nontrivial
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p
    (((hD i).to_subgroup (center P)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  let u : elementaryCenter (⊤ : Subgroup P) p :=
    ⟨z,mem_top _,fun x _ => (mem_center_iff.mp z.property x).symm,
      congrArg Subtype.val (hz ▸ pow_orderOf_eq_one z)⟩
  haveI : Nontrivial (elementaryCenter (⊤ : Subgroup P) p) := ⟨⟨u,1,fun h => by
    have he : z = 1 := Subtype.ext (congrArg (fun b : elementaryCenter (⊤ : Subgroup P) p => b.val) h)
    exact (Fact.out : p.Prime).ne_one (hz.symm.trans (by rw [he, orderOf_one]))⟩⟩
  exact (relativeInvariantsEquiv K p (D.central_roots_le_stableTorsionKernel hD i s)).symm.injective.nontrivial

private theorem eq_one_of_constant_translation_difference {Q V : Type} [Group Q] [Finite Q]
    [AddCommGroup V] [Nontrivial V] (g : Q) (hc : 2 < Nat.card Q)
    (h : ∀ f : Q → V, ∀ t, f (t*g) - f t = f g - f 1) : g = 1 := by
  classical
  letI := Fintype.ofFinite Q
  by_contra hne
  have pair : ({1,g⁻¹} : Finset Q).card ≤ 2 := by
    rcases Finset.card_pair_eq_one_or_two (a := (1 : Q)) (b := g⁻¹) with h | h <;> omega
  have hsize : ({1,g⁻¹} : Finset Q).card < (Finset.univ : Finset Q).card :=
    pair.trans_lt (by simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card] using! hc)
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hsize
  have ht1 : t ≠ 1 := fun he => ht (by simp [he])
  have htm : t*g ≠ 1 := fun he => ht (by simp [eq_inv_of_mul_eq_one_left he])
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have e := h (fun x => if x = 1 then v else 0) t
  have he : -(v : V) = 0 := by
    simpa only [ite_eq_right htm, ite_eq_right ht1, ite_eq_right hne, ite_eq_left rfl, sub_self, zero_sub] using! e.symm
  exact hv (neg_eq_zero.mp he)

theorem mem_stableTorsionKernel_of_central_displacement
    (x : D.Phase i) (horder : 2 < Nat.card (D.Phase i ⧸ D.stableTorsionKernel hD i s))
    (hdisp : ∀ b ∈ (D.stableCentralizerTorsion hD s i).normalCore,
      x * b * x⁻¹ * b⁻¹ ∈ center (D.Phase i)) :
    x ∈ D.stableTorsionKernel hD i s := by
  let K := D.stableTorsionKernel hD i s
  let Q := D.Phase i ⧸ K
  let π := QuotientGroup.mk' K
  let A := relativeRepresentation K p
  let F := Restriction.cofree (ZMod p) Q A.ρ.invariants
  letI : Nontrivial A.ρ.invariants := core_fixed_nontrivial i D hD s
  obtain ⟨f,hf⟩ := stableTorsionKernel_cofree i D hD s
  have inv (a : A) : A.ρ (π x) a - a ∈ A.ρ.invariants := by
    intro g
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective K g
    let b : elementaryCenter K p := a.toMul
    have hb : b.val ∈ (D.stableCentralizerTorsion hD s i).normalCore :=
      D.elementaryCenter_stableTorsionKernel hD i s ▸ b.property
    change quotientAction K p (π y) ((quotientAction K p (π x) b) / b) =
      (quotientAction K p (π x) b) / b
    rw [div_eq_mul_inv]
    apply Subtype.ext
    change y * (x*b.val*x⁻¹*b.val⁻¹) * y⁻¹ = x*b.val*x⁻¹*b.val⁻¹
    exact mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp (hdisp _ hb) y)
  apply (QuotientGroup.eq_one_iff x).mp
  apply eq_one_of_constant_translation_difference (V := A.ρ.invariants) (π x) horder
  intro l t
  obtain ⟨a,ha⟩ := hf.surjective (l : F)
  let d := A.ρ (π x) a - a
  have e : F.ρ t (f.hom d) = f.hom d := by
    rw [← Rep.hom_comm_apply, (inv a) t]
  have h := congrFun e (1 : Q)
  change (f.hom d) (1*t) = (f.hom d) 1 at h
  dsimp only [d] at h
  rw [one_mul, map_sub, Rep.hom_comm_apply, ha] at h
  change l (t * π x) - l t = l ((1 : Q) * π x) - l 1 at h
  simpa only [one_mul] using! h

end Native
end MannPeriodic.Cycle

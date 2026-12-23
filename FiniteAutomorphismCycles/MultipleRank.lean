import FiniteAutomorphismCycles.Descent

/-! Lift characters and compare ranks when several elementary subgroups attain the maximum. -/

open scoped IsMulCommutative

namespace MannPeriodic
open MannOdd.Transport
open scoped Pointwise

def RankCap (p : ℕ) (P : Type*) [Group P] : Prop :=
  ∀ E ∈ MaximumElementaryAt p P, ∀ K : Subgroup (MulAut P),
    IsElementaryAt p K → Nat.card K ≤ Nat.card E

def FrattiniTransfer (p : ℕ) (P : Type*) [Group P] : Prop :=
  ∃ D : Subgroup (MulAut P), ∃ σ : MaximumElementaryAt p P → MaximumElementaryAt p (MulAut P),
    Function.Injective σ ∧ ∀ E, (σ E).val = D ⊔ E.val.map MulAut.conj

end MannPeriodic

namespace MannPeriodic
open MannOdd.Transport

noncomputable def maximumOrder (p : ℕ) (G : Type*) [Group G] [Finite G] : ℕ :=
  Nat.card (MannOdd.Thompson.maximum_nonempty (G := G) p).choose

theorem maximumOrder_eq {p : ℕ} {G : Type*} [Group G] [Finite G] {E : Subgroup G}
    (h : E ∈ MaximumElementaryAt p G) : maximumOrder p G = Nat.card E := by
  let src := MannOdd.Thompson.maximum_nonempty (G := G) p
  exact le_antisymm (h.2 _ src.choose_spec.1) (src.choose_spec.2 _ h.1)

theorem elementary_card_le {p : ℕ} {G : Type*} [Group G] [Finite G] {D : Subgroup G}
    (h : IsElementaryAt p D) : Nat.card D ≤ maximumOrder p G :=
  (MannOdd.Thompson.maximum_nonempty (G := G) p).choose_spec.2 _ h

theorem maximumOrder_congr {p : ℕ} {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (e : G ≃* H) : maximumOrder p G = maximumOrder p H := by
  obtain ⟨E,hE⟩ := MannOdd.Thompson.maximum_nonempty (G := G) p
  rw [maximumOrder_eq hE, maximumOrder_eq (maximum_map e hE)]
  exact Nat.card_congr (e.subgroupMap E).toEquiv

theorem rankCap_iff {p : ℕ} {G : Type*} [Group G] [Finite G] :
    RankCap p G ↔ maximumOrder p (MulAut G) ≤ maximumOrder p G := by
  obtain ⟨E,hE⟩ := MannOdd.Thompson.maximum_nonempty (G := G) p
  obtain ⟨K,hK⟩ := MannOdd.Thompson.maximum_nonempty (G := MulAut G) p
  constructor
  · intro h
    simpa only [maximumOrder_eq hE, maximumOrder_eq hK] using! h E hE K hK.1
  · intro h E' hE' D hD
    exact (elementary_card_le hD).trans (h.trans_eq (maximumOrder_eq hE'))

end MannPeriodic

namespace MannPeriodic.Residual
open MannOdd Subgroup MannOdd.Transport MannOdd.StrictTransport MannOdd.RelativeCocycles
open scoped Pointwise
variable {p : ℕ} {P : Type} [Group P] [Finite P]

abbrev J (p : ℕ) (P : Type) [Group P] := Thompson.thompson p P

abbrev T (p : ℕ) (P : Type) [Group P] := elementaryCenter (J p P) p

abbrev U (p : ℕ) (P : Type) [Group P] := elementaryCenter (⊤ : Subgroup P) p

structure LiftedActors (p : ℕ) (P : Type) [Group P] where
  D : Subgroup (MulAut P)
  elementary : IsElementaryAt p D
  size : Nat.card D = Nat.card (T p P)
  containsInner : (T p P).map MulAut.conj ≤ D
  displacement : ∀ a ∈ D, ∀ x : P, a x * x⁻¹ ∈ T p P
  L : Subgroup P
  central : L ≤ U p P
  lineCard : Nat.card L = p
  onJoin : ∀ a ∈ D, ∀ j ∈ J p P, a j * j⁻¹ ∈ L

end MannPeriodic.Residual

namespace MannPeriodic.Transgression
open CategoryTheory groupCohomology Module
noncomputable section
universe u
variable {k Q G : Type u} [Field k] [Group Q] [Group G]
variable (π : G →* Q) (sur : Function.Surjective π)

private def sec (g : Q) : G := by
  classical
  exact if g = 1 then 1 else (sur g).choose

private theorem right_sec (g : Q) : π (sec π sur g) = g := by
  classical
  unfold sec
  split_ifs with hg
  · rw [hg, map_one]
  · exact (sur g).choose_spec

private theorem sec_one : sec π sur 1 = 1 := by classical simp [sec]

private def coord (x : G) : π.ker :=
  ⟨x * (sec π sur (π x))⁻¹, by simp [MonoidHom.mem_ker, right_sec]⟩

private def factor (g h : Q) : π.ker :=
  ⟨sec π sur g * sec π sur h * (sec π sur (g * h))⁻¹,
    by simp only [MonoidHom.mem_ker, map_mul, map_inv, right_sec, mul_inv_cancel]⟩

private theorem coordinate_mul (x y : G) :
    coord π sur (x*y) =
      coord π sur x * MulAut.conjNormal (sec π sur (π x)) (coord π sur y) *
        factor π sur (π x) (π y) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, coord, factor, map_mul]
  group

private theorem factor_assoc (g h j : Q) :
    factor π sur g h * factor π sur (g*h) j =
      MulAut.conjNormal (sec π sur g) (factor π sur h j) * factor π sur g (h*j) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, factor, mul_assoc]
  group

variable (χ : π.ker →* Multiplicative k)
  (inv : ∀ (x : G) (y : π.ker), χ (MulAut.conjNormal x y) = χ y)

private def scalarFactor (g h : Q) : k := (χ (factor π sur g h)).toAdd

include inv in
private theorem scalarFactor_assoc (g h j : Q) :
    scalarFactor π sur χ (g*h) j + scalarFactor π sur χ g h =
      scalarFactor π sur χ h j + scalarFactor π sur χ g (h*j) := by
  have e := congrArg χ (factor_assoc π sur g h j)
  rw [map_mul, map_mul, inv] at e
  have ee := congrArg Multiplicative.toAdd e
  change scalarFactor π sur χ g h + scalarFactor π sur χ (g*h) j = _ at ee
  exact (add_comm _ _).trans ee

private theorem scalarFactor_one : scalarFactor π sur χ 1 1 = 0 := by
  have hf : factor π sur 1 1 = 1 := by
    apply Subtype.ext
    simp [factor, sec_one]
  simp [scalarFactor, hf]

variable (A : Rep.{u} k Q)

private def factorMap : A.ρ.invariants →ₗ[k] cocycles₂ A where
  toFun z := ⟨fun gh => scalarFactor π sur χ gh.1 gh.2 • (z : A),
    (mem_cocycles₂_iff _).mpr (fun g h j => by
      rw [map_smul, z.property g, ← add_smul, ← add_smul]
      exact congrArg (fun b : k => b • (z : A)) (scalarFactor_assoc π sur χ inv g h j))⟩
  map_add' x y := by
    apply Subtype.ext
    funext gh
    exact smul_add _ _ _
  map_smul' a x := by
    apply Subtype.ext
    funext gh
    exact smul_comm _ _ _

private theorem lift_prescribed (z : A.ρ.invariants)
    (hzero : H2π A (factorMap π sur χ inv A z) = 0) : ∃ d : G → A,
      (∀ x y, d (x*y) = d x + A.ρ (π x) (d y)) ∧
      ∀ x : π.ker, d x.val = (χ x).toAdd • (z : A) := by
  obtain ⟨b, hb⟩ := (H2π_eq_zero_iff _).mp hzero
  have hb' (q r : Q) : A.ρ q (b r) - b (q*r) + b q =
      scalarFactor π sur χ q r • (z : A) := congrFun hb (q,r)
  have hb1 : b 1 = 0 := by
    simpa only [one_mul, map_one, one_apply_eq_self, sub_self, zero_add,
      scalarFactor_one, zero_smul] using hb' 1 1
  let d : G → A := fun x => (χ (coord π sur x)).toAdd • (z : A) + b (π x)
  refine ⟨d, ?_, ?_⟩
  · intro x y
    change (χ (coord π sur (x*y))).toAdd • (z : A) + b (π (x*y)) = _
    rw [coordinate_mul, map_mul χ, map_mul χ, inv]
    change (((χ (coord π sur x)).toAdd + (χ (coord π sur y)).toAdd) +
      scalarFactor π sur χ (π x) (π y)) • (z : A) + b (π (x*y)) =
      ((χ (coord π sur x)).toAdd • (z : A) + b (π x)) +
      A.ρ (π x) ((χ (coord π sur y)).toAdd • (z : A) + b (π y))
    rw [map_mul π, add_smul, add_smul, map_add, map_smul, z.property (π x), ← hb']
    abel
  · intro x
    have he : π x.val = 1 := x.property
    have hc : coord π sur x.val = x := by
      apply Subtype.ext
      change x.val * (sec π sur (π x.val))⁻¹ = x.val
      simp [he, sec_one]
    simp [d, he, hc, hb1]

include sur inv in

theorem lift_prescribed_of_scalar_boundaries (z : A.ρ.invariants)
    (kill : ∀ β : cocycles₂ (Rep.trivial k Q k), β (1,1) = 0 →
      (fun g : Q × Q => β g • (z : A)) ∈ coboundaries₂ A) : ∃ d : G → A,
      (∀ x y, d (x*y) = d x + A.ρ (π x) (d y)) ∧
      ∀ x : π.ker, d x.val = (χ x).toAdd • (z : A) := by
  let β : cocycles₂ (Rep.trivial k Q k) := ⟨fun q => scalarFactor π sur χ q.1 q.2,
    (mem_cocycles₂_iff _).mpr (fun g h j => scalarFactor_assoc π sur χ inv g h j)⟩
  exact lift_prescribed π sur χ inv A z ((H2π_eq_zero_iff _).mpr
    (kill β (scalarFactor_one π sur χ)))

include sur inv in

theorem lift_scalar_character [FiniteDimensional k A.ρ.invariants]
    [FiniteDimensional k (H2 A)] (h : finrank k (H2 A) < finrank k A.ρ.invariants) :
    ∃ z : A.ρ.invariants, z ≠ 0 ∧ ∃ d : G → A,
      (∀ x y, d (x*y) = d x + A.ρ (π x) (d y)) ∧
      ∀ x : π.ker, d x.val = (χ x).toAdd • (z : A) := by
  let θ := (H2π A).hom.comp (factorMap π sur χ inv A)
  obtain ⟨z, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := θ) h)
  have hzero : H2π A (factorMap π sur χ inv A z) = 0 := hz
  exact ⟨z,hn,lift_prescribed π sur χ inv A z hzero⟩

end
end MannPeriodic.Transgression

namespace MannPeriodic.LiftedCharacter
open MannOdd MannOdd.Transport MannOdd.ElementaryQuotients MannOdd.RelativeCocycles
open MannPeriodic.Residual Module CategoryTheory groupCohomology
open Subgroup
noncomputable section
variable {P : Type} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]

theorem exists_character (hP : IsPGroup p P) (hmany : ¬ Subsingleton (MaximumElementaryAt p P)) :
    ∃ χ : J p P →* Multiplicative (ZMod p), Function.Surjective χ ∧
      (∀ g (j : J p P), χ (MulAut.conjNormal g j) = χ j) ∧
      ∀ j : J p P, j.val ∈ T p P → χ j = 1 := by
  let V := relativeGenerators p (J p P) (T p P)
  letI : FiniteDimensional (ZMod p) V := by
    change FiniteDimensional (ZMod p) (Additive (PeriodicAutomorphismSequences.Elementary.modPAbelianization p
      ((J p P).map (QuotientGroup.mk' (T p P)))))
    infer_instance
  have hd : 2 ≤ finrank (ZMod p) V := two_le_thompson_generator_rank hP hmany
  letI : Nontrivial V := Module.finrank_pos_iff.mp (show 0 < finrank (ZMod p) V by omega)
  obtain ⟨l, hl, hfix, _⟩ := SquareZero.exists_invariant_functional hP V
  let π := generatorProjection p (J p P) (T p P)
  let χ := l.toAddMonoidHom.toMultiplicative.comp π
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨v,hv⟩ := hl a.toAdd
    obtain ⟨j,hj⟩ := generatorProjection_surjective p (J p P) (T p P) (Multiplicative.ofAdd v)
    exact ⟨j, show χ j = a by change Multiplicative.ofAdd (l (π j).toAdd) = a
                              rw [show π j = _ from hj]
                              exact congrArg Multiplicative.ofAdd hv⟩
  · intro g j
    apply Multiplicative.toAdd.injective
    change l (generatorProjection p (J p P) (T p P) (MulAut.conjNormal g j)).toAdd = _
    rw [generatorProjection_conj, hfix]
    rfl
  · intro j hj
    have hq : (QuotientGroup.mk' (T p P)).subgroupMap (J p P) j = 1 :=
      Subtype.ext ((QuotientGroup.eq_one_iff j.val).mpr hj)
    have he : π j = 1 := by
      change PeriodicAutomorphismSequences.Elementary.modPProjection p _
        ((QuotientGroup.mk' (T p P)).subgroupMap (J p P) j) = 1
      rw [hq, map_one]
    change l.toAddMonoidHom.toMultiplicative (π j) = 1
    rw [he, map_one]

private def twist (B : Subgroup P) [B.Normal] [IsMulCommutative B]
    (d : P → B) (hd : ∀ x y, d (x*y) = d x * MulAut.conjNormal x (d y))
    (hkill : ∀ b : B, d b.val = 1) : MulAut P := by
  have left (b : B) (x : P) : d (b.val * x) = d x := by
    rw [hd, hkill, one_mul, MulAut.conjNormal_val, MulAut.conj_apply]
    exact mul_inv_eq_iff_eq_mul.mpr (mul_comm b (d x))
  exact {
    toFun := fun x => (d x).val * x
    invFun := fun x => (d x)⁻¹.val * x
    left_inv := fun x => by
      change (d ((d x).val * x))⁻¹.val * ((d x).val * x) = x
      rw [left]; simp
    right_inv := fun x => by
      have h := left (d x)⁻¹ x
      change d ((d x)⁻¹.val * x) = d x at h
      change (d ((d x)⁻¹.val * x)).val * ((d x)⁻¹.val * x) = x
      rw [h]
      simp
    map_mul' := fun x y => by
      rw [hd, Subgroup.coe_mul, MulAut.conjNormal_apply]
      group }

omit [Finite P] in
private theorem twist_apply (B : Subgroup P) [B.Normal] [IsMulCommutative B]
    (d : P → B) (hd : ∀ x y, d (x*y) = d x * MulAut.conjNormal x (d y))
    (hkill : ∀ b : B, d b.val = 1) (x : P) :
    twist B d hd hkill x = (d x).val * x := rfl

theorem exists_lifted_automorphism (hP : IsPGroup p P) (hmany : ¬ Subsingleton (MaximumElementaryAt p P))
    (h2 : finrank (ZMod p) (H2 (Thompson.thompsonRep p P)) <
      finrank (ZMod p) (Thompson.thompsonRep p P).ρ.invariants) :
    ∃ (β : MulAut P) (L : Subgroup P), L ≤ U p P ∧ Nat.card L = p ∧
      (∀ t ∈ T p P, β t = t) ∧ (∀ x : P, β x * x⁻¹ ∈ T p P) ∧
      (∀ j ∈ J p P, β j * j⁻¹ ∈ L) ∧ (∃ j ∈ J p P, β j ≠ j) := by
  classical
  let A := Thompson.thompsonRep p P
  let k := ZMod p
  let Q := P ⧸ J p P
  let π := QuotientGroup.mk' (J p P)
  letI : Fintype Q := Fintype.ofFinite Q
  letI : FiniteDimensional k (H2 A) := Module.Finite.of_surjective (H2π A).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let e : π.ker ≃* J p P := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' _)
  obtain ⟨χ, hs, hi, hk⟩ := exists_character hP hmany
  let χ' := χ.comp e.toMonoidHom
  have invariant (x : P) (y : π.ker) : χ' (MulAut.conjNormal x y) = χ' y := hi x (e y)
  obtain ⟨z, hz, d, hd, hj⟩ := Transgression.lift_scalar_character π
    (QuotientGroup.mk'_surjective _) χ' invariant A h2
  let δ : P → T p P := fun x => (d x).toMul
  have hδ (x y : P) : δ (x*y) = δ x * MulAut.conjNormal x (δ y) :=
    congrArg Additive.toMul (hd x y)
  have hJ (j : J p P) : d j.val = (χ j).toAdd • (z : A) := hj (e.symm j)
  have kill (t : T p P) : δ t.val = 1 := by
    let j : J p P := ⟨t.val, t.property.1⟩
    apply Additive.ofMul.injective
    change d j.val = 0
    rw [hJ j, hk j t.property]
    exact zero_smul k (z : A)
  let β := twist (T p P) δ hδ kill
  have dis (x : P) : β x * x⁻¹ = (δ x).val := by
    rw [show β x = (δ x).val * x from twist_apply _ _ _ _ _]
    simp [mul_assoc]
  let i : Multiplicative k →* P := {
    toFun s := ((s.toAdd • (z : A)).toMul : T p P).val
    map_one' := by change (((0 : k) • (z : A)).toMul : T p P).val = 1; rw [zero_smul]; rfl
    map_mul' s t := by
      change (((s.toAdd + t.toAdd) • (z : A)).toMul : T p P).val = _
      rw [add_smul]; rfl }
  have hinj : Function.Injective i := by
    apply (injective_iff_map_eq_one i).mpr
    intro a ha
    have zero : a.toAdd • (z : A) = 0 := by
      apply Additive.toMul.injective
      exact Subtype.ext ha
    exact (smul_eq_zero.mp zero).elim (fun h => Multiplicative.toAdd.injective h)
      (fun h => (hz (Subtype.ext h)).elim)
  have hsize : Nat.card i.range = p := by
    exact (Nat.card_congr (Equiv.ofInjective i hinj)).symm.trans (Nat.card_zmod p)
  have dispJ (j : J p P) : β j.val * j.val⁻¹ = i (χ j) := by
    rw [dis]
    exact congrArg (fun x : A => (x.toMul : T p P).val) (hJ j)
  refine ⟨β, i.range, ?_, hsize, ?_, fun x => dis x ▸ (δ x).property,
    fun j h => ⟨χ ⟨j,h⟩, (dispJ ⟨j,h⟩).symm⟩, ?_⟩
  · rintro _ ⟨a,rfl⟩
    let v : A.ρ.invariants := a.toAdd • z
    exact ((relativeInvariantsEquiv (J p P) p Thompson.centralRoots_le_thompson) v).property
  · intro t ht
    have ht' := kill ⟨t,ht⟩
    rw [show β t = (δ t).val * t from twist_apply _ _ _ _ _, ht', coe_one, one_mul]
  · obtain ⟨j,hj'⟩ := hs (Multiplicative.ofAdd 1)
    refine ⟨j.val, j.property, fun he => ?_⟩
    have hx := dispJ j
    rw [he, mul_inv_cancel, hj'] at hx
    have he' := hinj ((map_one i).trans hx)
    exact (zero_ne_one : (0 : k) ≠ 1) (congrArg Multiplicative.toAdd he')

theorem card_relative_defect_one
    (hd : finrank (ZMod p) (Thompson.thompsonRep p P).ρ.invariants =
      finrank (ZMod p) (H1 (Thompson.thompsonRep p P)) + 1) :
    Nat.card (relativeGroup (J p P) p) * p = Nat.card (T p P) := by
  classical
  let Q := P ⧸ J p P
  letI : Fintype Q := Fintype.ofFinite Q
  let A := Thompson.thompsonRep p P
  let ρ := quotientAction (J p P) p
  have hc : Nat.card (relativeGroup (J p P) p) = Nat.card (cocycles ρ) :=
    (Nat.card_congr (Equiv.ofInjective (relativeHom (J p P) p) (relativeHom_injective (J p P) p))).symm
  have eqn : Function.Bijective (nativeCocycle ρ p) := by
    constructor
    · intro d e h
      apply Subtype.ext
      exact congrArg (fun c : cocycles₁ A => fun g => (c.val g).toMul) h
    · intro z
      let f : Q → T p P := fun g => (z.val g).toMul
      refine ⟨⟨f, ?_⟩, rfl⟩
      intro g h
      have he := (mem_cocycles₁_iff _).mp z.property g h
      change f (g*h) = ρ g (f h) * f g at he
      change f (g*h) = f g * ρ g (f h)
      rw [he, mul_comm]
  rw [hc, Nat.card_congr (Equiv.ofBijective _ eqn)]
  change Nat.card (cocycles₁ A) * p = Nat.card A
  have dim := Restriction.cocycleDimension A
  change finrank (ZMod p) A.ρ.invariants = finrank (ZMod p) (H1 A) + 1 at hd
  have hs : finrank (ZMod p) (cocycles₁ A) + 1 = finrank (ZMod p) A := by omega
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := cocycles₁ A),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := A), Nat.card_zmod, ← hs, pow_succ]

end
end MannPeriodic.LiftedCharacter

namespace MannPeriodic.DirectFactors
open MannOdd MannOdd.Transport MannOdd.StrictTransport Subgroup

private theorem twice_le_of_strict_subgroup {G : Type*} [Group G] [Finite G]
    (E L : Subgroup G) (h : E < L) : 2 * Nat.card E ≤ Nat.card L := by
  have ht : Nat.card E < Nat.card L :=
    lt_of_le_of_ne (card_le_of_le h.le) fun eq => h.ne (eq_of_le_of_card_ge h.le eq.ge)
  obtain ⟨k,hk⟩ := card_dvd_of_le h.le
  have h2 : 2 ≤ k := by
    by_contra! hklt
    interval_cases k <;> simp_all
  exact (Nat.mul_le_mul_right _ h2).trans_eq ((Nat.mul_comm _ _).trans hk.symm)

theorem double_involution_subgroup {G : Type*} [Group G] [Finite G] (E : Subgroup G)
    (he : IsElementaryAt 2 E) (s : G) (hs : s ^ 2 = 1)
    (hc : ∀ x ∈ E, Commute s x) (hout : s ∉ E) :
    IsElementaryAt 2 (E ⊔ zpowers s) ∧ 2 * Nat.card E ≤ Nat.card (E ⊔ zpowers s : Subgroup G) := by
  let L := E ⊔ zpowers s
  have hcyc : IsElementaryAt 2 (zpowers s) := by
    rw [zpowers_eq_closure]
    apply elementary_closure
    · rintro _ (rfl : _ = _)
      exact hs
    · rintro _ (rfl : _ = _) _ (rfl : _ = _)
      rfl
  have hL : IsElementaryAt 2 L := elementary_sup_of_commuting he hcyc (by
    rintro x hx _ ⟨n, rfl⟩
    exact (hc x hx).symm.zpow_right n)
  have hlt : E < L := lt_of_le_of_ne le_sup_left fun h =>
    hout (h.ge (mem_sup_right (mem_zpowers s)))
  exact ⟨hL, twice_le_of_strict_subgroup E L hlt⟩

theorem double_by_involution {G : Type*} [Group G] [Finite G] (E : Subgroup G)
    (he : IsElementaryAt 2 E) (s : G) (hs : s ^ 2 = 1)
    (hc : ∀ x ∈ E, Commute s x) (hout : s ∉ E) :
    2 * Nat.card E ≤ maximumOrder 2 G := by
  obtain ⟨hL, hcard⟩ := double_involution_subgroup E he s hs hc hout
  exact hcard.trans (elementary_card_le hL)

theorem quadruple_by_involutions {G : Type*} [Group G] [Finite G] (E : Subgroup G)
    (he : IsElementaryAt 2 E) (s t : G) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1)
    (hcs : ∀ x ∈ E, Commute s x) (hct : ∀ x ∈ E, Commute t x) (hst : Commute t s)
    (hos : s ∉ E) (hot : t ∉ E ⊔ zpowers s) :
    ∃ K : Subgroup G, IsElementaryAt 2 K ∧ 4 * Nat.card E ≤ Nat.card K := by
  obtain ⟨hF,hEF⟩ := double_involution_subgroup E he s hs hcs hos
  have hcent : E ⊔ zpowers s ≤ centralizer ({t} : Set G) :=
    sup_le (fun x hx => mem_centralizer_singleton_iff.mpr (hct x hx).symm.eq)
      (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr hst.symm.eq))
  obtain ⟨hK,hFK⟩ := double_involution_subgroup (E ⊔ zpowers s) hF t ht
    (fun x hx => (mem_centralizer_singleton_iff.mp (hcent hx)).symm) hot
  exact ⟨_, hK, by omega⟩

private theorem card_kernel_image {G Q : Type*} [Group G] [Group Q] [Finite G]
    (q : G →* Q) (E : Subgroup G) :
    Nat.card E = Nat.card (E.subgroupOf q.ker) * Nat.card (q.comp E.subtype).range := by
  let f := q.comp E.subtype
  let equiv : f.ker ≃ (E.subgroupOf q.ker) := {
    toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
    invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Nat.card_congr equiv, ← index_ker f]
  exact f.ker.card_mul_index.symm

theorem centralizing_involution_maximumOrder {P Q : Type*} [Group P] [Group Q] [Finite P] [Finite Q]
    (q : P →* Q) (hQ : Nat.card Q = 4) (s : P) (hs : s ^ 2 = 1)
    (hsq : q s ≠ 1) (hsc : ∀ x ∈ q.ker, Commute s x) (hnc : s ∉ center P) :
    maximumOrder 2 P = 2 * maximumOrder 2 q.ker := by
  classical
  obtain ⟨B,hB⟩ := Thompson.maximum_nonempty (G := q.ker) 2
  obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := P) 2
  apply le_antisymm
  · let H := q.ker
    let A := E.subgroupOf H
    let f := q.comp E.subtype
    have hA : IsElementaryAt 2 A := ⟨fun x hx => Subtype.ext (hE.1.1 x.val hx),
      fun x hx y hy => Subtype.ext (hE.1.2 _ hx _ hy)⟩
    have hc : Nat.card E = Nat.card A * Nat.card f.range := card_kernel_image q E
    rw [maximumOrder_eq hE, hc]
    by_cases ht : f.range = ⊤
    · have onto := MonoidHom.range_eq_top.mp ht
      obtain ⟨x,hx⟩ := onto (q s)
      let a := s⁻¹ * x.val
      have haH : a ∈ H := by
        change q (s⁻¹ * x.val) = 1
        rw [map_mul, map_inv, show q x.val = q s from hx, inv_mul_cancel]
      have hsx : s*a = x.val := by simp [a]
      have ha2 : a ^ 2 = 1 := by
        have hp := hE.1.1 _ x.property
        rwa [← hsx, (hsc a haH).mul_pow, hs, one_mul] at hp
      have hnot : s ∉ E := by
        intro hse
        apply hnc
        apply mem_center_iff.mpr
        intro y
        obtain ⟨b,hb⟩ := onto (q y)
        have hbk : b.val⁻¹ * y ∈ q.ker := by
          change q (b.val⁻¹ * y) = 1
          rw [map_mul, map_inv, show q b.val = q y from hb, inv_mul_cancel]
        have hcomm := (show Commute s b.val from hE.1.2 s hse b.val b.property).mul_right
          (hsc _ hbk)
        simpa only [mul_inv_cancel_left] using! hcomm.symm.eq
      have haNot : a ∉ E := by
        intro ha
        apply hnot
        have hh := E.mul_mem x.property (E.inv_mem ha)
        change x.val * a⁻¹ ∈ E at hh
        rwa [← hsx, mul_inv_cancel_right] at hh
      let b : H := ⟨a,haH⟩
      have hca (y : H) (hy : y ∈ A) : Commute b y := by
        apply Subtype.ext
        exact ((hsc y.val y.property).inv_left.mul_left
          (show Commute x.val y.val from hE.1.2 _ x.property _ hy)).eq
      have hdouble := double_by_involution A hA b (Subtype.ext ha2) hca
        (show b ∉ A from haNot)
      have h4 : Nat.card f.range = 4 := by
        rw [ht, Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup Q) ≃* Q).toEquiv, hQ]
      rw [h4]
      change Nat.card A * 4 ≤ 2 * maximumOrder 2 H
      omega
    · have hindex := f.range.one_lt_index_of_ne_top ht
      have hsize := f.range.card_mul_index
      rw [hQ] at hsize
      have hsmall : Nat.card f.range ≤ 2 := by
        have hle := Nat.mul_le_mul_left (Nat.card f.range) hindex
        omega
      calc
        Nat.card A * Nat.card f.range ≤ maximumOrder 2 H * 2 :=
          Nat.mul_le_mul (elementary_card_le hA) hsmall
        _ = 2 * maximumOrder 2 H := Nat.mul_comm _ _
  · let D := B.map q.ker.subtype
    have hD : IsElementaryAt 2 D := elementary_map q.ker.subtype hB.1
    have hDK : D ≤ q.ker := by
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    have hout : s ∉ D := fun h => hsq (hDK h)
    have hBcard : Nat.card B = Nat.card D :=
      Nat.card_congr (B.equivMapOfInjective q.ker.subtype Subtype.val_injective).toEquiv
    rw [maximumOrder_eq hB, hBcard]
    exact double_by_involution D hD s hs (fun x hx => hsc x (hDK hx)) hout

theorem central_dihedral_maximumOrder {P Q : Type*} [Group P] [Group Q] [Finite P] [Finite Q]
    (q : P →* Q) (hQ : Nat.card Q = 4) (s t : P) (hs : s ^ 2 = 1)
    (hsq : q s ≠ 1) (hsc : ∀ x ∈ q.ker, Commute s x) (hst : ¬ Commute s t) :
    maximumOrder 2 P = 2 * maximumOrder 2 q.ker :=
  centralizing_involution_maximumOrder q hQ s hs hsq hsc fun h =>
    hst (mem_center_iff.mp h t).symm

end MannPeriodic.DirectFactors

namespace MannPeriodic.TwoMultipleLift
open MannOdd MannOdd.Transport MannOdd.RelativeCocycles MannOdd.StrictTransport Subgroup
open MannPeriodic.Residual MannPeriodic.TwoRankGeometry Module groupCohomology

theorem elementary_card_le_in {p : ℕ} {P : Type*} [Group P] [Finite P] {E H : Subgroup P}
    (he : IsElementaryAt p E) (h : E ≤ H) : Nat.card E ≤ maximumOrder p H := by
  have hs : IsElementaryAt p (E.subgroupOf H) :=
    ⟨fun x hx => Subtype.ext (he.1 x.val hx),fun x hx y hy => Subtype.ext (he.2 x.val hx y.val hy)⟩
  rw [← Nat.card_congr (subgroupOfEquivOfLe h).toEquiv]
  exact elementary_card_le hs

private theorem commutes_inner {P : Type*} [Group P] (β : MulAut P) (y : P)
    (h : β y * y⁻¹ ∈ center P) : Commute β (MulAut.conj y) := by
  change β * MulAut.conj y = MulAut.conj y * β
  ext x
  have hz := mem_center_iff.mp h (y * β x * y⁻¹)
  rw [MulAut.mul_apply,MulAut.mul_apply,MulAut.conj_apply,map_mul,map_mul,map_inv,MulAut.conj_apply]
  calc
    β y * β x * (β y)⁻¹ = (β y*y⁻¹) * (y * β x * y⁻¹) * (β y*y⁻¹)⁻¹ := by group
    _ = _ := by rw [← hz]; group

theorem multiple_lifted_witness {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (hmany : ¬ Subsingleton (MaximumElementaryAt 2 P)) (hJ : Thompson.thompson 2 P ≤ frattini P)
    (hU : Nat.card (elementaryCenter (⊤ : Subgroup P) 2) = 2)
    (h2 : finrank (ZMod 2) (H2 (Thompson.thompsonRep 2 P)) <
      finrank (ZMod 2) (Thompson.thompsonRep 2 P).ρ.invariants) :
    maximumOrder 2 P ≤ maximumOrder 2 (headSocleKernel 2 P) := by
  classical
  obtain ⟨β,L,hLU,_,hfix,hdisp,hjoin,hmoves⟩ :=
    LiftedCharacter.exists_lifted_automorphism hP hmany h2
  have hUT : U 2 P ≤ T 2 P := fun x hx =>
    ⟨Thompson.centralRoots_le_thompson hx,fun y _ => hx.2.1 y (mem_top _),hx.2.2⟩
  have hself : elementaryCenter (T 2 P) 2 = T 2 P :=
    le_antisymm (elementaryCenter_le _ _) fun x hx =>
      ⟨hx,fun y hy => hx.2.1 y hy.1,hx.2.2⟩
  have hrel : β ∈ relativeGroup (T 2 P) 2 :=
    (mem_relativeGroup_iff _ _ _).mpr ⟨hfix,fun x => hself.symm ▸ hdisp x⟩
  have hβ := relative_in_kernel (T 2 P) hUT ((elementaryCenter_le _ _).trans hJ) hrel
  have moved : ∃ E ∈ MaximumElementaryAt 2 P, ∃ e ∈ E, β e ≠ e := by
    by_contra! hn
    have h : J 2 P ≤ β.toMonoidHom.eqLocus (MonoidHom.id P) := sSup_le fun E hE x hx => hn E hE x hx
    obtain ⟨z,hz,hm⟩ := hmoves
    exact hm (h hz)
  obtain ⟨E,hE,e,he,hmove⟩ := moved
  let I := E.map (MulAut.conj : P →* MulAut P)
  have hout : β ∉ I := by
    rintro ⟨x,hx,rfl⟩
    apply hmove
    change x*e*x⁻¹ = e
    rw [hE.1.2 x hx e he,mul_assoc,mul_inv_cancel,mul_one]
  have hc : ∀ a ∈ I, Commute β a := by
    rintro _ ⟨x,hx,rfl⟩
    apply commutes_inner
    have d := hLU (hjoin x (Thompson.maximum_le hE hx))
    exact mem_center_iff.mpr fun y => (d.2.1 y (mem_top _)).eq.symm
  have hel := elementary_map (MulAut.conj : P →* MulAut P) hE.1
  obtain ⟨hD,hDI⟩ := DirectFactors.double_involution_subgroup I hel β
    (relativeGroup_pow_eq_one _ _ hrel) hc hout
  have hI : I ≤ headSocleKernel 2 P := by
    rintro _ ⟨x,_,rfl⟩
    exact inners_in_kernel x
  have hDle : I ⊔ zpowers β ≤ headSocleKernel 2 P := sup_le hI (zpowers_le.mpr hβ)
  have card := card_innerImage_times_kernel E
  rw [Nat.card_congr (centerPartEquiv E hE),hU,Nat.mul_comm] at card
  rw [maximumOrder_eq hE,← card]
  exact hDI.trans (elementary_card_le_in hD hDle)

end MannPeriodic.TwoMultipleLift

namespace MannOdd.Thompson
open Subgroup Transport RelativeCocycles
variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

theorem cyclic_of_frattini_quotient (X : Subgroup G) [X.Normal] (hX : X ≤ frattini G)
    (hc : IsCyclic (G ⧸ X)) : IsCyclic G := by
  let π := QuotientGroup.mk' X
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective X g
  have hz : (zpowers x).map π = ⊤ := by rw [MonoidHom.map_zpowers, hx, hg]
  have hsu := congrArg (Subgroup.comap π) hz
  rw [Subgroup.comap_map_eq, Subgroup.comap_top] at hsu
  have htop : zpowers x ⊔ frattini G = ⊤ := by
    apply top_unique
    rw [← hsu]
    exact sup_le_sup_left ((QuotientGroup.ker_mk' X).le.trans hX) _
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, frattini_nongenerating htop⟩

end MannOdd.Thompson

namespace MannPeriodic.TwoMultipleRank
open Subgroup Module groupCohomology MannOdd MannOdd.Transport MannOdd.RelativeCocycles
open MannOdd.StrictTransport MannOdd.RelativeRestriction MannOdd.ElementaryQuotients
open MannPeriodic.Residual MannPeriodic.TwoRankGeometry
variable {P : Type} [Group P] [Finite P]

private theorem count (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    [FiniteDimensional (ZMod 2) A] : Nat.card A = 2 ^ finrank (ZMod 2) A := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]

theorem strict_relative_order
    (drop : maximumOrder 2 (headSocleKernel 2 P) < maximumOrder 2 P)
    (X D : Subgroup P) [X.Normal] (hU : U 2 P ≤ X) (hX : X ≤ frattini P)
    (hDX : D ≤ X) (hBD : elementaryCenter X 2 ≤ D) (he : IsElementaryAt 2 D)
    (E : MaximumElementaryAt 2 P) :
    Nat.card D * Nat.card (H1 (relativeRepresentation X 2)) < Nat.card E.val * Nat.card (U 2 P) := by
  let K := headSocleKernel 2 P
  let F := relativeGroup X 2 ⊔ D.map MulAut.conj
  have hFK : F ≤ K := sup_le (relative_in_kernel X hU hX) (by
    rintro _ ⟨x,_,rfl⟩
    exact inners_in_kernel x)
  have hF : IsElementaryAt 2 F := elementary_actorProduct (RankDropGeometry.elementary_relative X) he
    (fun a ha => ((mem_relativeGroup_iff X 2 a).mp ha).1) hDX
  have hc : IsElementaryAt 2 (F.subgroupOf K) :=
    ⟨fun x hx => Subtype.ext (hF.1 _ hx),fun x hx y hy => Subtype.ext (hF.2 _ hx _ hy)⟩
  have hlt := (elementary_card_le hc).trans_lt drop
  rw [Nat.card_congr (subgroupOfEquivOfLe hFK).toEquiv, maximumOrder_eq E.property] at hlt
  let Z := (center P).subgroupOf D
  let i (z : Z) : U 2 P := ⟨z.val.val,mem_top _,fun y _ =>
    (mem_center_iff.mp z.property y).symm, he.1 _ z.val.property⟩
  have hZ := Nat.card_le_card_of_injective i (fun x y h => Subtype.ext
    (Subtype.ext (congrArg (fun z : U 2 P => z.val) h)))
  rw [← card_crossedH1_eq_card_relativeH1 X 2, ← card_relative_sup_innerImage X D 2 hDX hBD he.1]
  exact (Nat.mul_lt_mul_of_pos_right hlt (Nat.card_pos (α := Z))).trans_le (Nat.mul_le_mul_left _ hZ)

private theorem motion_strict
    (drop : maximumOrder 2 (headSocleKernel 2 P) < maximumOrder 2 P)
    (X : Subgroup P) [X.Normal] (hU : U 2 P ≤ X) (hX : X ≤ frattini P)
    (E : MaximumElementaryAt 2 P) (g : P) (hg : g ∈ E.val) (s : ℕ)
    (hs : Nat.card (E.val.map (QuotientGroup.mk' X)) ≤ 2 ^ s) :
    let A := relativeRepresentation X 2
    finrank (ZMod 2) (LinearMap.range (motion A (QuotientGroup.mk' X g))) +
      ((finrank (ZMod 2) (H1 A) + 1) - finrank (ZMod 2) A.ρ.invariants) ≤ s := by
  let B := elementaryCenter X 2
  let C := E.val ⊓ X
  let D := B ⊔ C
  let K := B ⊓ E.val
  let I := E.val.map (QuotientGroup.mk' X)
  let A := relativeRepresentation X 2
  let M := LinearMap.range (motion A (QuotientGroup.mk' X g))
  have hBC : ∀ z ∈ B, ∀ y ∈ C, Commute z y := fun z hz y hy => hz.2.1 y hy.2
  have hD : IsElementaryAt 2 D := elementary_sup_of_commuting
    ⟨fun _ hz => hz.2.2, fun _ hz _ hy => (hz.2.1 _ hy.1).eq⟩
    ⟨fun _ hy => E.property.1.1 _ hy.1,fun _ hy _ hz => E.property.1.2 _ hy.1 _ hz.1⟩ hBC
  have he : B ⊓ C = K := le_antisymm (fun _ h => ⟨h.1,h.2.1⟩)
    (fun _ h => ⟨h.1,h.2,elementaryCenter_le X 2 h.1⟩)
  have hDK := card_sup_mul_card_inf B C (le_normalizer_of_commuting hBC)
  rw [he] at hDK
  have hEI : Nat.card I * Nat.card C = Nat.card E.val := card_quotient_image_mul_inf X E.val
  have hMK : Nat.card M * Nat.card K ≤ Nat.card B := motion_card_mul_intersection_le 2 X E.val E.property.1 g hg
  have hMD : Nat.card M * Nat.card C ≤ Nat.card D := by
    apply Nat.le_of_mul_le_mul_right (c := Nat.card K) _ Nat.card_pos
    calc
      Nat.card M * Nat.card C * Nat.card K = Nat.card M * Nat.card K * Nat.card C := by ac_rfl
      _ ≤ Nat.card B * Nat.card C := Nat.mul_le_mul_right _ hMK
      _ = Nat.card D * Nat.card K := hDK.symm
  have hm := (Nat.le_of_mul_le_mul_right (hMD.trans ((E.property.2 D hD).trans_eq hEI.symm))
    Nat.card_pos).trans hs
  have hco := strict_relative_order drop X D hU hX (sup_le (elementaryCenter_le X 2) inf_le_right) le_sup_left hD E
  have hh : Nat.card M * Nat.card (H1 A) < Nat.card I * Nat.card (U 2 P) := by
    apply Nat.lt_of_mul_lt_mul_right (a := Nat.card C)
    calc
      Nat.card M * Nat.card (H1 A) * Nat.card C = Nat.card M * Nat.card C * Nat.card (H1 A) := by ac_rfl
      _ ≤ Nat.card D * Nat.card (H1 A) := Nat.mul_le_mul_right _ hMD
      _ < Nat.card E.val * Nat.card (U 2 P) := hco
      _ = Nat.card I * Nat.card (U 2 P) * Nat.card C := by rw [← hEI]; ac_rfl
  have h := hh.trans_le (Nat.mul_le_mul_right (Nat.card (U 2 P)) hs)
  change Nat.card M * Nat.card (H1 A) < 2 ^ s * Nat.card (elementaryCenter (⊤ : Subgroup P) 2) at h
  rw [← card_relative_invariants_eq_card_elementaryCenter X 2 hU] at h
  change Nat.card M * Nat.card (H1 A) < 2 ^ s * Nat.card A.ρ.invariants at h
  rw [count M] at h hm
  rw [count (H1 A),count A.ρ.invariants,← pow_add,← pow_add] at h
  have h0 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hm
  have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  change finrank (ZMod 2) M + ((finrank (ZMod 2) (H1 A) + 1) - finrank (ZMod 2) A.ρ.invariants) ≤ s
  omega

theorem strict_dimension_le_order (hP : IsPGroup 2 P)
    (drop : maximumOrder 2 (headSocleKernel 2 P) < maximumOrder 2 P)
    (hmany : ¬ Subsingleton (MaximumElementaryAt 2 P)) (hJ : J 2 P ≤ frattini P)
    (hq : 2 ≤ Nat.card (P ⧸ J 2 P)) :
    finrank (ZMod 2) (Thompson.thompsonRep 2 P) ≤ Nat.card (P ⧸ J 2 P) := by
  classical
  let T₀ := T 2 P
  let J₀ := J 2 P
  let k := ZMod 2
  have hr := two_le_thompson_generator_rank hP hmany
  obtain ⟨V,f,hf,hV,hdim,hψ,hn,hTX,hXJ⟩ := exists_normal_elementary_quotient hP J₀ T₀
    (elementaryCenter_le J₀ 2) 2 hr
  letI : FiniteDimensional (ZMod 2) V := hV
  let ψ := projectToQuotient J₀ T₀ f
  let X := ψ.ker.map J₀.subtype
  letI : X.Normal := hn
  let η := ambientImageEquiv ψ hψ
  let A := relativeRepresentation X 2
  let W := J₀.map (QuotientGroup.mk' X)
  let R := MannOdd.Restriction.restrictRep W.subtype A
  let b := finrank k (H1 A) + 1 - finrank k A.ρ.invariants
  haveI : FiniteDimensional k R := inferInstanceAs (FiniteDimensional k A)
  letI : Fintype W := Fintype.ofFinite W
  have hsize : Nat.card W = 2 ^ 2 := by
    rw [Nat.card_congr η.toEquiv]
    change Nat.card V = 2 ^ 2
    rw [count V, hdim]
  have hU : U 2 P ≤ X := fun x hx => hTX ⟨Thompson.centralRoots_le_thompson hx,
    fun y _ => hx.2.1 y (mem_top y),hx.2.2⟩
  let π := η.toMonoidHom.comp ((QuotientGroup.mk' X).subgroupMap J₀)
  obtain ⟨basis,hbasis⟩ := exists_basis_from_maxima π
    (η.surjective.comp ((QuotientGroup.mk' X).subgroupMap_surjective J₀))
  choose j E hE hj hcoords using hbasis
  let g : Fin (finrank k V) → W := fun i => (QuotientGroup.mk' X).subgroupMap J₀ (j i)
  have hgen := SmallDefect.basis_lifts_generate 2 basis η g hcoords
  have hmove (i : Fin (finrank k V)) : finrank k (LinearMap.range (motion R (g i))) + b ≤ 2 := by
    apply motion_strict drop X hU (hXJ.trans hJ) ⟨E i,hE i⟩ (j i).val (hj i) 2
    exact (card_le_of_le (map_mono (f := QuotientGroup.mk' X) (Thompson.maximum_le (hE i)))).trans_eq hsize
  have upper := dimension_le_fixed_add_generator_motions R g hgen
    (b := 2 - b) (fun i => Nat.le_sub_of_add_le (hmove i))
  have lower := elementaryQuotient_cohomology_lower_bound R η.toMonoidHom η.surjective
  have restr := MannOdd.Restriction.subgroupRestrictionInequality (hP.to_quotient X) W A
  have full : finrank k (H1 A) + 1 ≤ finrank k A.ρ.invariants + b := by dsimp [b]; omega
  have mult := Nat.mul_le_mul_left W.index full
  simp only [Nat.mul_add, Nat.mul_one] at mult
  change finrank k (H1 R) + W.index * finrank k A.ρ.invariants ≤
    finrank k R.ρ.invariants + W.index * finrank k (H1 A) at restr
  change W.index * finrank k (H1 A) + W.index ≤ W.index * finrank k A.ρ.invariants + W.index * b at mult
  have hpart : finrank k (H1 R) + W.index ≤ finrank k R.ρ.invariants + W.index * b := by omega
  have dim : finrank k R.ρ.invariants = finrank k (Additive T₀) := by
    have hc := Nat.card_congr (restrictedRelativeInvariantsEquiv X J₀ 2 hXJ hTX)
    change Nat.card R.ρ.invariants = Nat.card (Additive T₀) at hc
    rw [count R.ρ.invariants,count (Additive T₀)] at hc
    exact Nat.pow_right_injective (by decide : 1 < 2) hc
  have ix : W.index = Nat.card (P ⧸ J₀) := by
    rw [← Subgroup.index_eq_card]
    apply Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective X)
    simpa only [QuotientGroup.ker_mk'] using! hXJ
  have bpos := hmove ⟨0,by change 0 < finrank (ZMod 2) V; omega⟩
  have ble : b ≤ 2 := by omega
  change finrank k R ≤ finrank k R.ρ.invariants + finrank k V * (2 - b) at upper
  change finrank k V * finrank k R.ρ.invariants + finrank k R.ρ.invariants ≤
    finrank k R + finrank k (H1 R) at lower
  change finrank k V = 2 at hdim
  rw [hdim] at upper lower
  rw [ix] at hpart
  change 2 ≤ Nat.card (P ⧸ J₀) at hq
  change finrank k (Additive T₀) ≤ Nat.card (P ⧸ J₀)
  rw [← dim]
  interval_cases b <;> simp_all only [Nat.mul_zero,Nat.mul_one] <;> omega

theorem strict_multiple_data (hP : IsPGroup 2 P) (hna : commutator P ≠ ⊥)
    (drop : maximumOrder 2 (headSocleKernel 2 P) < maximumOrder 2 P)
    (hmany : ¬ Subsingleton (MaximumElementaryAt 2 P)) (hJ : J 2 P ≤ frattini P) :
    Nat.card (U 2 P) = 2 ∧ finrank (ZMod 2) (H2 (Thompson.thompsonRep 2 P)) <
      finrank (ZMod 2) (Thompson.thompsonRep 2 P).ρ.invariants := by
  let J₀ := J 2 P
  let A := Thompson.thompsonRep 2 P
  let q := Nat.card (P ⧸ J₀)
  have hq : 2 ≤ q := by
    by_contra! hh
    have card : Nat.card (P ⧸ J₀) = 1 := Nat.le_antisymm (by omega) Nat.card_pos
    letI := (Nat.card_eq_one_iff_unique.mp card).1
    letI := Thompson.cyclic_of_frattini_quotient _ hJ (inferInstance : IsCyclic (P ⧸ J₀))
    letI := IsCyclic.commGroup (α := P)
    exact hna (commutator_eq_bot_iff_le_centralizer.mpr fun x _ => mem_centralizer_iff.mpr fun y _ => mul_comm y x)
  obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := P) 2
  have hEJ := Thompson.maximum_le hE
  have cmp := strict_relative_order drop J₀ E Thompson.centralRoots_le_thompson hJ hEJ
    (elementaryCenter_le_maximum hE hEJ) hE.1 ⟨E,hE⟩
  have cc : Nat.card (H1 A) < Nat.card (U 2 P) := Nat.lt_of_mul_lt_mul_left cmp
  have inv := card_relative_invariants_eq_card_elementaryCenter J₀ 2 Thompson.centralRoots_le_thompson
  change Nat.card A.ρ.invariants = Nat.card (U 2 P) at inv
  rw [← inv,count (H1 A),count A.ρ.invariants] at cc
  have hd := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp cc
  have hi := strict_dimension_le_order hP drop hmany hJ hq
  change finrank (ZMod 2) A ≤ q at hi
  have lo := CokernelBounds.first_cohomology_lower (hP.to_quotient J₀) A hd.le
  change q * (finrank (ZMod 2) A.ρ.invariants - finrank (ZMod 2) (H1 A)) + finrank (ZMod 2) (H1 A) ≤ _ at lo
  have hl := Nat.mul_le_mul_left q (show 1 ≤ finrank (ZMod 2) A.ρ.invariants - finrank (ZMod 2) (H1 A) by omega)
  rw [Nat.mul_one] at hl
  have zero : finrank (ZMod 2) (H1 A) = 0 := by omega
  rw [zero, Nat.sub_zero, Nat.add_zero] at lo
  have ub : finrank (ZMod 2) A.ρ.invariants ≤ 1 := Nat.le_of_mul_le_mul_left
    (lo.trans (hi.trans_eq (Nat.mul_one q).symm)) (by omega)
  have fix : finrank (ZMod 2) A.ρ.invariants = 1 := Nat.le_antisymm ub
    (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt hd))
  have h2 := (CokernelBounds.second_cohomology (hP.to_quotient J₀) A hd (by change _ ≤ q+2; omega)).2 zero
  refine ⟨?_,?_⟩
  · rw [← inv,count A.ρ.invariants,fix,pow_one]
  · change finrank (ZMod 2) (H2 A) < finrank (ZMod 2) A.ρ.invariants
    omega

theorem inside_multiple_comparison (hP : IsPGroup 2 P) (hn : commutator P ≠ ⊥)
    (hmany : ¬ Subsingleton (MaximumElementaryAt 2 P)) (hJ : J 2 P ≤ frattini P) :
    maximumOrder 2 P ≤ maximumOrder 2 (headSocleKernel 2 P) := by
  by_contra! drop
  obtain ⟨hu,h2⟩ := strict_multiple_data hP hn drop hmany hJ
  exact (Nat.not_le_of_gt drop) (TwoMultipleLift.multiple_lifted_witness hP hmany hJ hu h2)

end MannPeriodic.TwoMultipleRank

namespace MannPeriodic.DirectFactors
open Subgroup Module MannOdd PeriodicAutomorphismSequences.Elementary MannOdd.RelativeCocycles MannOdd.Transport

theorem central_shear_order_le_kernel {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (hU : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P) :
    Nat.card (elementaryCenter (⊤ : Subgroup P) p) ^
        finrank (ZMod p) (Additive (modPAbelianization p P)) ≤
      maximumOrder p (TwoRankGeometry.headSocleKernel p P) := by
  let U := elementaryCenter (⊤ : Subgroup P) p
  let V := modPAbelianization p P
  let χ := modPProjection p P
  let K := TwoRankGeometry.headSocleKernel p P
  have hc (z : U) : (z : P) ∈ center P :=
    mem_center_iff.mpr fun x => (z.property.2.1 x (mem_top x)).symm
  have hk (z : U) : χ z.val = 1 := by
    have h := hU z.property
    rwa [frattini_eq_modP_ker hP] at h
  let f := CentralCharacters.shearHom U.subtype χ hc hk
  have hf := CentralCharacters.shear_injective U.subtype χ hc hk Subtype.val_injective
    (modPProjection_surjective p P)
  have hK (t : V →* U) : f t ∈ K := by
    refine ⟨fun z hz => ?_, fun x => ?_⟩
    · change (t (χ z) : P) * z = z
      rw [hk ⟨z,hz⟩, map_one]
      exact one_mul _
    · change χ ((t (χ x) : P) * x) = χ x
      rw [χ.map_mul, hk, one_mul]
  let g := f.codRestrict K hK
  have hg : Function.Injective g := fun a b h => hf (congrArg Subtype.val h)
  have hel : IsElementaryAt p g.range := by
    constructor
    · rintro _ ⟨t,rfl⟩
      apply Subtype.ext
      exact CentralCharacters.shear_pow_eq_one U.subtype χ hc hk p
        (fun u => Subtype.ext u.property.2.2) t
    · rintro _ ⟨t,rfl⟩ _ ⟨s,rfl⟩
      exact ((Commute.all t s).map g).eq
  have e := (homAddEquiv V U).trans (AddMonoidHom.toZModLinearMapEquiv p)
  have hsize : Nat.card (V →* U) = Nat.card U ^ finrank (ZMod p) (Additive V) := by
    change Nat.card (Additive (V →* U)) = Nat.card (Additive U) ^ _
    rw [Nat.card_congr e.toEquiv, Module.natCard_eq_pow_finrank (K := ZMod p)
      (V := Additive V →ₗ[ZMod p] Additive U), Module.finrank_linearMap,
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive U), ← pow_mul, Nat.mul_comm]
  rw [← hsize, Nat.card_congr (MonoidHom.ofInjective hg).toEquiv]
  exact elementary_card_le hel

end MannPeriodic.DirectFactors

namespace MannPeriodic.DirectFactors
open Subgroup MannOdd MannOdd.RelativeCocycles

structure ElementarySplit (p : ℕ) (P : Type) [Group P] where
  base : Type
  [baseGroup : Group base]
  [baseFinite : Finite base]
  vectors : Type
  [vectorGroup : AddCommGroup vectors]
  [vectorModule : Module (ZMod p) vectors]
  [vectorFinite : Finite vectors]
  isPGroup : IsPGroup p base
  reduced : elementaryCenter (⊤ : Subgroup base) p ≤ frattini base
  equivalence : base × Multiplicative vectors ≃* P
  nontrivial_vectors : (¬ elementaryCenter (⊤ : Subgroup P) p ≤ frattini P) →
    Nontrivial vectors

attribute [instance] ElementarySplit.baseGroup ElementarySplit.baseFinite
  ElementarySplit.vectorGroup ElementarySplit.vectorModule ElementarySplit.vectorFinite

private theorem split_by_size (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ∀ (P : Type) [Group P] [Finite P], Nat.card P = n → IsPGroup p P →
      Nonempty (ElementarySplit p P) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P _ _ hcard hP
    by_cases hU : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P
    · let V := Fin 0 → ZMod p
      let _ : Unique (Multiplicative V) :=
        ⟨⟨1⟩, fun _ => Multiplicative.toAdd.injective (Subsingleton.elim (α := V) _ _)⟩
      exact ⟨{
        base := P
        vectors := V
        isPGroup := hP
        reduced := hU
        equivalence := MulEquiv.prodUnique
        nontrivial_vectors := fun hn => (hn hU).elim }⟩
    obtain ⟨z,hz,hzΦ⟩ := not_le_iff_exists_mem_notMem.mp hU
    simp only [frattini, Order.radical, mem_iInf, Set.mem_ofPred_eq, not_forall] at hzΦ
    obtain ⟨M,hM,hzM⟩ := hzΦ
    have hz1 : z ≠ 1 := fun h => hzM (h ▸ M.one_mem)
    have ho : orderOf z = p := ((Nat.dvd_prime hp.out).mp
      (orderOf_dvd_of_pow_eq_one hz.2.2)).resolve_left fun h => hz1 (orderOf_eq_one_iff.mp h)
    have hcz : z ∈ center P := mem_center_iff.mpr fun x => (hz.2.1 x (mem_top x)).symm
    let b := split_off_central_prime hcz ho M hM hzM
    have hcardL : Nat.card (zpowers z) = p := (Nat.card_zpowers z).trans ho
    have hm : Nat.card M < n := by
      rw [← hcard, ← Nat.card_congr b.toEquiv, Nat.card_prod, hcardL]
      exact lt_mul_of_one_lt_left Nat.card_pos hp.out.one_lt
    obtain ⟨S⟩ := ih (Nat.card M) hm M rfl (hP.to_subgroup M)
    let L := Multiplicative (ZMod p)
    let j : L ≃* zpowers z := mulEquivOfPrimeCardEq (Nat.card_zmod p) hcardL
    let e₁ : S.base × Multiplicative (S.vectors × ZMod p) ≃*
        S.base × (Multiplicative S.vectors × L) :=
      (MulEquiv.refl _).prodCongr (MulEquiv.prodMultiplicative _ _)
    let e₂ : S.base × (Multiplicative S.vectors × L) ≃* (S.base × Multiplicative S.vectors) × L :=
      MulEquiv.prodAssoc.symm
    let e₃ := S.equivalence.prodCongr j
    exact ⟨{
      base := S.base
      vectors := S.vectors × ZMod p
      isPGroup := S.isPGroup
      reduced := S.reduced
      equivalence := (((e₁.trans e₂).trans e₃).trans MulEquiv.prodComm).trans b
      nontrivial_vectors := fun _ => inferInstance }⟩

theorem exists_elementary_split {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) : Nonempty (ElementarySplit p P) :=
  split_by_size p (Nat.card P) P rfl hP

end MannPeriodic.DirectFactors

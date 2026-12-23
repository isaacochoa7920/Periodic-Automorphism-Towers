import FiniteAutomorphismCycles.NormalLifts

/-! Pass to fixed vectors and descend a presentation through a central cyclic quotient. -/

open scoped IsMulCommutative

namespace MannPeriodic.TwoRegularDescent
open CategoryTheory Module Subgroup
open MannOdd.Restriction MannPeriodic.TwoNormalCount MannPeriodic.TwoFixedCoefficients
noncomputable section
variable {k Q X : Type} [Field k] [Group Q] [AddCommGroup X] [Module k X]

private def translationStabilizer (v : Q → X) : Subgroup Q where
  carrier := {g | ∀ x, v (x*g) = v x}
  one_mem' x := by simp
  mul_mem' := by
    intro a b ha hb x
    exact (congrArg v (mul_assoc x a b).symm).trans ((hb (x*a)).trans (ha x))
  inv_mem' := by
    intro a ha x
    simpa using! (ha (x*a⁻¹)).symm

def pullbackFixed (c : Q) [(zpowers c).Normal] :
    cofree k (Q ⧸ zpowers c) X ≃ₗ[k] fixedVectors (cofree k Q X) c where
  toFun w := ⟨fun x => w (x : Q ⧸ zpowers c),
    (fixedVectors_iff _ _ _).mpr (funext fun x =>
      congrArg w (QuotientGroup.mk_mul_of_mem x (mem_zpowers c)))⟩
  invFun v t := v.val t.out
  left_inv w := funext fun t => congrArg w (Quotient.out_eq' t)
  right_inv v := by
    apply Subtype.ext
    funext x
    have hc : c ∈ translationStabilizer v.val := fun y =>
      congrFun ((fixedVectors_iff _ _ _).mp v.property) y
    let u := (x : Q ⧸ zpowers c).out
    have hu : u⁻¹*x ∈ zpowers c := QuotientGroup.eq.mp (Quotient.out_eq' _)
    have hv := (zpowers_le.mpr hc hu : ∀ y, v.val (y*(u⁻¹*x)) = v.val y) u
    simpa [u] using! hv.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def descendedCofreeIso (c : Q) (hc : c ∈ center Q) [(zpowers c).Normal] :
    cofree k (Q ⧸ zpowers c) X ≅ descended (cofree k Q X) c hc := by
    refine Rep.mkIso { __ := pullbackFixed (k := k) (X := X) c, isIntertwining' := fun g => ?_ }
    induction g using QuotientGroup.induction_on with
    | _ g =>

      apply LinearMap.ext
      intro v
      apply Subtype.ext
      funext x
      change v ((x : Q ⧸ zpowers c) * (g : Q ⧸ zpowers c)) = v ((x*g : Q) : Q ⧸ zpowers c)
      rfl

end
end MannPeriodic.TwoRegularDescent

namespace MannPeriodic.CentralInflation
open Subgroup Module groupCohomology MannOdd.Restriction
universe u
variable {k G Q : Type u} [Field k] [Group G] [Group Q]

def evaluation (A : Rep k G) (c : G) : cocycles₁ A →ₗ[k] A where
  toFun d := d c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inflation (f : G →* Q) (A : Rep k Q) :
    cocycles₁ A →ₗ[k] cocycles₁ (restrictRep f A) where
  toFun d := ⟨fun x => d (f x), (mem_cocycles₁_iff _).2 fun x y => by
    rw [map_mul]
    exact (mem_cocycles₁_iff d).1 d.property (f x) (f y)⟩
  map_add' _ _ := cocycles₁_ext fun _ => rfl
  map_smul' _ _ := cocycles₁_ext fun _ => rfl

theorem inflation_injective (f : G →* Q) (hf : Function.Surjective f) (A : Rep k Q) :
    Function.Injective (inflation f A) := by
  intro d e h
  apply cocycles₁_ext
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact congrArg (fun z : cocycles₁ (restrictRep f A) => z x) h

private theorem zero_on_zpowers (A : Rep k G) (d : cocycles₁ A) (c : G)
    (hz : d c = 0) (g : G) (hg : g ∈ zpowers c) : d g = 0 := by
  let K : Subgroup G := {
    carrier := { x | d x = 0 }
    one_mem' := cocycles₁_map_one d
    mul_mem' := fun {x y} hx hy => by
      change d (x*y) = 0
      change d x = 0 at hx
      change d y = 0 at hy
      rw [(mem_cocycles₁_iff d).1 d.property x y, hy, hx, map_zero, add_zero]
    inv_mem' := fun {x} hx => by
      change d x = 0 at hx
      change d x⁻¹ = 0
      have h := (mem_cocycles₁_iff d).1 d.property x⁻¹ x
      rw [inv_mul_cancel, cocycles₁_map_one, hx, map_zero, zero_add] at h
      exact h.symm }
  exact (show zpowers c ≤ K from zpowers_le.mpr hz) hg

theorem range_inflation_eq_ker_evaluation (f : G →* Q) (hf : Function.Surjective f)
    (c : G) (hker : f.ker = zpowers c) (A : Rep k Q) :
    LinearMap.range (inflation f A) = LinearMap.ker (evaluation (restrictRep f A) c) := by
  classical
  ext d
  have hfc : f c = 1 := (show c ∈ f.ker from hker.symm ▸ mem_zpowers c)
  constructor
  · rintro ⟨z,rfl⟩
    change z (f c) = 0
    rw [hfc, cocycles₁_map_one]
  · intro h
    change d c = 0 at h
    have same (x y : G) (hxy : f x = f y) : d x = d y := by
      have hkg : x⁻¹*y ∈ zpowers c := hker ▸
        (show f (x⁻¹*y) = 1 by rw [map_mul,map_inv,hxy,inv_mul_cancel])
      have hzero := zero_on_zpowers (restrictRep f A) d c h _ hkg
      have hprod := (mem_cocycles₁_iff d).1 d.property x (x⁻¹*y)
      rw [mul_inv_cancel_left, hzero, map_zero, zero_add] at hprod
      exact hprod.symm
    choose s hs using hf
    let z : cocycles₁ A := ⟨fun a => d (s a), (mem_cocycles₁_iff _).2 fun a b => by
      have sameProd : d (s (a*b)) = d (s a * s b) :=
        same _ _ (by rw [hs,map_mul,hs,hs])
      rw [sameProd, (mem_cocycles₁_iff d).1 d.property (s a) (s b)]
      change A.ρ (f (s a)) (d (s b)) + d (s a) = _
      rw [hs]⟩
    exact ⟨z, cocycles₁_ext fun x => same _ _ (hs (f x))⟩

theorem cocycle_finrank_eq [Fintype G] (f : G →* Q) (hf : Function.Surjective f)
    (c : G) (hker : f.ker = zpowers c) (A : Rep k Q) [FiniteDimensional k A] :
    finrank k (cocycles₁ (restrictRep f A)) =
      finrank k (cocycles₁ A) + finrank k (LinearMap.range (evaluation (restrictRep f A) c)) := by
  letI : FiniteDimensional k (restrictRep f A) := ‹FiniteDimensional k A›
  have h := (evaluation (restrictRep f A) c).finrank_range_add_finrank_ker
  rw [← range_inflation_eq_ker_evaluation f hf c hker A,
    LinearMap.finrank_range_of_inj (inflation_injective f hf A)] at h
  omega

theorem range_evaluation_le_invariants (A : Rep k G) (c : G) (hc : c ∈ center G)
    (hact : A.ρ c = 1) : LinearMap.range (evaluation A c) ≤ A.ρ.invariants := by
  rintro _ ⟨d,rfl⟩ g
  change A.ρ g (d c) = d c
  have h : d (g*c) = d (c*g) := congrArg (fun t => d t) (mem_center_iff.mp hc g)
  rw [(mem_cocycles₁_iff d).1 d.property g c, (mem_cocycles₁_iff d).1 d.property c g,
    hact, one_apply_eq_self, add_comm (d g) (d c)] at h
  exact add_right_cancel h

end MannPeriodic.CentralInflation

namespace MannPeriodic.TwoFixedPresentation
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Restriction MannPeriodic.TwoNormalCount MannPeriodic.TwoFixedCoefficients
open MannPeriodic.TwoRegularDescent MannPeriodic.TwoIndexTwoPresentation
noncomputable section
variable {k Q : Type} [Field k] [Group Q]

def descendedHom {A B : Rep.{0} k Q} (f : A ⟶ B) (c : Q) (hc : c ∈ center Q)
    [(zpowers c).Normal] : descended A c hc ⟶ descended B c hc := by
  let m := (f.hom.toLinearMap.comp (fixedVectors A c).subtype).codRestrict (fixedVectors B c) (by
    intro x
    apply (fixedVectors_iff _ _ _).mpr
    change B.ρ c (f.hom x.val) = f.hom x.val
    rw [← Rep.hom_comm_apply,(fixedVectors_iff A c _).mp x.property])
  refine {hom'.toLinearMap := m,hom'.isIntertwining' := fun g => ?_}
  induction g using QuotientGroup.induction_on with
  | _ g =>

    apply LinearMap.ext
    intro x
    exact Subtype.ext (Rep.hom_comm_apply f g x.val)

theorem descendedHom_injective {A B : Rep.{0} k Q} (f : A ⟶ B) (hf : Function.Injective f.hom)
    (c : Q) (hc : c ∈ center Q) [(zpowers c).Normal] :
    Function.Injective (descendedHom f c hc).hom :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

theorem descendedHom_exact {A B C : Rep.{0} k Q} (i : A ⟶ B) (f : B ⟶ C)
    (hi : Function.Injective i.hom) (ex : LinearMap.range i.hom.toLinearMap = LinearMap.ker f.hom.toLinearMap)
    (c : Q) (hc : c ∈ center Q) [(zpowers c).Normal] :
    LinearMap.range (descendedHom i c hc).hom.toLinearMap = LinearMap.ker (descendedHom f c hc).hom.toLinearMap := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change f.hom (i.hom x.val) = 0
    exact LinearMap.mem_ker.mp (ex ▸ (LinearMap.mem_range_self _ x.val))
  · intro hz
    have h : z.val ∈ LinearMap.ker f.hom.toLinearMap :=
      congrArg (fun w : descended C c hc => w.val) hz
    obtain ⟨x,hx⟩ := ex.symm ▸ h
    have hfix : A.ρ c x = x := hi (by
      erw [Rep.hom_comm_apply,hx,(fixedVectors_iff B c _).mp z.property])
    exact ⟨⟨x,(fixedVectors_iff A c _).mpr hfix⟩,Subtype.ext hx⟩

theorem quotient_embedding {A B C : Rep.{0} k Q} (i : A ⟶ B) (f : B ⟶ C)
    (ex : LinearMap.range i.hom.toLinearMap = LinearMap.ker f.hom.toLinearMap) :
    ∃ j : quotientRange i ⟶ C, Function.Injective j.hom := by
  let m := (LinearMap.range i.hom.toLinearMap).liftQ f.hom.toLinearMap ex.le
  let t : quotientRange i ⟶ C := {
    hom'.toLinearMap := m
    hom'.isIntertwining' := fun g => by
      ext z
      obtain ⟨v,rfl⟩ := quotientRangeMap_surjective i z
      change m ((quotientRange i).ρ g ((quotientRangeMap i).hom v)) = C.ρ g (f.hom v)
      rw [← Rep.hom_comm_apply]
      exact Rep.hom_comm_apply f g v }
  refine ⟨t,LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)⟩
  intro z hz
  obtain ⟨v,rfl⟩ := quotientRangeMap_surjective i z
  have hv : v ∈ LinearMap.ker f.hom.toLinearMap := LinearMap.mem_ker.mp hz
  exact LinearMap.mem_ker.mp ((quotientRangeMap_exact i) ▸ (ex.symm ▸ hv))

def restrictIso {G : Type} [Group G] (f : G →* Q) {A B : Rep.{0} k Q} (e : A ≅ B) :
    restrictRep f A ≅ restrictRep f B where
  hom := restrictHom f e.hom
  inv := restrictHom f e.inv
  hom_inv_id := by
    ext x
    exact (Representation.equivOfIso e).left_inv x
  inv_hom_id := by
    ext x
    exact (Representation.equivOfIso e).right_inv x

theorem principal_surjective_of_iso {A B : Rep.{0} k Q} (e : A ≅ B) (hA : Function.Surjective (principal A)) :
    Function.Surjective (principal B) := by
  intro z
  obtain ⟨a,ha⟩ := hA (mapCocycles e.inv z)
  refine ⟨e.hom.hom a,?_⟩
  rw [← mapCocycles_principal,ha]
  apply cocycles₁_ext
  intro g
  change e.hom.hom (e.inv.hom (z g)) = z g
  exact DFunLike.congr_fun (congrArg (fun t : B ⟶ B => t.hom.toLinearMap) e.inv_hom_id) (z g)

theorem iso_invariants_finrank {A B : Rep.{0} k Q} (e : A ≅ B) :
    finrank k A.ρ.invariants = finrank k B.ρ.invariants :=
  ((Rep.invariantsFunctor k Q).mapIso e).toLinearEquiv.finrank_eq

theorem restricted_quotient_kernel (L : Subgroup Q) (c : L) [(zpowers c.val).Normal] :
    ((QuotientGroup.mk' (zpowers c.val)).subgroupMap L).ker = zpowers c := by
  rw [Subgroup.ker_subgroupMap,QuotientGroup.ker_mk']
  ext g
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,Subtype.ext ha⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,rfl⟩

theorem evaluation_euler {G : Type} [Group G] [Fintype G] [Fintype Q]
    (p : G →* Q) (hp : Function.Surjective p) (c : G) (hker : p.ker = zpowers c)
    {K E C : Rep.{0} k Q} [FiniteDimensional k K] [FiniteDimensional k E] [FiniteDimensional k C]
    (i : K ⟶ E) (q : E ⟶ C) (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (ex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap) (hE : Function.Surjective (principal E)) :
    finrank k (cocycles₁ (restrictRep p K)) + finrank k E.ρ.invariants =
      finrank k K + finrank k C.ρ.invariants +
        finrank k (LinearMap.range (CentralInflation.evaluation (restrictRep p K) c)) := by
  have he := fixedEuler i q hi hq ex hE
  have hz := cocycleDimension K
  have hm := CentralInflation.cocycle_finrank_eq p hp c hker K
  omega

end
end MannPeriodic.TwoFixedPresentation

namespace MannPeriodic.FixedComparison
open Module CategoryTheory MannOdd.Restriction
universe u
variable {k G : Type u} [Field k] [Group G] {A B : Rep k G}
variable [FiniteDimensional k A] [FiniteDimensional k B]

theorem fixed_codimension_mono (i : A ⟶ B) (hi : Function.Injective i.hom) (L : Subgroup G) :
    finrank k (restrictRep L.subtype A).ρ.invariants + finrank k B.ρ.invariants ≤
      finrank k (restrictRep L.subtype B).ρ.invariants + finrank k A.ρ.invariants := by
  let U : Submodule k A := (restrictRep L.subtype A).ρ.invariants
  let V : Submodule k B := (restrictRep L.subtype B).ρ.invariants
  let S := U.map i.hom.toLinearMap
  have hinf : S ⊓ B.ρ.invariants = A.ρ.invariants.map i.hom.toLinearMap := by
    ext y
    constructor
    · rintro ⟨⟨x,_,rfl⟩,hx⟩
      refine ⟨x, fun g => hi ?_, rfl⟩
      rw [Rep.hom_comm_apply]
      exact hx g
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x, fun l => hx l.val,rfl⟩, fun g => ?_⟩
      change B.ρ g (i.hom x) = i.hom x
      rw [← Rep.hom_comm_apply, hx g]
  have hsup : S ⊔ B.ρ.invariants ≤ V := by
    refine sup_le ?_ (fun _ hx l => hx l.val)
    rintro _ ⟨x,hx,rfl⟩ l
    change B.ρ l.val (i.hom x) = i.hom x
    rw [← Rep.hom_comm_apply, show A.ρ l.val x = x from hx l]
  have hdim := S.finrank_sup_add_finrank_inf_eq B.ρ.invariants
  have hs := Submodule.finrank_mono hsup
  have hu : finrank k U = finrank k S := (Submodule.equivMapOfInjective i.hom.toLinearMap hi U).finrank_eq
  have hw := (Submodule.equivMapOfInjective i.hom.toLinearMap hi A.ρ.invariants).finrank_eq
  rw [hinf,← hw] at hdim
  change finrank k U + _ ≤ finrank k V + _
  rw [hu, ← hdim]
  exact Nat.add_le_add_right hs _

theorem fixed_le_add_one (i : A ⟶ B) (hi : Function.Injective i.hom) (L : Subgroup G)
    (hG : finrank k B.ρ.invariants = 1) (hL : finrank k (restrictRep L.subtype B).ρ.invariants = 2) :
    finrank k (restrictRep L.subtype A).ρ.invariants ≤ finrank k A.ρ.invariants + 1 := by
  have h := fixed_codimension_mono i hi L
  rw [hL,hG] at h
  omega

end MannPeriodic.FixedComparison

noncomputable section
namespace MannPeriodic.Corestriction
open groupCohomology MannOdd.Restriction
open scoped BigOperators
universe u
variable {k G : Type u} [Field k] [Group G] (A : Rep k G) (L : Subgroup G)
section Section
variable [L.Normal] (t : G ⧸ L → G) (ht : ∀ z, QuotientGroup.mk' L (t z) = z)

private abbrev targetCoset (g : G) (z : G ⧸ L) := QuotientGroup.mk' L g * z

private def correction (g : G) (z : G ⧸ L) : L :=
  ⟨(t (targetCoset L g z))⁻¹ * g * t z, by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' L _ = _
    simp only [map_mul, map_inv, ht, targetCoset]
    group⟩

private theorem correction_mul (g h : G) (z : G ⧸ L) :
    correction L t ht (g*h) z = correction L t ht g (targetCoset L h z) * correction L t ht h z := by
  apply Subtype.ext
  change (t (targetCoset L (g*h) z))⁻¹ * (g*h) * t z =
    ((t (targetCoset L g (targetCoset L h z)))⁻¹ * g * t (targetCoset L h z)) *
      ((t (targetCoset L h z))⁻¹ * h * t z)
  simp only [targetCoset, map_mul, mul_assoc, mul_inv_cancel_left]

private def summand (d : cocycles₁ (restrictRep L.subtype A)) (g : G) (z : G ⧸ L) : A :=
  A.ρ (t (targetCoset L g z)) (d (correction L t ht g z))

private theorem summand_mul (d : cocycles₁ (restrictRep L.subtype A)) (g h : G) (z : G ⧸ L) :
    summand A L t ht d (g*h) z = A.ρ g (summand A L t ht d h z) +
      summand A L t ht d g (targetCoset L h z) := by
  have hcomp : targetCoset L (g*h) z = targetCoset L g (targetCoset L h z) := by
    simp [targetCoset, mul_assoc]
  have hrep : t (targetCoset L (g*h) z) * (correction L t ht g (targetCoset L h z)).val =
      g * t (targetCoset L h z) := by
    rw [hcomp]
    change _ * (_⁻¹ * g * t (targetCoset L h z)) = _
    group
  simp only [summand, correction_mul]
  have hcoc (a b : L) : d (a*b) = A.ρ a.val (d b) + d a :=
    (mem_cocycles₁_iff _).mp d.property a b
  rw [hcoc, map_add]
  rw [← mul_apply_eq_comp, ← map_mul, hrep, map_mul, mul_apply_eq_comp, hcomp]

private def transfer [Fintype (G ⧸ L)] (d : cocycles₁ (restrictRep L.subtype A)) : cocycles₁ A :=
  ⟨fun g => ∑ z, summand A L t ht d g z, (mem_cocycles₁_iff _).mpr fun g h => by
    simp only [summand_mul, Finset.sum_add_distrib, map_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft (QuotientGroup.mk' L h)) (summand A L t ht d g)⟩

end Section

theorem exists_transfer_at_central (hidx : L.index = 2) (x : G) (hx : x ∉ L) (c : L)
    (hc : c.val ∈ Subgroup.center G) (d : cocycles₁ (restrictRep L.subtype A)) :
    ∃ D : cocycles₁ A, D c.val = d c + A.ρ x (d c) := by
  classical
  letI : L.Normal := L.normal_of_index_eq_two hidx
  have hcard : Nat.card (G ⧸ L) = 2 := hidx
  letI : Finite (G ⧸ L) := Nat.finite_of_card_ne_zero (by omega)
  letI := Fintype.ofFinite (G ⧸ L)
  let π := QuotientGroup.mk' L
  have hx' : π x ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff _).mp h)
  obtain ⟨a, _, ha⟩ := (Nat.card_eq_two_iff' (1 : G ⧸ L)).mp hcard
  have hother (z : G ⧸ L) (hz : z ≠ 1) : z = π x := (ha z hz).trans (ha (π x) hx').symm
  let t (z : G ⧸ L) : G := if z = 1 then 1 else x
  have ht (z : G ⧸ L) : π (t z) = z := by
    by_cases hz : z = 1
    · subst z; simp [t, π]
    · simpa only [t, ite_eq_right hz] using! (hother z hz).symm
  refine ⟨transfer A L t ht d, ?_⟩
  have hcos (z : G ⧸ L) : targetCoset L c.val z = z := by
    change π c.val * z = z
    rw [show π c.val = 1 from (QuotientGroup.eq_one_iff _).mpr c.property, one_mul]
  have hcor (z : G ⧸ L) : correction L t ht c.val z = c := by
    apply Subtype.ext
    change (t (targetCoset L c.val z))⁻¹ * c.val * t z = c.val
    rw [hcos, mul_assoc, ← Subgroup.mem_center_iff.mp hc (t z), inv_mul_cancel_left]
  have huniv : (Finset.univ : Finset (G ⧸ L)) = {1, π x} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_or_ne z 1 |>.imp_right (hother z)
  change ∑ z : G ⧸ L, summand A L t ht d c.val z = _
  simp only [summand, hcos, hcor, huniv]
  rw [Finset.sum_insert (by simpa using! (Ne.symm hx')), Finset.sum_singleton]
  simp [t, hx']

section Dimension
open Module CentralInflation

theorem subgroup_evaluation_finrank_le {G : Type} [Group G]
    (A : Rep (ZMod 2) G) [FiniteDimensional (ZMod 2) A] (L : Subgroup G)
    (hidx : L.index = 2) (c : L) (hc : c.val ∈ Subgroup.center G) (hact : A.ρ c.val = 1) :
    finrank (ZMod 2) (LinearMap.range (evaluation (restrictRep L.subtype A) c)) ≤
      finrank (ZMod 2) (LinearMap.range (evaluation A c.val)) + finrank (ZMod 2) A.ρ.invariants := by
  classical
  let U := LinearMap.range (evaluation (restrictRep L.subtype A) c)
  have ht : L ≠ ⊤ := by intro h; simp [h] at hidx
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_lt (show L < (⊤ : Subgroup G) from lt_top_iff_ne_top.mpr ht)
  let f : U →ₗ[ZMod 2] A := (1 + A.ρ x).comp U.subtype
  have frange : LinearMap.range f ≤ LinearMap.range (evaluation A c.val) := by
    rintro _ ⟨⟨_, ⟨d, rfl⟩⟩, rfl⟩
    obtain ⟨D,hD⟩ := exists_transfer_at_central A L hidx x hx c hc d
    exact ⟨D,hD⟩
  let incl := U.subtype.comp (LinearMap.ker f).subtype
  have hinj : Function.Injective incl := Subtype.val_injective.comp Subtype.val_injective
  have hsub : c ∈ Subgroup.center L := Subgroup.mem_center_iff.mpr fun l =>
    Subtype.ext (Subgroup.mem_center_iff.mp hc l.val)
  have hloc : U ≤ (restrictRep L.subtype A).ρ.invariants :=
    range_evaluation_le_invariants (restrictRep L.subtype A) c hsub hact
  have fker : LinearMap.range incl ≤ A.ρ.invariants := by
    rintro _ ⟨v,rfl⟩ g
    have hl (l : L) : A.ρ l.val v.val.val = v.val.val := hloc v.val.property l
    have hxv : A.ρ x v.val.val = v.val.val := by
      have he : v.val.val + A.ρ x v.val.val = 0 := v.property
      have htwo : v.val.val + v.val.val = 0 := by
        rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
      exact add_left_cancel (he.trans htwo.symm)
    change A.ρ g v.val.val = v.val.val
    by_cases hg : g ∈ L
    · exact hl ⟨g,hg⟩
    · have hxl : x⁻¹*g ∈ L := (Subgroup.mul_mem_iff_of_index_two hidx).mpr
        ⟨fun h => (hx (L.inv_mem_iff.mp h)).elim, fun h => (hg h).elim⟩
      calc
        _ = A.ρ (x*(x⁻¹*g)) v.val.val := by rw [mul_inv_cancel_left]
        _ = _ := by rw [map_mul,mul_apply_eq_comp,hl ⟨x⁻¹*g,hxl⟩,hxv]
  have ha := Submodule.finrank_mono frange
  have hb := Submodule.finrank_mono fker
  rw [LinearMap.finrank_range_of_inj hinj] at hb
  have he := f.finrank_range_add_finrank_ker
  change finrank (ZMod 2) U ≤ _
  rw [← he]
  exact Nat.add_le_add ha hb

end Dimension
end MannPeriodic.Corestriction
end

namespace MannPeriodic.TwoSecondCocycles
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Restriction MannPeriodic.TwoNormalCount MannPeriodic.TwoFixedCoefficients
open MannPeriodic.TwoRegularDescent MannPeriodic.TwoIndexTwoPresentation
open MannPeriodic.TwoFixedPresentation
noncomputable section

def globalFixedEquiv {k Q : Type} [Field k] [Group Q] (A : Rep k Q) (c : Q) (hc : c ∈ center Q) :
    (fixedRep A c hc).ρ.invariants ≃ₗ[k] A.ρ.invariants where
  toFun v := ⟨v.val.val,fun g => congrArg Subtype.val (v.property g)⟩
  invFun v := ⟨⟨v.val,(fixedVectors_iff A c _).mpr (v.property c)⟩,fun g => Subtype.ext (v.property g)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem secondPresentation_cocycle_le {Q : Type} [Group Q] [Fintype Q]
    (A : Rep (ZMod 2) Q) [FiniteDimensional (ZMod 2) A]
    (S : SecondPresentation A) (c : S.sub) (hc : c.val ∈ center Q) :
    finrank (ZMod 2) (cocycles₁ (restrictRep S.sub.subtype (fixedRep A c.val hc))) ≤
      finrank (ZMod 2) (cocycles₁ (fixedRep A c.val hc)) + 1 := by
  classical
  let k := ZMod 2
  let L := S.sub
  let B := quotientRange S.i
  let F := cofree k Q A.ρ.invariants
  let F' := cofree k Q B.ρ.invariants
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (Q → A.ρ.invariants))
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range S.i.hom.toLinearMap))
  letI : FiniteDimensional k F' := inferInstanceAs (FiniteDimensional k (Q → B.ρ.invariants))
  let N := zpowers c.val
  letI : N.Normal := ⟨fun n hn g => by
    have he : n ∈ center Q := (zpowers_le.mpr hc) hn
    rw [mem_center_iff.mp he g,mul_assoc,mul_inv_cancel,mul_one]
    exact hn⟩
  let Q' := Q ⧸ N
  let p := QuotientGroup.mk' N
  let R := L.map p
  let pL := p.subgroupMap L
  letI := Fintype.ofFinite L
  letI := Fintype.ofFinite Q'
  letI := Fintype.ofFinite R
  have hR : R.index = 2 := (L.index_map_eq (QuotientGroup.mk'_surjective N)
    (by rw [QuotientGroup.ker_mk']; exact zpowers_le.mpr c.property)).trans S.index
  let K := fixedRep A c.val hc
  let K' := descended A c.val hc
  let E := descended F c.val hc
  let E' := descended F' c.val hc
  letI : FiniteDimensional k K := inferInstanceAs (FiniteDimensional k (fixedVectors A c.val))
  letI : FiniteDimensional k K' := inferInstanceAs (FiniteDimensional k (fixedVectors A c.val))
  letI : FiniteDimensional k E := inferInstanceAs (FiniteDimensional k (fixedVectors F c.val))
  letI : FiniteDimensional k E' := inferInstanceAs (FiniteDimensional k (fixedVectors F' c.val))
  let i : K' ⟶ E := descendedHom S.i c.val hc
  let f := quotientRangeMap S.i ≫ S.j
  have ex : LinearMap.range S.i.hom.toLinearMap = LinearMap.ker f.hom.toLinearMap := by
    rw [quotientRangeMap_exact]
    ext v
    exact ⟨fun h => (show S.j.hom ((quotientRangeMap S.i).hom v) = 0 by erw [LinearMap.mem_ker.mp h,map_zero]),
      fun h => S.j_inj (show S.j.hom ((quotientRangeMap S.i).hom v) = S.j.hom 0 from h.trans (map_zero _).symm)⟩
  let C := quotientRange i
  let q := quotientRangeMap i
  letI : FiniteDimensional k C := inferInstanceAs (FiniteDimensional k (E ⧸ LinearMap.range i.hom.toLinearMap))
  have hi := descendedHom_injective S.i S.inj c.val hc
  obtain ⟨j,hj⟩ := quotient_embedding i (descendedHom f c.val hc)
    (descendedHom_exact S.i f S.inj ex c.val hc)
  let e : cofree k Q' A.ρ.invariants ≅ E := descendedCofreeIso _ _
  let e' : cofree k Q' B.ρ.invariants ≅ E' := descendedCofreeIso _ _
  have hg := evaluation_euler p (QuotientGroup.mk'_surjective N) c.val (QuotientGroup.ker_mk' N)
    i q hi (quotientRangeMap_surjective i) (quotientRangeMap_exact i)
    (principal_surjective_of_iso e cofree_acyclic)
  let ir := restrictHom R.subtype i
  let qr := restrictHom R.subtype q
  letI : FiniteDimensional k (restrictRep R.subtype K') := inferInstanceAs (FiniteDimensional k K')
  letI : FiniteDimensional k (restrictRep R.subtype E) := inferInstanceAs (FiniteDimensional k E)
  letI : FiniteDimensional k (restrictRep R.subtype E') := inferInstanceAs (FiniteDimensional k E')
  letI : FiniteDimensional k (restrictRep R.subtype C) := inferInstanceAs (FiniteDimensional k C)
  have hl := evaluation_euler pL (p.subgroupMap_surjective L) c (restricted_quotient_kernel L c)
    ir qr hi (quotientRangeMap_surjective i) (quotientRangeMap_exact i)
    (principal_surjective_of_iso (restrictIso R.subtype e) (restrictedCofree_acyclic R))
  have gE : finrank k E.ρ.invariants = 2 :=
    (iso_invariants_finrank e).symm.trans (cofreeFixed.finrank_eq.trans S.source_rank)
  have gE' : finrank k E'.ρ.invariants = 1 :=
    (iso_invariants_finrank e').symm.trans (cofreeFixed.finrank_eq.trans S.target_rank)
  have lE : finrank k (restrictRep R.subtype E).ρ.invariants = 4 := by
    rw [← iso_invariants_finrank (restrictIso R.subtype e),restrictedCofreeFixed_finrank,hR,S.source_rank]
  have lE' : finrank k (restrictRep R.subtype E').ρ.invariants = 2 := by
    rw [← iso_invariants_finrank (restrictIso R.subtype e'),restrictedCofreeFixed_finrank,hR,S.target_rank]
  have hC := FixedComparison.fixed_le_add_one j hj R gE' lE'
  have hu := Corestriction.subgroup_evaluation_finrank_le K L S.index c hc (fixedRep_c _ _ _)
  have kfix : finrank k K.ρ.invariants = 2 := (globalFixedEquiv A c.val hc).finrank_eq.trans S.source_rank
  rw [kfix] at hu
  change finrank k (LinearMap.range (CentralInflation.evaluation (restrictRep L.subtype K) c)) ≤
    finrank k (LinearMap.range (CentralInflation.evaluation K c.val)) + 2 at hu
  change finrank k (restrictRep R.subtype C).ρ.invariants ≤ finrank k C.ρ.invariants + 1 at hC
  change finrank k (cocycles₁ K) + finrank k E.ρ.invariants = finrank k K' +
    finrank k C.ρ.invariants + finrank k (LinearMap.range (CentralInflation.evaluation K c.val)) at hg
  change finrank k (cocycles₁ (restrictRep L.subtype K)) + finrank k (restrictRep R.subtype E).ρ.invariants =
    finrank k K' + finrank k (restrictRep R.subtype C).ρ.invariants +
    finrank k (LinearMap.range (CentralInflation.evaluation (restrictRep L.subtype K) c)) at hl
  rw [gE] at hg
  rw [lE] at hl
  change finrank k (cocycles₁ (restrictRep L.subtype K)) ≤ finrank k (cocycles₁ K) + 1
  omega

end
end MannPeriodic.TwoSecondCocycles

namespace MannPeriodic.TwoFixedNormRank
open CategoryTheory Module Subgroup
open MannOdd.Restriction MannPeriodic.TwoNormalCount MannPeriodic.TwoNormalLifts
open MannPeriodic.TwoIndexTwoPresentation
noncomputable section

private abbrev k := ZMod 2

variable {Q : Type} [Group Q]

def motion (A : Rep k Q) (c : Q) : A →ₗ[k] A := A.ρ c - 1

private theorem neg_fixed {V : Type} [AddCommGroup V] [Module k V] (v : V) : -v = v :=
  neg_eq_of_add_eq_zero_left (by
    rw [← two_nsmul]
    exact ZModModule.char_nsmul_eq_zero 2 v)

theorem motion_natural {A B : Rep k Q} (f : A ⟶ B) (c : Q) (v : A) :
    f.hom (motion A c v) = motion B c (f.hom v) := by
  change f.hom (A.ρ c v - v) = B.ρ c (f.hom v) - f.hom v
  rw [map_sub,Rep.hom_comm_apply]

theorem cofree_motion_range [Finite Q] {X : Type} [AddCommGroup X] [Module k X]
    (c : Q) (hc : c ≠ 1) (hc2 : c^2 = 1) :
    LinearMap.range (motion (cofree k Q X) c) = fixedVectors (cofree k Q X) c := by
  let F := cofree k Q X
  have hcc : c*c = 1 := (pow_two c).symm.trans hc2
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    apply (fixedVectors_iff _ _ _).mpr
    change F.ρ c (F.ρ c x - x) = F.ρ c x - x
    rw [map_sub,← mul_apply_eq_comp,← map_mul,hcc,map_one,one_apply_eq_self]
    simp only [sub_eq_add_neg,neg_fixed,add_comm]
  · intro h
    obtain ⟨u,hu⟩ := fixed_cofree_is_norm c hc hc2 v ((fixedVectors_iff _ _ _).mp h)
    refine ⟨u,?_⟩
    change F.ρ c u - u = v
    simpa only [sub_eq_add_neg,neg_fixed,add_comm] using! hu

def mapFixed {A B : Rep k Q} (f : A ⟶ B) (c : Q) :
    fixedVectors A c →ₗ[k] fixedVectors B c :=
  (f.hom.toLinearMap.comp (fixedVectors A c).subtype).codRestrict _ fun v =>
    (fixedVectors_iff _ _ _).mpr <|
      (Rep.hom_comm_apply f c v.val).symm.trans <|
        congrArg f.hom ((fixedVectors_iff _ _ _).mp v.property)

theorem range_fixed_to_quotient [Finite Q] {X : Type} [AddCommGroup X] [Module k X]
    {A : Rep k Q} (i : A ⟶ cofree k Q X) (c : Q) (hc : c ≠ 1) (hc2 : c^2 = 1) :
    LinearMap.range ((quotientRangeMap i).hom.toLinearMap.comp (fixedVectors (cofree k Q X) c).subtype) =
      LinearMap.range (motion (quotientRange i) c) := by
  let F := cofree k Q X
  let π := quotientRangeMap i
  ext b
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨v,hv⟩ : z.val ∈ LinearMap.range (motion F c) :=
      (cofree_motion_range (X := X) c hc hc2).symm ▸ z.property
    exact ⟨π.hom v,(motion_natural π c v).symm.trans (congrArg π.hom hv)⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨v,rfl⟩ := quotientRangeMap_surjective i b
    have hv : motion F c v ∈ fixedVectors F c :=
      cofree_motion_range (X := X) c hc hc2 ▸ (show motion F c v ∈ LinearMap.range (motion F c) from ⟨v,rfl⟩)
    exact ⟨⟨_,hv⟩,motion_natural π c v⟩

theorem cofree_fixed_add_eq [Fintype Q] {X : Type} [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] {A : Rep k Q} [FiniteDimensional k A]
    (i : A ⟶ cofree k Q X) (hi : Function.Injective i.hom)
    (c : Q) (hc : c ≠ 1) (hc2 : c^2 = 1) :
    2 * finrank k (fixedVectors A c) + finrank k (quotientRange i) =
      finrank k A + 2 * finrank k (fixedVectors (quotientRange i) c) := by
  let F := cofree k Q X
  let B := quotientRange i
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (Q → X))
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap))
  let π := quotientRangeMap i
  let r := π.hom.toLinearMap.comp (fixedVectors F c).subtype
  let j := mapFixed i c
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  have hker : LinearMap.range j = LinearMap.ker r := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      change i.hom x.val ∈ LinearMap.ker (quotientRangeMap i).hom.toLinearMap
      exact (quotientRangeMap_exact i) ▸ (show i.hom x.val ∈ LinearMap.range i.hom.toLinearMap from ⟨_,rfl⟩)
    · intro hv
      change v.val ∈ LinearMap.ker (quotientRangeMap i).hom.toLinearMap at hv
      obtain ⟨x,hx⟩ : v.val ∈ LinearMap.range i.hom.toLinearMap := (quotientRangeMap_exact i).symm ▸ hv
      have hfix : A.ρ c x = x := hi (by
        erw [Rep.hom_comm_apply,hx,(fixedVectors_iff _ _ _).mp v.property])
      exact ⟨⟨x,(fixedVectors_iff _ _ _).mpr hfix⟩,Subtype.ext hx⟩
  have hr := r.finrank_range_add_finrank_ker
  rw [← hker,LinearMap.finrank_range_of_inj hj,range_fixed_to_quotient i c hc hc2] at hr
  have hF := (motion F c).finrank_range_add_finrank_ker
  change finrank k (LinearMap.range (motion F c)) + finrank k (fixedVectors F c) = finrank k F at hF
  rw [cofree_motion_range c hc hc2] at hF
  change finrank k (fixedVectors F c) + finrank k (fixedVectors F c) = finrank k F at hF
  have hB := (motion B c).finrank_range_add_finrank_ker
  change finrank k (LinearMap.range (motion B c)) + finrank k (fixedVectors B c) = finrank k B at hB
  have hd := (LinearMap.range i.hom.toLinearMap).finrank_quotient_add_finrank
  change finrank k B + finrank k (LinearMap.range i.hom.toLinearMap) = finrank k F at hd
  rw [LinearMap.finrank_range_of_inj hi] at hd
  change finrank k B + finrank k A = finrank k F at hd
  change finrank k (LinearMap.range (motion B c)) + finrank k (fixedVectors A c) =
    finrank k (fixedVectors F c) at hr
  change 2 * finrank k (fixedVectors A c) + finrank k B =
    finrank k A + 2 * finrank k (fixedVectors B c)
  omega

theorem two_cofree_fixed_eq_of_trivial [Fintype Q] {X Y : Type} [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    {A : Rep k Q} [FiniteDimensional k A]
    (i : A ⟶ cofree k Q X) (hi : Function.Injective i.hom)
    (j : quotientRange i ⟶ cofree k Q Y) (hj : Function.Injective j.hom)
    (c : Q) (hc : c ≠ 1) (hc2 : c^2 = 1)
    (htriv : ∀ x : quotientRange j, (quotientRange j).ρ c x = x) :
    2 * finrank k (fixedVectors A c) = finrank k A + finrank k (quotientRange j) := by
  let F := cofree k Q X
  let B := quotientRange i
  let D := quotientRange j
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (Q → X))
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap))
  have hfix : fixedVectors D c = ⊤ := top_unique fun x _ => (fixedVectors_iff _ _ _).mpr (htriv x)
  have hA := cofree_fixed_add_eq i hi c hc hc2
  have hB := cofree_fixed_add_eq j hj c hc hc2
  change 2 * finrank k (fixedVectors A c) + finrank k B =
    finrank k A + 2 * finrank k (fixedVectors B c) at hA
  change 2 * finrank k (fixedVectors B c) + finrank k D =
    finrank k B + 2 * finrank k (fixedVectors D c) at hB
  rw [hfix,finrank_top] at hB
  change 2 * finrank k (fixedVectors A c) = finrank k A + finrank k D
  omega

theorem q_add_one_fixed_rank [Fintype Q] (hQ : IsPGroup 2 Q) (A : Rep k Q)
    [FiniteDimensional k A] (hu : finrank k A.ρ.invariants = 2)
    (h1 : finrank k (groupCohomology.H1 A) = 1) (ht : finrank k A = Nat.card Q + 1)
    (c : Q) (hc : c ≠ 1) (hc2 : c^2 = 1) :
    2 * finrank k (fixedVectors A c) = finrank k A + 1 := by
  let F := cofree k Q A.ρ.invariants
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (Q → A.ρ.invariants))
  obtain ⟨i,hi⟩ := exists_cofree_embedding hQ A
  let B := quotientRange i
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap))
  have hB : finrank k B + 1 = Nat.card Q := by
    have h := (LinearMap.range i.hom.toLinearMap).finrank_quotient_add_finrank
    change finrank k B + finrank k (LinearMap.range i.hom.toLinearMap) = finrank k (Q → A.ρ.invariants) at h
    rw [LinearMap.finrank_range_of_inj hi,ht,Module.finrank_pi_fintype] at h
    simp [hu,Nat.card_eq_fintype_card] at h ⊢
    omega
  have hfix : finrank k B.ρ.invariants = 1 := by
    have h := fixedEuler (B := F) (C := B) i (quotientRangeMap i) hi
      (quotientRangeMap_surjective i) (quotientRangeMap_exact i) cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := Q) (X := A.ρ.invariants)).finrank_eq,h1,hu] at h
    omega
  obtain ⟨j,hj⟩ := exists_cofree_embedding hQ B
  let T := cofree k Q B.ρ.invariants
  let D := quotientRange j
  letI : FiniteDimensional k T := inferInstanceAs (FiniteDimensional k (Q → B.ρ.invariants))
  letI : FiniteDimensional k D := inferInstanceAs (FiniteDimensional k (T ⧸ LinearMap.range j.hom.toLinearMap))
  have hD : finrank k D = 1 := by
    have h := (LinearMap.range j.hom.toLinearMap).finrank_quotient_add_finrank
    change finrank k D + finrank k (LinearMap.range j.hom.toLinearMap) = finrank k (Q → B.ρ.invariants) at h
    rw [LinearMap.finrank_range_of_inj hj,Module.finrank_pi_fintype] at h
    simp [hfix,← Nat.card_eq_fintype_card] at h
    change finrank k D + finrank k B = Nat.card Q at h
    omega
  have htriv := MannOdd.SquareZero.invariants_top_of_finrank_one hQ D hD
  have e := two_cofree_fixed_eq_of_trivial i hi j hj c hc hc2 fun x =>
    (show x ∈ D.ρ.invariants from htriv ▸ Submodule.mem_top) c
  exact e.trans (congrArg (finrank k A + ·) hD)

theorem secondPresentation_fixed_rank [Fintype Q] {A : Rep k Q} [FiniteDimensional k A]
    (S : SecondPresentation A) (c : Q) (hc : c ≠ 1) (hc2 : c^2 = 1) (hcL : c ∈ S.sub) :
    2 * finrank k (fixedVectors A c) = finrank k A + 2 := by
  let F := cofree k Q A.ρ.invariants
  let B := quotientRange S.i
  let T := cofree k Q B.ρ.invariants
  let D := quotientRange S.j
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (Q → A.ρ.invariants))
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range S.i.hom.toLinearMap))
  letI : FiniteDimensional k T := inferInstanceAs (FiniteDimensional k (Q → B.ρ.invariants))
  have ht : finrank k T = Nat.card Q := by
    change finrank k (Q → B.ρ.invariants) = Nat.card Q
    rw [Module.finrank_pi_fintype]
    simp [B,S.target_rank,Nat.card_eq_fintype_card]
  have hd := (LinearMap.range S.j.hom.toLinearMap).finrank_quotient_add_finrank
  change finrank k D + finrank k (LinearMap.range S.j.hom.toLinearMap) = finrank k T at hd
  rw [LinearMap.finrank_range_of_inj S.j_inj,ht] at hd
  change finrank k D + finrank k B = Nat.card Q at hd
  have hcodim : finrank k B + 2 = Nat.card Q := S.codim
  have hD : finrank k D = 2 := by omega
  have h := two_cofree_fixed_eq_of_trivial S.i S.inj S.j S.j_inj c hc hc2
    (S.trivial_restriction ⟨c,hcL⟩)
  exact h.trans (congrArg (finrank k A + ·) hD)

end
end MannPeriodic.TwoFixedNormRank

namespace MannPeriodic.TwoNormalSecondCase
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction
open MannPeriodic.TwoRankGeometry MannPeriodic.TwoNormalLifts MannPeriodic.TwoNormalCount
open MannPeriodic.TwoNormalFirstCase MannPeriodic.TwoFixedCoefficients
open MannPeriodic.TwoIndexTwoPresentation MannPeriodic.TwoSecondCocycles

private theorem card_two_pow (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] : Nat.card V = 2 ^ finrank (ZMod 2) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]

theorem secondPresentation_strict {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (W : Subgroup P) [W.Normal] [Fintype (P ⧸ W)] (hW : IsElementaryAt 2 W)
    (hnc : ¬ IsCyclic (P ⧸ W)) (S : SecondPresentation (relativeRepresentation W 2)) :
    ∃ (c : P ⧸ W) (hc : c ∈ center (P ⧸ W)),
      letI := fixedKernel_normal W c hc
      2 * Nat.card W ≤ Nat.card (relativeGroup (fixedKernel W c) 2) := by
  classical
  let k := ZMod 2
  let Q := P ⧸ W
  let A := relativeRepresentation W 2
  let L := S.sub
  letI : L.Normal := S.normal
  have hnb : L ≠ ⊥ := by
    intro h
    have hx : L.index = 2 := S.index
    rw [h,Subgroup.index_bot] at hx
    exact hnc (isCyclic_of_prime_card hx)
  obtain ⟨c,hcL,hc,ho⟩ := UniqueMaximum.exists_central_prime_order 2 (hP.to_quotient W) L hnb
  have hc1 : c ≠ 1 := fun h => by simp [h] at ho
  have hc2 : c ^ 2 = 1 := ho ▸ pow_orderOf_eq_one c
  let K := fixedKernel W c
  letI : K.Normal := fixedKernel_normal W c hc
  let M := fixedRep A c hc
  letI := Fintype.ofFinite L
  letI : FiniteDimensional k M := inferInstanceAs (FiniteDimensional k (fixedVectors A c))
  letI : FiniteDimensional k (restrictRep L.subtype M) := inferInstanceAs (FiniteDimensional k M)
  obtain ⟨z,hz⟩ := S.spanning
  have hk := kernel_bound_on_subgroup W c hc S.i L z hz
  have hzle := secondPresentation_cocycle_le A S ⟨c,hcL⟩ hc
  have hl : Nat.card (cocycles₁ (restrictRep L.subtype M)) ≤ 2 * Nat.card (kernelCocycles 2 W K) := by
    rw [Nat.card_congr (nativeEquiv W c hc)]
    change Nat.card (cocycles₁ (restrictRep L.subtype M)) ≤ 2 * Nat.card (cocycles₁ M)
    rw [card_two_pow,card_two_pow,Nat.mul_comm 2,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hzle
  have count := cofree_cocycle_count W hW c hc hc1 hc2 S.i
  change Nat.card K ^ finrank k A.ρ.invariants * Nat.card (kernelCocycles 2 W K) ≤
    Nat.card (relativeGroup K 2) * _ at count
  rw [S.source_rank] at count
  have hs : Nat.card K ^ 2 ≤ Nat.card (relativeGroup K 2) * 2 := by
    have prod : Nat.card K ^ 2 * Nat.card (kernelCocycles 2 W K) ≤
        (Nat.card (relativeGroup K 2) * 2) * Nat.card (kernelCocycles 2 W K) := by
      rw [Nat.mul_assoc]
      exact count.trans (Nat.mul_le_mul_left _ (hk.trans hl))
    exact Nat.le_of_mul_le_mul_right prod Nat.card_pos
  have hfix := TwoFixedNormRank.secondPresentation_fixed_rank S c hc1 hc2 hcL
  have hcardK : Nat.card K = 2 ^ finrank k (fixedVectors A c) :=
    (Nat.card_congr (fixedAmbientEquiv W c)).symm.trans (card_two_pow _)
  have hsize : Nat.card K ^ 2 = Nat.card W * 4 := by
    rw [hcardK,← pow_mul,Nat.mul_comm _ 2,hfix,pow_add,RankDropGeometry.card_coefficient W hW]
    rfl
  rw [hsize] at hs
  refine ⟨c,hc,?_⟩
  change 2 * Nat.card W ≤ Nat.card (relativeGroup K 2)
  omega

theorem normal_Frattini_rank_witness {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    (hU : elementaryCenter (⊤ : Subgroup P) 2 ≤ W) (hΦ : W ≤ frattini P)
    (hne : W ≠ ⊥) (hnc : ¬ IsCyclic (P ⧸ W)) :
    ∃ D : Subgroup (MulAut P), D ≤ headSocleKernel 2 P ∧
      IsElementaryAt 2 D ∧ Nat.card W ≤ Nat.card D := by
  classical
  by_contra! drop
  let k := ZMod 2
  let Q := P ⧸ W
  letI := Fintype.ofFinite Q
  let A := relativeRepresentation W 2
  have ht := normal_drop_only_q_add_two hP W hW hU hΦ hne hnc drop
  obtain ⟨h1,hu,_⟩ := normal_Frattini_kernel_drop hP W hW hU hΦ hne hnc drop
  obtain ⟨S⟩ := exists_second_presentation (hP.to_quotient W) A hu h1 ht
  obtain ⟨c,hc,hlen⟩ := secondPresentation_strict hP W hW hnc S
  let K := fixedKernel W c
  letI : K.Normal := fixedKernel_normal W c hc
  have hKU : elementaryCenter (⊤ : Subgroup P) 2 ≤ K := by
    intro a ha
    let v := (relativeInvariantsEquiv W 2 hU).symm ⟨a,ha⟩
    exact ⟨v.val.toMul,v.property c,rfl⟩
  have hKW : K ≤ W := (fixedKernel_le W c).trans (elementaryCenter_le W 2)
  have hdrop := drop (relativeGroup K 2) (relative_in_kernel K hKU (hKW.trans hΦ))
    (RankDropGeometry.elementary_relative K)
  change 2 * Nat.card W ≤ Nat.card (relativeGroup K 2) at hlen
  omega

end MannPeriodic.TwoNormalSecondCase

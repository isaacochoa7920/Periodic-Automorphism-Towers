import FiniteAutomorphismCycles.Iteration
import FiniteAutomorphismCycles.Survival

/-! Realize returns as marked cycles and construct rank witnesses for odd primes. -/

open scoped IsMulCommutative

open scoped commutatorElement

open scoped Fin.NatCast
namespace MannPeriodic
universe u v

private theorem rotate_back_orbit (m : ℕ) (i j : Fin (m + 1)) :
    ∃ n : ℕ, ((finRotate (m + 1)).symm^[n]) i = j := by
  have iter (n : ℕ) : ((finRotate (m + 1)).symm^[n]) i = i - (n : Fin (m + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, finRotate_symm_apply, Nat.cast_succ, sub_add_eq_sub_sub]
  refine ⟨(i - j).val, ?_⟩
  rw [iter]
  simp

def cycleOfReturn (G : GrpCat.{u}) [Finite G] (m : ℕ) (e : G ≃* autIter G (m+1)) :
    Cycle.{0,u} (Fin (m+1)) where
  prev := (finRotate _).symm
  orbit := rotate_back_orbit m
  Phase i := autIter G i.val
  group i := (autIter G i.val).str
  finite i := finite_iter G i.val
  mark i := by
    have h := periodicCycleSuccessor G m e.symm ((finRotate _).symm i)
    rw [Equiv.apply_symm_apply] at h
    exact h

theorem subsingleton_iter (G : GrpCat.{u}) [Subsingleton G] (n : ℕ) :
    Subsingleton (autIter G n) := by
  induction n with
  | zero => exact ‹Subsingleton G›
  | succ n ih =>
    letI : Subsingleton (autIter G n) := ih
    exact ⟨fun x y => MulEquiv.ext fun _ => ih.elim _ _⟩

def trivialReturn (G : Type u) [Group G] [Subsingleton G] (n : ℕ) : G ≃* AutIter G n := by
  letI : Subsingleton (AutIter G n) := subsingleton_iter (GrpCat.of G) n
  exact { toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => Subsingleton.elim _ _,
          right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _ }

end MannPeriodic

namespace MannTwo.D4

noncomputable def certified_return : (n : ℕ) → G ≃* MannPeriodic.AutIter G n
  | 0 => MulEquiv.refl G
  | n+1 => marking.trans (MulAut.congr (certified_return n))

end MannTwo.D4

namespace MannPeriodic.Cycle
open Subgroup MannOdd MannOdd.Transport MannPeriodic.Residual MannPeriodic.TwoFixedLine
open MannTwo.DetectedTrace MannTwo.PhaseTrace
universe u v

theorem all_dihedral_of_one {ι : Type u} (C : Cycle.{u,v} ι) {i : ι}
    (e : Nonempty (C.Phase i ≃* DihedralGroup 4)) : ∀ j, Nonempty (C.Phase j ≃* DihedralGroup 4) :=
  C.all_of_successor_step (fun j => Nonempty (C.Phase j ≃* DihedralGroup 4)) e fun j ⟨h⟩ =>
    ⟨(C.mark j).trans ((MulAut.congr h).trans MannTwo.D4.marking.symm)⟩

theorem two_rank_caps {ι : Type u} (C : Cycle.{u,0} ι) {i : ι}
    (hi : IsPGroup 2 (C.Phase i)) (hne : Nontrivial (C.Phase i)) (j : ι) : RankCap 2 (C.Phase j) := by
  obtain ⟨s,hs⟩ := C.prev.surjective j
  apply rankCap_iff.mpr
  have hmark := maximumOrder_congr (p:=2) (C.mark s)
  rw [hs] at hmark
  exact (hmark.symm.trans ((C.two_socle_and_ranks hi hne).1 s j)).le

theorem dihedral_of_multiple_everywhere {ι : Type u} [Finite ι] (C : Cycle.{u,0} ι) (i : ι)
    (hi : IsPGroup 2 (C.Phase i)) (hne : Nontrivial (C.Phase i))
    (many : ∀ j, ¬ Subsingleton (MaximumElementaryAt 2 (C.Phase j))) :
    Nonempty (C.Phase i ≃* DihedralGroup 4) := by
  classical
  letI : Nonempty ι := ⟨i⟩
  have phases := C.all_nonabelian_two_groups hi hne
  have hP (j : ι) := (phases j).1
  have hN (j : ι) : Nontrivial (C.Phase j) := by
    by_contra hs
    haveI := not_nontrivial_iff_subsingleton.mp hs
    exact (phases j).2 (Subsingleton.elim _ _)
  have hSoc := (C.two_socle_and_ranks hi hne).2
  have cap := C.two_rank_caps hi hne
  by_contra no
  have noD (j : ι) (d : Nonempty (C.Phase j ≃* DihedralGroup 4)) : False := no (C.all_dihedral_of_one d i)
  have zero (j : ι) : C.stablePhase j = ⊥ := by
    by_contra hz
    exact noD j (C.dihedral_of_nontrivial_stablePhase hP j ((C.stablePhase j).nontrivial_iff_ne_bot.mpr hz))
  have kind (j : ι) : Nonempty (FixedLine 2 (C.Phase j)) ∨ Moves (C.Phase j) ∨
      ThompsonEquality (C.Phase j) ∨ (RegularPhase (C.Phase j) ∧ J 2 (C.Phase j) ≤ frattini _) := by
    haveI := hN j
    by_cases out : ∃ E : MaximumElementaryAt 2 (C.Phase j), ¬ E.val ≤ frattini _
    · rcases outside_cases (hP j) (hSoc j) (cap j) out with line | moves | d
      · exact Or.inl line
      · exact Or.inr (Or.inl moves)
      · exact (noD j d).elim
    · have hJ : J 2 (C.Phase j) ≤ frattini _ := sSup_le (fun E hE => by_contra fun h => out ⟨⟨E,hE⟩,h⟩)
      rcases TwoScalarExclusion.inside_equality_or_regular (hP j) (phases j).2 (many j) (cap j) hJ with eq | reg
      · exact Or.inr (Or.inr (Or.inl eq))
      · have hnc : ¬ IsCyclic (C.Phase j ⧸ J 2 (C.Phase j)) := by
          intro hc
          letI := Thompson.cyclic_of_frattini_quotient _ hJ hc
          letI := IsCyclic.commGroup (α := C.Phase j)
          exact (phases j).2 (commutator_eq_bot_iff_le_centralizer.mpr fun x _ =>
            mem_centralizer_iff.mpr fun y _ => mul_comm y x)
        exact Or.inr (Or.inr (Or.inr ⟨⟨many j,hnc,reg⟩,hJ⟩))
  have uniqueInside (j : ι) (E : Subgroup (C.Phase j)) (hE : E ∈ MaximumElementaryAt 2 (C.Phase j))
      (ei : E ≤ frattini _) (F : Subgroup (C.Phase j)) (hF : F ∈ MaximumElementaryAt 2 (C.Phase j))
      (fi : F ≤ frattini _) : E = F :=
    MannTwo.CollisionEnd.at_most_one_maximum C hP hSoc cap kind zero j hE hF (Or.inl ⟨ei,fi⟩)
  apply AbsorbingLocal.no_all_fixed C hP hN hSoc cap _ many zero
  intro j
  haveI := hN j
  have out : ∃ E : MaximumElementaryAt 2 (C.Phase j), ¬ E.val ≤ frattini _ := by
    by_contra! hall
    exact many j ⟨fun E F => Subtype.ext (uniqueInside j E.val E.property (hall E) F.val F.property (hall F))⟩
  rcases outside_cases (hP j) (hSoc j) (cap j) out with line | ⟨T,hmove⟩ | d
  · exact line
  · exact (TwoMovingExclusion.no_moving_maximum (hP j) (hSoc j) (cap j) T hmove (uniqueInside j)).elim
  · exact (noD j d).elim

end MannPeriodic.Cycle

namespace MannPeriodic
open MannOdd.Transport

def RankWitness (p : ℕ) (P : Type*) [Group P] : Prop :=
  ∃ E ∈ MaximumElementaryAt p P, ∃ D : Subgroup (MulAut P),
    IsElementaryAt p D ∧ Nat.card E ≤ Nat.card D

end MannPeriodic

namespace MannPeriodic.Frattini
open MannOdd Subgroup MannOdd.Transport MannOdd.RelativeCocycles MannOdd.OuterQuotient
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

theorem transfer (hodd : 2 < p) (hG : IsPGroup p G)
    (hAut : IsPGroup p (MulAut G)) (cap : RankCap p G)
    (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G) (hex : ¬ E ≤ frattini G) :
    FrattiniTransfer p G := by
  have hB := LineComparison.frattiniCenter_le_every_maximum hodd hG hAut cap
  have hline := LineUniqueness.common_image hodd hG hAut cap
  obtain ⟨D,hd,hc,hfix,hdc,_⟩ := LineDetection.exists_detecting_shears (by omega) hG hAut cap E hE hex
  have hc' : D ≤ centralizer (innerAut G : Set (MulAut G)) :=
    fun a ha => (mem_centralizer_inner_iff a).mpr (hc a ha)
  have hroots (K : Subgroup G) (hK : K ∈ MaximumElementaryAt p G) (x : G)
      (hz : x ∈ upperCentralSeries G 2) (hxp : x ^ p = 1) : x ∈ K :=
    CommonLine.root_mem_of_common_image _ hB hline (fun L hL => Nat.le_of_dvd hp.out.pos
      (FrattiniImage.card_frattini_image_dvd_prime (by omega) hG hAut cap L hL)) K hK x hxp
      (CommonLine.zTwo_root_centralizes_frattini x hz hxp)
  have hdis (K : MaximumElementaryAt p G) : D ⊓ K.val.map MulAut.conj = ⊥ := by
    apply eq_bot_iff.mpr
    rintro z ⟨hz,⟨x,hx,rfl⟩⟩
    have hz2 := (CommonLine.conj_mem_centralizer_iff x).mp (hc' hz)
    have hxE := hroots E hE x hz2 (K.property.1.1 x hx)
    have hi := MannOdd.LineDetection.detects_inner_intersection D E hE.1 hfix
    exact hi ▸ (show MulAut.conj x ∈ D ⊓ E.map MulAut.conj from ⟨hz,⟨x,hxE,rfl⟩⟩)
  let σ (K : MaximumElementaryAt p G) : MaximumElementaryAt p (MulAut G) :=
    ⟨_, LineDetection.maximum_product_of_disjoint cap D hd hc hdc K.val K.property (hdis K)⟩
  refine ⟨D, σ, ?_, fun _ => rfl⟩
  intro K L h
  have heq : D ⊔ K.val.map MulAut.conj = D ⊔ L.val.map MulAut.conj := congrArg Subtype.val h
  exact Subtype.ext (le_antisymm
    (CommonLine.actorProduct_reflects_le hodd D hc' hroots K.property.1 L.property heq.le)
    (CommonLine.actorProduct_reflects_le hodd D hc' hroots L.property.1 K.property heq.ge))

theorem rank_witness (hodd : 2 < p) (hG : IsPGroup p G)
    (hAut : IsPGroup p (MulAut G)) (cap : RankCap p G)
    (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G) (hex : ¬ E ≤ frattini G) :
    RankWitness p G := by
  obtain ⟨D,hd,hc,hfix,hdc,_⟩ := LineDetection.exists_detecting_shears (by omega) hG hAut cap E hE hex
  let I := E.map (MulAut.conj : G →* MulAut G)
  have hcomm : ∀ d ∈ D, ∀ b ∈ I, Commute d b := by
    rintro d hD _ ⟨x,_,rfl⟩
    exact commutes_conj_of_central_displacement d (hc d hD) x
  have hdis : D ⊓ I = ⊥ := MannOdd.LineDetection.detects_inner_intersection D E hE.1 hfix
  have hmax := LineDetection.maximum_product_of_disjoint cap D hd hc hdc E hE hdis
  refine ⟨E,hE,D ⊔ I,hmax.1,?_⟩
  have hj := card_sup_mul_card_inf D I (le_normalizer_of_commuting hcomm)
  rw [hdis, show Nat.card (⊥ : Subgroup (MulAut G)) = 1 from Nat.card_unique, mul_one, hdc] at hj
  have hk := card_innerImage_times_kernel E
  rw [Nat.card_congr (StrictTransport.centerPartEquiv E hE)] at hk
  exact (hj.trans ((Nat.mul_comm _ _).trans hk)).ge

end MannPeriodic.Frattini

namespace MannPeriodic.Residual
open MannOdd Subgroup MannOdd.Transport MannOdd.StrictTransport MannOdd.RelativeCocycles
open scoped Pointwise
variable {p : ℕ} {P : Type} [Group P] [Finite P]
variable (A : LiftedActors p P)

def BadImplementer (x : P) : Prop :=
  x ∈ J p P ∧ x ^ p = 1 ∧ MulAut.conj x ∈ A.D ∧ x ∉ T p P

omit [Finite P] in
private theorem centralOnJoin (a : MulAut P) (ha : a ∈ A.D) (j : P) (hj : j ∈ J p P) :
    a j * j⁻¹ ∈ center P := by
  exact mem_center_iff.mpr fun y => ((A.central (A.onJoin a ha j hj)).2.1 y (mem_top y)).symm.eq

omit [Finite P] in
private theorem actorCommutes (a : MulAut P) (ha : a ∈ A.D) (j : P) (hj : j ∈ J p P) :
    Commute a (MulAut.conj j) := by
  change a * MulAut.conj j = MulAut.conj j * a
  ext v
  change a (j * v * j⁻¹) = j * a v * j⁻¹
  rw [map_mul, map_mul, map_inv]
  let w := a j * j⁻¹
  have hw : w ∈ center P := centralOnJoin A a ha j hj
  have hj' : a j = w * j := by simp [w, mul_assoc]
  rw [hj', mul_inv_rev]
  have h : Commute w (j * a v * j⁻¹) := (mem_center_iff.mp hw _).symm
  calc
    w * j * a v * (j⁻¹ * w⁻¹) = w * (j * a v * j⁻¹) * w⁻¹ := by group
    _ = j * a v * j⁻¹ := mul_inv_eq_iff_eq_mul.mpr h.eq

private def centerPart : ((center P).subgroupOf (T p P)) ≃ U p P where
  toFun x := ⟨x.1.1, mem_top _, fun y _ => (mem_center_iff.mp x.2 y).symm, x.1.2.2.2⟩
  invFun x := ⟨⟨x.1, Thompson.centralRoots_le_thompson x.2,
    fun y _ => x.2.2.1 y (mem_top _), x.2.2.2⟩,
    mem_center_iff.mpr (fun y => (x.2.2.1 y (mem_top _)).symm.eq)⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Finite P] in
private theorem difference_root [hp : Fact p.Prime] (hodd : 2 < p) (x y : P)
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hyJ : y ∈ J p P)
    (hzD : MulAut.conj (x * y⁻¹) ∈ A.D) : (x * y⁻¹) ^ p = 1 := by
  let c := ⁅y⁻¹, x⁆
  have hc : c ∈ center P := by
    have h := centralOnJoin A _ hzD y⁻¹ ((J p P).inv_mem hyJ)
    have heq : c = ((x * y⁻¹) * y⁻¹ * (x * y⁻¹)⁻¹ * (y⁻¹)⁻¹)⁻¹ := by
      dsimp [c, commutatorElement_def]; group
    exact heq ▸ (center P).inv_mem h
  have hh : y⁻¹ * x = c * (x * y⁻¹) := by dsimp [c, commutatorElement_def]; group
  have hyp : (y⁻¹) ^ p = 1 := by rw [inv_pow, hy, inv_one]
  have hcp : c ^ p = 1 := CommonLine.central_commutator_pow y⁻¹ x hyp hc
  obtain ⟨t, ht⟩ := hp.out.dvd_choose_self (by decide : 2 ≠ 0) hodd
  rw [CommonLine.power_of_central_commutator x y⁻¹ c hh hc, hx, hyp, ht, pow_mul, hcp,
    one_pow, one_mul, one_mul]

theorem transfer_and_witness_of_no_bad [hp : Fact p.Prime] (hodd : 2 < p) (cap : RankCap p P)
    (hgood : ∀ x : P, ¬ BadImplementer A x) : FrattiniTransfer p P ∧ RankWitness p P := by
  let obj (E : MaximumElementaryAt p P) := A.D ⊔ E.val.map MulAut.conj
  have hTE (E : MaximumElementaryAt p P) : T p P ≤ E.val :=
    elementaryCenter_le_maximum E.property (Thompson.maximum_le E.property)
  have hc (E : MaximumElementaryAt p P) :
      ∀ d ∈ A.D, ∀ b ∈ E.val.map MulAut.conj, Commute d b := by
    rintro d hd _ ⟨x,hx,rfl⟩
    exact actorCommutes A d hd x (Thompson.maximum_le E.property hx)
  have hT (x : P) (hxJ : x ∈ J p P) (hx : x ^ p = 1) (hD : MulAut.conj x ∈ A.D) :
      x ∈ T p P := by_contra fun hn => hgood x ⟨hxJ,hx,hD,hn⟩
  have hsize (E : MaximumElementaryAt p P) : Nat.card (obj E) = Nat.card E.val := by
    have hi : A.D ⊓ E.val.map MulAut.conj = (T p P).map MulAut.conj := by
      apply le_antisymm
      · rintro _ ⟨hD,x,hx,rfl⟩
        exact ⟨x,hT x (Thompson.maximum_le E.property hx) (E.property.1.1 x hx) hD,rfl⟩
      · exact le_inf A.containsInner (Subgroup.map_mono (hTE E))
    have hsup := card_sup_mul_card_inf A.D (E.val.map MulAut.conj) (le_normalizer_of_commuting (hc E))
    have hE := card_innerImage_times_kernel E.val
    have hcore := card_innerImage_times_kernel (T p P)
    rw [hi, A.size, ← hcore] at hsup
    rw [Nat.card_congr (centerPart (P := P) (p := p))] at hsup
    rw [Nat.card_congr (centerPartEquiv E.val E.property)] at hE
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (T p P).map MulAut.conj))
    calc
      Nat.card (obj E) * Nat.card ((T p P).map MulAut.conj) =
        Nat.card ((T p P).map MulAut.conj) * Nat.card (U p P) * Nat.card (E.val.map MulAut.conj) := hsup
      _ = (Nat.card (E.val.map MulAut.conj) * Nat.card (U p P)) * Nat.card ((T p P).map MulAut.conj) := by ac_rfl
      _ = _ := by rw [hE]
  have hmax (E : MaximumElementaryAt p P) : obj E ∈ MaximumElementaryAt p (MulAut P) := by
    exact ⟨elementary_sup_of_commuting A.elementary (elementary_map _ E.property.1) (hc E),
      fun K hK => (cap E.val E.property K hK).trans_eq (hsize E).symm⟩
  let σ (E : MaximumElementaryAt p P) : MaximumElementaryAt p (MulAut P) := ⟨obj E, hmax E⟩
  have reflect (E K : MaximumElementaryAt p P) (hle : obj E ≤ obj K) : E.val ≤ K.val := by
    intro x hx
    have hmem : MulAut.conj x ∈ obj K := hle (Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ hx))
    change MulAut.conj x ∈ ((A.D ⊔ K.val.map MulAut.conj : Subgroup (MulAut P)) : Set _) at hmem
    rw [coe_sup_of_commuting _ _ (hc K)] at hmem
    obtain ⟨a, ha, _, ⟨y, hy, rfl⟩, he⟩ := hmem
    have hz : MulAut.conj (x * y⁻¹) ∈ A.D := by
      change a * MulAut.conj y = MulAut.conj x at he
      rwa [map_mul, map_inv, ← he, mul_assoc, mul_inv_cancel, mul_one]
    have hyJ := Thompson.maximum_le K.property hy
    have hxJ := Thompson.maximum_le E.property hx
    have hpz := difference_root A hodd x y (E.property.1.1 x hx) (K.property.1.1 y hy) hyJ hz
    have hzin := hTE K (hT _ ((J p P).mul_mem hxJ ((J p P).inv_mem hyJ)) hpz hz)
    simpa [mul_assoc] using! K.val.mul_mem hzin hy
  obtain ⟨W,hW⟩ := Thompson.maximum_nonempty (G := P) p
  refine ⟨⟨A.D,σ,?_,fun _ => rfl⟩,W,hW,obj ⟨W,hW⟩,(hmax ⟨W,hW⟩).1,(hsize ⟨W,hW⟩).ge⟩
  intro E K he
  have h : obj E = obj K := congrArg Subtype.val he
  exact Subtype.ext (le_antisymm (reflect E K h.le) (reflect K E h.ge))

theorem transfer_of_no_bad [hp : Fact p.Prime] (hodd : 2 < p) (cap : RankCap p P)
    (hgood : ∀ x : P, ¬ BadImplementer A x) : FrattiniTransfer p P :=
  (transfer_and_witness_of_no_bad A hodd cap hgood).1

end MannPeriodic.Residual

noncomputable section
open CategoryTheory Module groupCohomology
open MannOdd.Restriction MannOdd.LineLifting
namespace MannPeriodic.Transvection
variable {k C S : Type} [Field k] [Group C] [Group S]

abbrev leftRep (A : Rep k (C × S)) := restrictRep (MonoidHom.inl C S) A

abbrev rightRep (A : Rep k (C × S)) := restrictRep (MonoidHom.inr C S) A

private theorem commute_factors (A : Rep k (C × S)) (c : C) (s : S) (v : A) :
    (rightRep A).ρ s ((leftRep A).ρ c v) = (leftRep A).ρ c ((rightRep A).ρ s v) := by
  have h : ((1,s) : C × S) * (c,1) = (c,1) * (1,s) := by simp
  exact LinearMap.congr_fun (by simpa only [map_mul] using! congrArg A.ρ h) v

private theorem act_factors (A : Rep k (C × S)) (c : C) (s : S) (v : A) :
    A.ρ (c,s) v = (leftRep A).ρ c ((rightRep A).ρ s v) := by
  have h : ((c,s) : C × S) = (c,1) * (1,s) := by simp
  exact LinearMap.congr_fun ((congrArg A.ρ h).trans (map_mul _ _ _)) v

def restriction (A : Rep k (C × S)) : cocycles₁ A →ₗ[k] cocycles₁ (rightRep A) where
  toFun z := ⟨fun s => z (1,s), by
    apply (mem_cocycles₁_iff _).2
    intro s t
    have h := (mem_cocycles₁_iff _).1 z.2 ((1,s) : C × S) (1,t)
    simpa only [Prod.mk_mul_mk, one_mul] using! h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def onCocycles {H : Type} [Group H] (A : Rep k H) (T : Module.End k A)
    (h : ∀ g v, T (A.ρ g v) = A.ρ g (T v)) : Module.End k (cocycles₁ A) where
  toFun z := ⟨fun g => T (z g), by
    apply (mem_cocycles₁_iff _).2
    intro g x
    have hz : z (g*x) = A.ρ g (z x) + z g := (mem_cocycles₁_iff _).1 z.2 g x
    rw [hz, map_add, h]⟩
  map_add' x y := cocycles₁_ext fun g => T.map_add (x g) (y g)
  map_smul' t x := cocycles₁_ext fun g => T.map_smul t (x g)

private def leftDelta (A : Rep k (C × S)) (s : S) : Module.End k (cocycles₁ (leftRep A)) :=
  onCocycles (leftRep A) ((rightRep A).ρ s - 1) (by
    intro c v
    change (rightRep A).ρ s ((leftRep A).ρ c v) - (leftRep A).ρ c v = _
    rw [commute_factors]
    exact (map_sub _ _ _).symm)

private def rightDelta (A : Rep k (C × S)) (c : C) : Module.End k (cocycles₁ (rightRep A)) :=
  onCocycles (rightRep A) ((leftRep A).ρ c - 1) (by
    intro s v
    change (leftRep A).ρ c ((rightRep A).ρ s v) - (rightRep A).ρ s v = _
    rw [← commute_factors]
    exact (map_sub _ _ _).symm)

theorem extend [Finite C] (A : Rep k (C × S)) (g : C) (hgen : ∀ c, c ∈ Subgroup.zpowers g)
    (hNorm : cyclicNorm (leftRep A) g = 0) (d : cocycles₁ (rightRep A)) (w : A)
    (hcompat : ∀ s, (leftRep A).ρ g (d s) - d s = (rightRep A).ρ s w - w) :
    ∃ z : cocycles₁ A, restriction A z = d ∧ z (g,1) = w := by
  let e := cyclicCocycleEquiv (leftRep A) g hgen
  have hw : w ∈ LinearMap.ker (cyclicNorm (leftRep A) g) := by simp [hNorm]
  obtain ⟨l,hl⟩ := e.surjective ⟨w,hw⟩
  have hlg : l g = w := congrArg Subtype.val hl
  have hcomm (c : C) (s : S) :
      (leftRep A).ρ c (d s) + l c = (rightRep A).ρ s (l c) + d s := by
    have h : principal (leftRep A) (d s) = leftDelta A s l := by
      apply e.injective
      apply Subtype.ext
      change (leftRep A).ρ g (d s) - d s = (rightRep A).ρ s (l g) - l g
      rw [hlg, hcompat s]
    have h' := congrArg (fun z : cocycles₁ (leftRep A) => z c) h
    change (leftRep A).ρ c (d s) - d s = (rightRep A).ρ s (l c) - l c at h'
    exact (sub_eq_sub_iff_add_eq_add.mp h')
  let z : cocycles₁ A := ⟨fun x => (leftRep A).ρ x.1 (d x.2) + l x.1, by
    apply (mem_cocycles₁_iff _).2
    rintro ⟨c,s⟩ ⟨b,t⟩
    have hd : d (s*t) = (rightRep A).ρ s (d t) + d s := (mem_cocycles₁_iff _).1 d.2 s t
    have hl' : l (c*b) = (leftRep A).ρ c (l b) + l c := (mem_cocycles₁_iff _).1 l.2 c b
    change (leftRep A).ρ (c*b) (d (s*t)) + l (c*b) =
      A.ρ (c,s) ((leftRep A).ρ b (d t) + l b) + ((leftRep A).ρ c (d s) + l c)
    rw [act_factors, hd, hl', map_mul]
    simp only [mul_apply_eq_comp, map_add]
    have h := congrArg ((leftRep A).ρ c) (hcomm b s)
    simp only [map_add] at h
    rw [commute_factors A b s (d t)]
    linear_combination (norm := abel) h⟩
  refine ⟨z, cocycles₁_ext fun s => ?_, ?_⟩
  · change (leftRep A).ρ 1 (d s) + l 1 = d s
    rw [map_one, cocycles₁_map_one, add_zero]
    rfl
  · change (leftRep A).ρ g (d 1) + l g = w
    rw [cocycles₁_map_one, map_zero, zero_add, hlg]

theorem restriction_principal [Finite C] [Finite S] (A : Rep k (C × S))
    [FiniteDimensional k A] (g : C) (hgen : ∀ c, c ∈ Subgroup.zpowers g)
    (hNorm : cyclicNorm (leftRep A) g = 0)
    (hbound : finrank k (H1 A) ≤ finrank k A.ρ.invariants) :
    ∀ z : cocycles₁ A, restriction A z ∈ LinearMap.range (principal (rightRep A)) := by
  classical
  letI := Fintype.ofFinite C
  letI := Fintype.ofFinite S
  let R := rightRep A
  haveI : FiniteDimensional k R := inferInstanceAs (FiniteDimensional k A)
  let r : cocycles₁ A →ₗ[k] cocycles₁ R := restriction A
  let ev : LinearMap.ker r →ₗ[k] A :=
    { toFun := fun z => z.1 (g,1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hin : R.ρ.invariants ≤ LinearMap.range ev := by
    intro v hv
    obtain ⟨z,hz,he⟩ := extend A g hgen hNorm (0 : cocycles₁ R) v (by
      intro s
      change (leftRep A).ρ g 0 - 0 = R.ρ s v - v
      simp only [map_zero, sub_self, hv s])
    exact ⟨⟨z,hz⟩,he⟩
  have hk : finrank k R.ρ.invariants ≤ finrank k (LinearMap.ker r) :=
    (Submodule.finrank_mono hin).trans (LinearMap.finrank_range_le ev)
  have hi : LinearMap.range (principal R) ≤ LinearMap.range r := by
    rintro _ ⟨v,rfl⟩
    exact ⟨principal A v,rfl⟩
  have hr := r.finrank_range_add_finrank_ker
  have hpr := (principal R).finrank_range_add_finrank_ker
  rw [ker_principal] at hpr
  have hdim : finrank k R = finrank k A := rfl
  have he := cocycleDimension A
  have hle : finrank k (cocycles₁ A) ≤ finrank k A := by omega
  have hle' : finrank k (LinearMap.range r) ≤ finrank k (LinearMap.range (principal R)) :=
    Nat.le_of_add_le_add_right <| calc
      _ ≤ finrank k (LinearMap.range r) + finrank k (LinearMap.ker r) := Nat.add_le_add_left hk _
      _ = _ := hr
      _ ≤ _ := hle
      _ = _ := hdim.symm.trans hpr.symm
  have hsame : LinearMap.range (principal R) = LinearMap.range r :=
    Submodule.eq_of_le_of_finrank_eq hi ((Submodule.finrank_mono hi).antisymm hle')
  intro z
  exact hsame.symm ▸ LinearMap.mem_range_self r z

variable {p : ℕ} [Fact p.Prime]

theorem complement_principal [Finite C] [Finite S] (A : Rep (ZMod p) (C × S))
    [FiniteDimensional (ZMod p) A] (g : C) (hgen : ∀ c, c ∈ Subgroup.zpowers g)
    (hg : orderOf g = p) (hNorm : cyclicNorm (leftRep A) g = 0)
    (hbound : finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants) :
    Function.Surjective (principal (rightRep A)) := by
  let R := rightRep A
  let D := rightDelta A g
  let T := (leftRep A).ρ g - 1
  have saturate (d : cocycles₁ R) (hd : D d ∈ LinearMap.range (principal R)) :
      d ∈ LinearMap.range (principal R) := by
    obtain ⟨w,hw⟩ := hd
    obtain ⟨z,hz,_⟩ := extend A g hgen hNorm d w (fun s =>
      (congrArg (fun v : cocycles₁ R => v s) hw).symm)
    rw [← hz]
    exact restriction_principal A g hgen hNorm hbound z
  have hpow (n : ℕ) (d : cocycles₁ R) (s : S) :
      ((D ^ n) d) s = (T ^ n) (d s) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change T (((D ^ n) d) s) = _
      rw [ih]
  have hnil : T ^ (p-1) = 0 :=
    (MannOdd.LocalCocycles.cyclicNorm_eq_displacement_pow (leftRep A) g hg).symm.trans hNorm
  intro d
  have descend (n : ℕ) (hn : (D ^ n) d ∈ LinearMap.range (principal R)) :
      d ∈ LinearMap.range (principal R) := by
    induction n with
    | zero => exact hn
    | succ n ih =>
      apply ih
      apply saturate
      simpa only [pow_succ', mul_apply_eq_comp] using! hn
  apply descend (p-1)
  have hzero : (D ^ (p-1)) d = 0 := by
    apply cocycles₁_ext
    intro s
    rw [hpow,hnil]
    rfl
  rw [hzero]
  exact Submodule.zero_mem _

open Subgroup
variable {Q : Type} [Group Q] [Finite Q]

set_option maxHeartbeats 600000 in

theorem independent_line_H1_zero (hQ : IsPGroup p Q)
    (A : Rep (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (hbound : finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants)
    (z a : Q) (hz : orderOf z = p) (ha : orderOf a = p)
    (hcomm : Commute z a) (haZ : a ∉ zpowers z) (hNorm : cyclicNorm A z = 0) :
    finrank (ZMod p) (H1 (restrictRep (zpowers a).subtype A)) = 0 := by
  let C := zpowers z
  let S := zpowers a
  have commute (c : C) (s : S) : Commute (C.subtype c) (S.subtype s) := by
    obtain ⟨m,hm⟩ := mem_zpowers_iff.mp c.property
    obtain ⟨n,hn⟩ := mem_zpowers_iff.mp s.property
    change Commute (c : Q) (s : Q)
    rw [← hm, ← hn]
    exact hcomm.zpow_zpow m n
  let f := C.subtype.noncommCoprod S.subtype commute
  have inj : Function.Injective f := by
    apply (MonoidHom.noncommCoprod_injective _ _ _).mpr
    refine ⟨Subtype.val_injective, Subtype.val_injective, ?_⟩
    rw [C.range_subtype, S.range_subtype]
    letI : Fact (Nat.card S).Prime := ⟨((Nat.card_zpowers a).trans ha).symm ▸ Fact.out⟩
    have ht : C.subgroupOf S ≠ ⊤ := by
      intro h
      apply haZ
      exact (show (⟨a,mem_zpowers a⟩ : S) ∈ C.subgroupOf S from h ▸ mem_top _)
    have hb := (C.subgroupOf S).eq_bot_or_eq_top_of_prime_card.resolve_right ht
    apply disjoint_iff_inf_le.mpr
    rintro x ⟨hxc,hxs⟩
    have h : (⟨x,hxs⟩ : S) ∈ C.subgroupOf S := hxc
    rw [hb] at h
    exact congrArg Subtype.val (show (⟨x,hxs⟩ : S) = 1 from h)
  let D := f.range
  let e : C × S ≃* D := MonoidHom.ofInjective inj
  let B := restrictRep f A
  let RD := restrictRep D.subtype A
  haveI : FiniteDimensional (ZMod p) B := inferInstanceAs (FiniteDimensional (ZMod p) A)
  haveI : FiniteDimensional (ZMod p) RD := inferInstanceAs (FiniteDimensional (ZMod p) A)
  have hr := subgroupRestrictionInequality hQ D A
  have hh : finrank (ZMod p) (H1 RD) ≤ finrank (ZMod p) RD.ρ.invariants :=
    Nat.le_of_add_le_add_right ((Nat.add_le_add_left (Nat.mul_le_mul_left D.index hbound) _).trans hr)
  let v : B ≃ₗ[ZMod p] RD := LinearEquiv.refl _ _
  have he (t : C × S) (x : B) : v (B.ρ t x) = RD.ρ (e t) (v x) := rfl
  rw [← MannOdd.RepReindex.H1_finrank_eq e B RD v he,
    ← (MannOdd.RepReindex.fixedEquiv e B RD v he).finrank_eq] at hh
  let g : C := ⟨z,mem_zpowers z⟩
  have hg : orderOf g = p := (Subgroup.orderOf_coe g).symm.trans hz
  have hgen (c : C) : c ∈ zpowers g := by
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp c.property
    exact mem_zpowers_iff.mpr ⟨i,Subtype.ext hi⟩
  have hlg : (leftRep B).ρ g = A.ρ z := by
    change A.ρ (z * 1) = A.ρ z
    rw [mul_one]
  have hn : cyclicNorm (leftRep B) g = 0 := by
    rw [MannOdd.LocalCocycles.cyclicNorm_eq_displacement_pow (leftRep B) g hg, hlg,
      ← MannOdd.LocalCocycles.cyclicNorm_eq_displacement_pow A z hz]
    exact hNorm
  have hp := complement_principal B g hgen hg hn hh
  let R := restrictRep S.subtype A
  haveI : FiniteDimensional (ZMod p) R := inferInstanceAs (FiniteDimensional (ZMod p) A)
  haveI : FiniteDimensional (ZMod p) (rightRep B) := inferInstanceAs (FiniteDimensional (ZMod p) A)
  have h0 : finrank (ZMod p) (H1 (rightRep B)) = 0 := by
    rw [(H1Iso (rightRep B)).toLinearEquiv.finrank_eq]
    change finrank (ZMod p) (cocycles₁ (rightRep B) ⧸ LinearMap.range (principal (rightRep B))) = 0
    rw [LinearMap.range_eq_top.mpr hp]
    apply Module.finrank_zero_of_subsingleton
  let vS : rightRep B ≃ₗ[ZMod p] R := LinearEquiv.refl _ _
  have heS (s : S) (x : rightRep B) : vS ((rightRep B).ρ s x) = R.ρ s (vS x) := by
    change A.ρ (1 * (s : Q)) x = A.ρ (s : Q) x
    rw [one_mul]
  rwa [MannOdd.RepReindex.H1_finrank_eq (MulEquiv.refl S) (rightRep B) R vS heS] at h0

theorem independent_line_dvd (hodd : 2 < p) (hQ : IsPGroup p Q)
    (A : Rep (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (hbound : finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants)
    (z a : Q) (hz : orderOf z = p) (ha : orderOf a = p)
    (hcomm : Commute z a) (haZ : a ∉ zpowers z) (hsq : (A.ρ z - 1) ^ 2 = 0) :
    p ∣ finrank (ZMod p) A := by
  classical
  let S := zpowers a
  let R := restrictRep S.subtype A
  letI := Fintype.ofFinite S
  haveI : FiniteDimensional (ZMod p) R := inferInstanceAs (FiniteDimensional (ZMod p) A)
  have hn : cyclicNorm A z = 0 := by
    simpa only [cyclicNorm, hz] using! normSum_eq_zero_of_quadratic hodd A z hsq
  obtain ⟨i,hi⟩ := cofree_of_H1_zero (hQ.to_subgroup S) R
    (independent_line_H1_zero hQ A hbound z a hz ha hcomm haZ hn)
  have he := (LinearEquiv.ofBijective i.hom.toLinearMap hi).finrank_eq
  change finrank (ZMod p) A = finrank (ZMod p) (S → R.ρ.invariants) at he
  refine ⟨finrank (ZMod p) R.ρ.invariants, ?_⟩
  have hS : Fintype.card S = p := by rw [← Nat.card_eq_fintype_card]; exact (Nat.card_zpowers a).trans ha
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hS] using! he

theorem central_quadratic_dvd (hodd : 2 < p) (hQ : IsPGroup p Q) (hn : ¬IsCyclic Q)
    (A : Rep (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (hbound : finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants)
    (z : Q) (hz : orderOf z = p) (hcentral : z ∈ center Q) (hsq : (A.ρ z - 1) ^ 2 = 0) :
    p ∣ finrank (ZMod p) A := by
  obtain ⟨a,ha,haz⟩ := MannOdd.LocalNormalizer.order_p_outside_central hodd hQ hn
    (zpowers z) (zpowers_le.mpr hcentral) ((Nat.card_zpowers z).trans hz)
  exact independent_line_dvd hodd hQ A hbound z a hz ha
    ((mem_center_iff.mp hcentral a).symm) haz hsq

open MannOdd.RelativeCocycles MannOdd.StrictTransport MannOdd.Transport

theorem H1_le_of_maximum_inside (hcap : MannPeriodic.SmallDefect.ActorCapacity p Q)
    (X : Subgroup Q) [X.Normal] (E : MaximumElementaryAt p Q) (hEX : E.val ≤ X) :
    finrank (ZMod p) (H1 (relativeRepresentation X p)) ≤
      finrank (ZMod p) (relativeRepresentation X p).ρ.invariants := by
  let A := relativeRepresentation X p
  have hu : elementaryCenter (⊤ : Subgroup Q) p ≤ X :=
    (elementaryCenter_le_maximum E.property le_top).trans hEX
  have ho := MannPeriodic.SmallDefect.relative_cohomology_order_bound p hcap X E.val hEX
    (elementaryCenter_le_maximum E.property hEX) E.property.1 E
  rw [← card_relative_invariants_eq_card_elementaryCenter X p hu] at ho
  have hle : Nat.card (H1 A) ≤ Nat.card A.ρ.invariants := Nat.le_of_mul_le_mul_left ho Nat.card_pos
  have card (V : Type) [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] :
      Nat.card V = p ^ finrank (ZMod p) V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [card (H1 A), card A.ρ.invariants] at hle
  exact (Nat.pow_le_pow_iff_right (Fact.out : Nat.Prime p).one_lt).mp hle

theorem relative_central_quadratic_dvd (hodd : 2 < p) (hQ : IsPGroup p Q)
    (hcap : MannPeriodic.SmallDefect.ActorCapacity p Q) (X : Subgroup Q) [X.Normal]
    (E : MaximumElementaryAt p Q) (hEX : E.val ≤ X) (hn : ¬ IsCyclic (Q ⧸ X))
    (z : Q ⧸ X) (hz : orderOf z = p) (hcentral : z ∈ center (Q ⧸ X))
    (hsq : ((relativeRepresentation X p).ρ z - 1) ^ 2 = 0) :
    p ∣ finrank (ZMod p) (relativeRepresentation X p) :=
  central_quadratic_dvd hodd (hQ.to_quotient X) hn (relativeRepresentation X p)
    (H1_le_of_maximum_inside hcap X E hEX) z hz hcentral hsq

end MannPeriodic.Transvection
end

namespace MannPeriodic.Residual
open MannOdd Subgroup MannOdd.Transport MannOdd.StrictTransport MannOdd.RelativeCocycles
open scoped Pointwise
variable {p : ℕ} {P : Type} [Group P] [Finite P] (A : LiftedActors p P)

private abbrev badKernel (p : ℕ) (x : P) := J p P ⊓ centralizer ({x} : Set P)

omit [Finite P] in
private theorem badKernel_normal (x : P) (hx : BadImplementer A x) : (badKernel p x).Normal := by
  constructor
  rintro y ⟨hyJ,hyx⟩ g
  refine ⟨(inferInstance : (J p P).Normal).conj_mem y hyJ g, mem_centralizer_singleton_iff.mpr ?_⟩
  have ht : g⁻¹ * x * g * x⁻¹ ∈ T p P := by
    have h := (T p P).inv_mem (A.displacement (MulAut.conj x) hx.2.2.1 g⁻¹)
    simpa [MulAut.conj_apply, mul_assoc] using! h
  have hc : Commute (g⁻¹*x*g) y := by
    have h := (ht.2.1 y hyJ).mul_left (mem_centralizer_singleton_iff.mp hyx).symm
    simpa [mul_assoc] using! h
  have h := hc.symm.map (MulAut.conj g).toMonoidHom
  simpa [MulAut.conj_apply, mul_assoc] using! h

private def badCharacter (x : P) (hx : BadImplementer A x) : J p P →* A.L where
  toFun j := ⟨⁅x,j.val⁆, A.onJoin (MulAut.conj x) hx.2.2.1 j.val j.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' j k := by
    apply Subtype.ext
    change ⁅x,j.val*k.val⁆ = ⁅x,j.val⁆ * ⁅x,k.val⁆
    have hc : Commute (⁅x,k.val⁆) j.val := (A.central
      (A.onJoin (MulAut.conj x) hx.2.2.1 k.val k.property)).2.1 j.val (mem_top _)
    calc
      ⁅x,j.val*k.val⁆ = ⁅x,j.val⁆ * (j.val * ⁅x,k.val⁆ * j.val⁻¹) := by
        simp only [commutatorElement_def]; group
      _ = _ := by rw [← hc.eq, mul_assoc, mul_inv_cancel, mul_one]

omit [Finite P] in
private theorem some_maximum_outside (x : P) (hx : BadImplementer A x) :
    ∃ E ∈ MaximumElementaryAt p P, ¬ E ≤ badKernel p x := by
  by_contra! all
  have h : J p P ≤ badKernel p x := sSup_le all
  apply hx.2.2.2
  exact ⟨hx.1, fun y hy => (mem_centralizer_singleton_iff.mp (h hy).2).symm, hx.2.1⟩

private theorem badQuotient_card [hp : Fact p.Prime] (hP : IsPGroup p P)
    (x : P) (hx : BadImplementer A x) [hn : (badKernel p x).Normal] :
    Nat.card ((J p P).map (QuotientGroup.mk' (badKernel p x))) = p := by
  let C := badKernel p x
  let f := badCharacter A x hx
  let q := QuotientGroup.mk' C
  let I := (J p P).map q
  have hk : f.ker = C.subgroupOf (J p P) := by
    ext j
    constructor
    · intro hj
      refine ⟨j.property, mem_centralizer_singleton_iff.mpr ?_⟩
      have h : ⁅x,j.val⁆ = 1 := congrArg Subtype.val (show f j = 1 from hj)
      exact (commutatorElement_eq_one_iff_commute.mp h).symm.eq
    · intro hj
      exact Subtype.ext (commutatorElement_eq_one_iff_commute.mpr
        (mem_centralizer_singleton_iff.mp hj.2).symm)
  have hC : C ≤ J p P := inf_le_left
  have hc : Nat.card f.ker = Nat.card C :=
    (congrArg (fun H : Subgroup (J p P) => Nat.card H) hk).trans
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hC).toEquiv)
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hc] at h1
  have h2 := RelativeRestriction.card_quotient_image_mul_inf C (J p P)
  rw [inf_eq_right.mpr hC] at h2
  have hsmall : Nat.card I ≤ p := calc
    Nat.card I = Nat.card f.range := Nat.eq_of_mul_eq_mul_right Nat.card_pos (h2.trans h1)
    _ ≤ Nat.card A.L := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = p := A.lineCard
  have hne : I ≠ ⊥ := by
    intro hi
    obtain ⟨E,hE,hout⟩ := some_maximum_outside A x hx
    apply hout
    apply (Thompson.maximum_le hE).trans
    simpa only [q, QuotientGroup.ker_mk'] using! ((Subgroup.map_eq_bot_iff (J p P)).mp hi)
  have hdiv := ((hP.to_quotient C).to_subgroup I).card_eq_or_dvd.resolve_left
    ((Subgroup.one_lt_card_iff_ne_bot I).2 hne).ne'
  exact hsmall.antisymm (Nat.le_of_dvd Nat.card_pos hdiv)

private theorem normal_line_central {K : Type} [Group K] [Finite K] [hp : Fact p.Prime]
    (hK : IsPGroup p K) (H : Subgroup K) [H.Normal] (hcard : Nat.card H = p) : H ≤ center K := by
  letI : MulAction K H := MulAction.compHom H (MulAut.conjNormal (H := H))
  have hone : (1 : H) ∈ MulAction.fixedPoints K H := by
    intro g; exact (MulAut.conjNormal g).map_one
  obtain ⟨v,hv,hn⟩ := hK.exists_fixed_point_of_prime_dvd_card_of_fixed_point H
    (hcard ▸ dvd_rfl) hone
  have hvcent : v.val ∈ center K := by
    apply mem_center_iff.mpr
    intro g
    exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (hv g))
  have hord : orderOf v = p := orderOf_eq_prime (hcard ▸ pow_card_eq_one') hn.symm
  have hgen : zpowers v.val = H := by
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr v.property)
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hord, hcard]
  rw [← hgen]
  exact zpowers_le.mpr hvcent

private theorem prime_image_generator {K : Type} [Group K] [Finite K]
    (L : Subgroup K) (hL : Nat.card L = p) (y : K) (hy : y ∈ L) (hord : orderOf y = p) :
    zpowers y = L := by
  apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hy)
  rw [Nat.card_zpowers,hord,hL]

private theorem replacement [hp : Fact p.Prime] (hP : IsPGroup p P)
    (C : Subgroup P) [C.Normal] (hCJ : C ≤ J p P) (hI : Nat.card ((J p P).map (QuotientGroup.mk' C)) = p)
    (hTZ : T p P ≤ elementaryCenter C p) (hstrict : ¬ elementaryCenter C p ≤ T p P)
    (E : MaximumElementaryAt p P) (y : P) (hy : y ∈ E.val) (hyC : y ∉ C) :
    Nat.card (elementaryCenter C p) = p * Nat.card (T p P) ∧
      ∃ E₀ : MaximumElementaryAt p P, E₀.val ≤ C := by
  let Z := elementaryCenter C p
  let q := QuotientGroup.mk' C
  let I := (J p P).map q
  let K := E.val ⊓ C
  let F := Z ⊔ K
  have hE : E.val ≤ J p P := Thompson.maximum_le E.property
  have hT : T p P ≤ E.val := elementaryCenter_le_maximum E.property hE
  have hy1 : q y ≠ 1 := fun h => hyC ((QuotientGroup.eq_one_iff _).1 h)
  have hyord : orderOf (q y) = p := orderOf_eq_prime (by rw [← map_pow,E.property.1.1 y hy,map_one]) hy1
  have hgen : zpowers (q y) = I := prime_image_generator I hI _ (Subgroup.mem_map_of_mem _ (hE hy)) hyord
  have hEi : E.val.map q = I := by
    apply le_antisymm (Subgroup.map_mono hE)
    change I ≤ E.val.map q
    rw [← hgen]
    exact zpowers_le.mpr (Subgroup.mem_map_of_mem q hy)
  have hspan : J p P ≤ C ⊔ zpowers y := by
    intro j hj
    have hqj : q j ∈ zpowers (q y) := hgen ▸ Subgroup.mem_map_of_mem q hj
    obtain ⟨n, hn⟩ := hqj
    change q y ^ n = q j at hn
    have hrem : j * (y ^ n)⁻¹ ∈ C := by
      apply (QuotientGroup.eq_one_iff _).1
      change q (j * (y ^ n)⁻¹) = 1
      rw [map_mul,map_inv,map_zpow,hn,mul_inv_cancel]
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using
      (C ⊔ zpowers y).mul_mem (Subgroup.mem_sup_left hrem)
        (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers y n))
  have hinf : Z ⊓ K = T p P := by
    apply le_antisymm
    · rintro w ⟨hw,hwe,hwc⟩
      refine ⟨hCJ hwc, ?_, hw.2.2⟩
      have hcentral : J p P ≤ centralizer ({w} : Set P) := by
        apply hspan.trans
        apply sup_le
        · exact fun k hk => mem_centralizer_singleton_iff.mpr (hw.2.1 k hk).symm.eq
        · exact zpowers_le.mpr (mem_centralizer_singleton_iff.mpr (E.property.1.2 y hy w hwe))
      exact fun j hj => (mem_centralizer_singleton_iff.mp (hcentral hj)).symm
    · exact le_inf hTZ (le_inf hT (hTZ.trans (elementaryCenter_le C p)))
  have hcomm : ∀ w ∈ Z, ∀ k ∈ K, Commute w k := fun w hw k hk => hw.2.1 k hk.2
  have hEK : IsElementaryAt p K :=
    ⟨fun k hk => E.property.1.1 k hk.1,fun k hk j hj => E.property.1.2 k hk.1 j hj.1⟩
  have hEF : IsElementaryAt p F := elementary_sup_of_commuting
    ⟨fun _ hw => hw.2.2, fun _ hw k hk => (hw.2.1 k hk.1).eq⟩ hEK hcomm
  have hsup : Nat.card F * Nat.card (T p P) = Nat.card Z * Nat.card K := by
    simpa only [hinf] using! card_sup_mul_card_inf Z K (le_normalizer_of_commuting hcomm)
  have hfactor : p * Nat.card K = Nat.card E.val := by
    have hfact := RelativeRestriction.card_quotient_image_mul_inf C E.val
    change Nat.card (E.val.map q) * Nat.card K = _ at hfact
    rwa [hEi,hI] at hfact
  have hu : Nat.card Z ≤ p * Nat.card (T p P) := by
    apply Nat.le_of_mul_le_mul_right (c := Nat.card K) _ Nat.card_pos
    calc
      Nat.card Z * Nat.card K = Nat.card F * Nat.card (T p P) := hsup.symm
      _ ≤ Nat.card E.val * Nat.card (T p P) := Nat.mul_le_mul_right _ (E.property.2 F hEF)
      _ = _ := by rw [← hfactor]; ac_rfl
  let tq := QuotientGroup.mk' (T p P)
  let Z' := Z.map tq
  have hz' : Z' ≠ ⊥ := by
    intro hb
    exact hstrict (by simpa only [tq,QuotientGroup.ker_mk'] using! ((Subgroup.map_eq_bot_iff Z).mp hb))
  have hdiv := ((hP.to_quotient (T p P)).to_subgroup Z').card_eq_or_dvd.resolve_left
    ((Subgroup.one_lt_card_iff_ne_bot Z').2 hz').ne'
  have hrat : Nat.card Z' * Nat.card (T p P) = Nat.card Z := by
    simpa only [show Z ⊓ T p P = T p P from inf_eq_right.mpr hTZ] using! RelativeRestriction.card_quotient_image_mul_inf (T p P) Z
  have hZcard : Nat.card Z = p * Nat.card (T p P) := hu.antisymm
    ((Nat.mul_le_mul_right _ (Nat.le_of_dvd Nat.card_pos hdiv)).trans_eq hrat)
  have hFE : Nat.card F = Nat.card E.val := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := T p P))
    rw [hsup,hZcard,← hfactor]
    ac_rfl
  refine ⟨hZcard, ⟨⟨F,hEF,fun M hM => (E.property.2 M hM).trans_eq hFE.symm⟩,?_⟩⟩
  exact sup_le (elementaryCenter_le C p) inf_le_right

private theorem quadratic_on_frat_coeff [hp : Fact p.Prime] (hP : IsPGroup p P)
    (C : Subgroup P) [C.Normal] (hTZ : T p P ≤ elementaryCenter C p)
    (hsize : Nat.card (elementaryCenter C p) = p * Nat.card (T p P))
    (y : P) (hy : y ∈ J p P) :
    ((relativeRepresentation C p).ρ (QuotientGroup.mk' C y) - 1) ^ 2 = 0 := by
  let Z := elementaryCenter C p
  let tq := QuotientGroup.mk' (T p P)
  let Z' := Z.map tq
  haveI : Z'.Normal := (inferInstance : Z.Normal).map tq (QuotientGroup.mk'_surjective _)
  have hrat : Nat.card Z' * Nat.card (T p P) = Nat.card Z := by
    simpa only [show Z ⊓ T p P = T p P from inf_eq_right.mpr hTZ] using! RelativeRestriction.card_quotient_image_mul_inf (T p P) Z
  have hZc := normal_line_central (hP.to_quotient (T p P)) Z'
    (Nat.eq_of_mul_eq_mul_right Nat.card_pos (hrat.trans hsize))
  let a := quotientAction C p ((QuotientGroup.mk' C) y)
  apply LinearMap.ext
  intro v
  let w := Additive.toMul (show Additive Z from v)
  change a (a w / w) / (a w / w) = 1
  apply div_eq_one.mpr
  apply Subtype.ext
  change y * ((y * w.val * y⁻¹) / w.val) * y⁻¹ = (y * w.val * y⁻¹) / w.val
  have hc := mem_center_iff.mp (hZc (Subgroup.mem_map_of_mem tq w.property)) (tq y)
  have ht : (y * w.val * y⁻¹) / w.val ∈ T p P := by
    apply (QuotientGroup.eq_one_iff _).1
    change tq ((y * w.val * y⁻¹) / w.val) = 1
    rw [map_div,map_mul,map_mul,map_inv,hc,mul_assoc,mul_inv_cancel,mul_one,div_self']
  exact mul_inv_eq_iff_eq_mul.mpr (ht.2.1 y hy).symm.eq

theorem dvd_of_bad [hp : Fact p.Prime] (hodd : 2 < p) (hP : IsPGroup p P)
    (cap : RankCap p P) (hn : ¬ IsCyclic (P ⧸ J p P)) (x : P) (hx : BadImplementer A x) :
    p ∣ Module.finrank (ZMod p) (Thompson.thompsonRep p P) + 1 := by
  let C := badKernel p x
  letI : C.Normal := badKernel_normal A x hx
  let q := QuotientGroup.mk' C
  let I := (J p P).map q
  let Z := elementaryCenter C p
  have hCJ : C ≤ J p P := inf_le_left
  have hI : Nat.card I = p := badQuotient_card A hP x hx
  have hTZ : T p P ≤ Z := by
    intro t ht
    refine ⟨⟨ht.1,mem_centralizer_singleton_iff.mpr (ht.2.1 x hx.1).eq⟩,
      fun c hc => ht.2.1 c (hCJ hc),ht.2.2⟩
  have hxZ : x ∈ Z := by
    exact ⟨⟨hx.1,mem_centralizer_singleton_iff.mpr rfl⟩,fun c hc =>
      (mem_centralizer_singleton_iff.mp hc.2).symm,hx.2.1⟩
  obtain ⟨E,hE,hout⟩ := some_maximum_outside A x hx
  obtain ⟨y, hy, hyC⟩ := Set.not_subset.mp hout
  have hyJ := Thompson.maximum_le hE hy
  obtain ⟨hsize,E₀,hE₀⟩ := replacement hP C hCJ hI hTZ (fun h => hx.2.2.2 (h hxZ)) ⟨E,hE⟩ y hy hyC
  have hsq := quadratic_on_frat_coeff hP C hTZ hsize y hyJ
  haveI : I.Normal := (inferInstance : (J p P).Normal).map q (QuotientGroup.mk'_surjective _)
  have hcent := normal_line_central (hP.to_quotient C) I hI (Subgroup.mem_map_of_mem q hyJ)
  have hord : orderOf (q y) = p := orderOf_eq_prime (by rw [← map_pow,hE.1.1 y hy,map_one])
    (fun h => hyC ((QuotientGroup.eq_one_iff _).1 h))
  have hnc : ¬ IsCyclic (P ⧸ C) := by
    intro hcyc
    let π := QuotientGroup.mk' (J p P)
    let f := QuotientGroup.lift C π (show C ≤ π.ker by simpa [π] using! hCJ)
    apply hn
    apply isCyclic_of_surjective (f := f)
    intro z
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (J p P) z
    exact ⟨q g,rfl⟩
  have hd := Transvection.relative_central_quadratic_dvd hodd hP
    (fun M K hK => cap M.val M.property K hK) C E₀ hE₀ hnc (q y) hord hcent hsq
  have card (W : Type) [AddCommGroup W] [Module (ZMod p) W] [FiniteDimensional (ZMod p) W] :
      Nat.card W = p ^ Module.finrank (ZMod p) W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hpow : p ^ Module.finrank (ZMod p) (relativeRepresentation C p) =
      p ^ (Module.finrank (ZMod p) (Thompson.thompsonRep p P) + 1) := by
    rw [← card, pow_succ, ← card, Nat.mul_comm]
    exact hsize
  exact (Nat.pow_right_injective hp.out.one_lt hpow) ▸ hd

include A

theorem transfer [hp : Fact p.Prime] (hodd : 2 < p) (hP : IsPGroup p P)
    (cap : RankCap p P) (hn : ¬ IsCyclic (P ⧸ J p P))
    (hsize : ¬ p ∣ Module.finrank (ZMod p) (Thompson.thompsonRep p P) + 1) :
    FrattiniTransfer p P :=
  transfer_of_no_bad A hodd cap fun x hx => hsize (dvd_of_bad A hodd hP cap hn x hx)

theorem rank_witness [hp : Fact p.Prime] (hodd : 2 < p) (hP : IsPGroup p P)
    (cap : RankCap p P) (hn : ¬ IsCyclic (P ⧸ J p P))
    (hsize : ¬ p ∣ Module.finrank (ZMod p) (Thompson.thompsonRep p P) + 1) :
    RankWitness p P :=
  (transfer_and_witness_of_no_bad A hodd cap
    (fun x hx => hsize (dvd_of_bad A hodd hP cap hn x hx))).2

end MannPeriodic.Residual

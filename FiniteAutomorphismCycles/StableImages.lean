import FiniteAutomorphismCycles.PrimeCycle

/-! Iterate the inner maps and compare the stabilized images and elementary ranks. -/

open scoped IsMulCommutative

open scoped commutatorElement

namespace MannOdd
open Transport
open scoped Pointwise
variable {G : Type*} [Group G]

def eventualImage (f : Monoid.End G) : Subgroup G := ⨅ n : ℕ, (f ^ n).range

theorem eventualImage_eq [Finite G] (f : Monoid.End G) (n : ℕ)
    (hn : 0 < n) (hi : f ^ (n + n) = f ^ n) :
    eventualImage f = (f ^ n).range := by
  apply le_antisymm (iInf_le _ n)
  apply le_iInf
  intro k
  have hs := PeriodicAutomorphismSequences.StableImage.imageEnd_surjective f n hn hi
  intro x hx
  obtain ⟨y, hy⟩ := hs.iterate k ⟨x, hx⟩
  refine ⟨(y : G), ?_⟩
  have hpow (j : ℕ) (z : PeriodicAutomorphismSequences.StableImage.image f n) :
      (((PeriodicAutomorphismSequences.StableImage.imageEnd f n)^[j] z : PeriodicAutomorphismSequences.StableImage.image f n) : G) = (f ^ j) z := by
    induction j with
    | zero => rfl
    | succ j hj =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact congrArg f hj
  exact (hpow k y).symm.trans (congrArg Subtype.val hy)

end MannOdd

namespace MannPeriodic.Cycle
open Subgroup MannOdd
universe u v w
variable {ι : Type u} (C : Cycle.{u,v} ι)

@[simp] theorem mark_edge (i : ι) (x : C.Phase (C.prev i)) :
    C.mark i (C.edge i x) = MulAut.conj x := (C.mark i).apply_symm_apply _

theorem edge_eq_one_iff (i : ι) (x : C.Phase (C.prev i)) :
    C.edge i x = 1 ↔ x ∈ center (C.Phase (C.prev i)) := by
  change (C.mark i).symm (MulAut.conj x) = 1 ↔ _
  rw [(C.mark i).symm.map_eq_one_iff, Subgroup.mem_center_iff]
  constructor
  · intro h y
    have hy := DFunLike.congr_fun h y
    change x * y * x⁻¹ = y at hy
    exact (mul_inv_eq_iff_eq_mul.mp hy).symm
  · intro h
    ext y
    change x * y * x⁻¹ = y
    rw [← h y]
    group

abbrev Centers := (i : ι) → center (C.Phase (C.prev i))

private def characterAt (S : Type w) [Group S] (i : ι) :
    (S →* C.Centers) →* (S →* center (C.Phase (C.prev i))) where
  toFun a := {
    toFun := fun x => a x i
    map_one' := congrFun a.map_one i
    map_mul' := fun x y => congrFun (a.map_mul x y) i }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem character_bound_of_phase_retracts [Finite ι] {S : Type w} [Group S]
    (A : ∀ i, Subgroup (C.Phase i)) (e : ∀ i, S ≃* A i)
    (r : ∀ i, C.Phase i →* A i) (hr : ∀ i (a : A i), r i a = a)
    (hz : ∀ i (z : center (C.Phase i)), r i z = 1)
    (hedge : ∀ i, (A (C.prev i)).map (C.edge i) = A i) (k : ℕ) :
    TwoRoots.rootsCard (S →* C.Centers) k ≤ TwoRoots.rootsCard C.Centers k := by
  classical
  let K (i : ι) := centralizer (A i : Set (C.Phase i))
  let χ (i : ι) := (e i).symm.toMonoidHom.comp (r i)
  have hχ (i : ι) (z : center (C.Phase i)) : χ i (z : C.Phase i) = 1 := by
    change (e i).symm (r i z) = 1
    rw [hz, map_one]
  let sh (i : ι) := CentralCharacters.shearHom (center (C.Phase i)).subtype (χ i)
    (fun z => z.property) (hχ i)
  let d (i : ι) := (C.mark i).symm.toMonoidHom.comp
    ((sh (C.prev i)).comp (C.characterAt S i))
  have hd (i : ι) (a : S →* C.Centers) :
      C.mark i (d i a) = sh (C.prev i) (C.characterAt S i a) :=
    (C.mark i).apply_symm_apply _
  have hcomm (i : ι) (a : S →* C.Centers) (y : C.Phase (C.prev i)) :
      Commute (d i a) (C.edge i y) := by
    apply (C.mark i).injective
    rw [map_mul, map_mul, hd, mark_edge]
    apply commutes_conj_of_central_displacement
    intro x
    change ((a (χ (C.prev i) x) i : _) : C.Phase (C.prev i)) * x * x⁻¹ ∈ _
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using! (a (χ (C.prev i) x) i).property
  have hD (i : ι) (a : S →* C.Centers) : d i a ∈ K i := by
    intro x hx
    change x ∈ A i at hx
    rw [← hedge] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact (hcomm i a y).eq.symm
  let D : (S →* C.Centers) →* (∀ i, K i) := {
    toFun := fun a i => ⟨d i a, hD i a⟩
    map_one' := funext fun i => Subtype.ext (map_one (d i))
    map_mul' := fun a b => funext fun i => Subtype.ext (map_mul (d i) a b) }
  have hF (i : ι) (y : K (C.prev i)) : C.edge i y ∈ K i := by
    intro x hx
    change x ∈ A i at hx
    rw [← hedge] at hx
    obtain ⟨z, hz', rfl⟩ := hx
    rw [← map_mul, ← map_mul, y.property z hz']
  let F : Monoid.End (∀ i, K i) := {
    toFun := fun y i => ⟨C.edge i (y (C.prev i)), hF i (y (C.prev i))⟩
    map_one' := funext fun i => Subtype.ext (map_one (C.edge i))
    map_mul' := fun x y => funext fun i => Subtype.ext (map_mul (C.edge i) _ _) }
  have hchar (i : ι) (a : S →* C.Centers) (y : K (C.prev i))
      (hy : C.edge i y = d i a) (x : S) : a x i = 1 := by
    have he : sh (C.prev i) (C.characterAt S i a) = MulAut.conj (y : C.Phase (C.prev i)) :=
      (hd i a).symm.trans ((congrArg (C.mark i) hy.symm).trans (C.mark_edge i y))
    let z := e (C.prev i) x
    have hfix : χ (C.prev i) z = x := by
      change (e (C.prev i)).symm (r (C.prev i) z) = x
      rw [hr]; exact (e (C.prev i)).symm_apply_apply x
    have hh := DFunLike.congr_fun he (z : C.Phase (C.prev i))
    change (a (χ (C.prev i) z) i : C.Phase (C.prev i)) * z =
      (y : C.Phase (C.prev i)) * z * (y : C.Phase (C.prev i))⁻¹ at hh
    rw [hfix, ← y.property z z.property, mul_assoc, mul_inv_cancel, mul_one] at hh
    exact Subtype.ext (mul_right_cancel (hh.trans (one_mul (z : C.Phase (C.prev i))).symm))
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_one _).mpr
    intro a ha
    ext x i
    have hi : d i a = 1 := congrArg (fun z : ∀ j, K j => (z i : C.Phase i)) ha
    exact congrArg Subtype.val (hchar i a 1 ((map_one (C.edge i)).trans hi.symm) x)
  let W := D.range
  letI : IsMulCommutative W := ⟨⟨by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    apply Subtype.ext
    exact ((Commute.all a b).map D).eq⟩⟩
  have hwcomm : ∀ w ∈ W, ∀ y, Commute w (F y) := by
    rintro _ ⟨a, rfl⟩ y
    exact funext fun i => Subtype.ext (hcomm i a (y (C.prev i))).eq
  have hdis : ∀ w ∈ W, w ∈ F.range → w = 1 := by
    rintro _ ⟨a, rfl⟩ ⟨y, hy⟩
    have ha : a = 1 := by
      ext x i
      have he := congrArg (fun z : ∀ j, K j => (z i : C.Phase i)) hy
      exact congrArg Subtype.val (hchar i a (y (C.prev i)) he x)
    rw [ha, map_one]
  let j : F.ker →* C.Centers := {
    toFun := fun x i => ⟨(x.val (C.prev i) : C.Phase (C.prev i)),
      (C.edge_eq_one_iff i _).mp (congrArg (fun z : ∀ l, K l => (z i : C.Phase i)) x.property)⟩
    map_one' := rfl
    map_mul' _ _ := rfl }
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    funext i
    obtain ⟨l, rfl⟩ := C.prev.surjective i
    exact Subtype.ext (congrArg (fun z : C.Centers => (z l : C.Phase (C.prev l))) h)
  have hb := PeriodicAutomorphismSequences.forward_image_torsion_bound F W hwcomm hdis j hj k
  rwa [← TwoRoots.rootsCard_congr k (MonoidHom.ofInjective hinj)] at hb

def stablePhase (i : ι) : Subgroup (C.Phase i) := (eventualImage C.fold).map (C.eval i)

theorem exists_coordinate_retract_power [Finite ι] :
    ∃ n : ℕ, 0 < n ∧ C.fold ^ (n+n) = C.fold ^ n ∧
      ∀ i, (C.prev^[n]) i = i := by
  classical
  letI : Finite (Monoid.End ((i : ι) → C.Phase i)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  obtain ⟨n, hn, h⟩ := PeriodicAutomorphismSequences.exists_positive_idempotent_power (C.fold, C.prev)
  have hf : C.fold ^ (n+n) = C.fold ^ n := by simpa using! congrArg Prod.fst h
  have hs : C.prev ^ (n+n) = C.prev ^ n := by simpa using! congrArg Prod.snd h
  rw [pow_add] at hs
  have he : C.prev ^ n = 1 := mul_right_cancel (hs.trans (one_mul _).symm)
  exact ⟨n, hn, hf, fun i => DFunLike.congr_fun he i⟩

theorem fold_pow_depends (n : ℕ) (i : ι) (x y : ∀ j, C.Phase j)
    (h : x ((C.prev^[n]) i) = y ((C.prev^[n]) i)) :
    (C.fold ^ n) x i = (C.fold ^ n) y i := by
  induction n generalizing i with
  | zero => exact h
  | succ n ih =>
    rw [pow_succ']
    exact congrArg (C.edge i) (ih (C.prev i) h)

theorem stablePhase_map_edge [Finite ι] (i : ι) :
    (C.stablePhase (C.prev i)).map (C.edge i) = C.stablePhase i := by
  obtain ⟨n, hn, hid, _⟩ := C.exists_coordinate_retract_power
  simp only [stablePhase, eventualImage_eq C.fold n hn hid]
  ext x
  constructor
  · rintro ⟨z, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨C.fold v, PeriodicAutomorphismSequences.StableImage.image_invariant C.fold n hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw⟩ := PeriodicAutomorphismSequences.StableImage.imageEnd_surjective C.fold n hn hid ⟨v, hv⟩
    refine ⟨C.eval (C.prev i) w, ⟨w, w.property, rfl⟩, ?_⟩
    exact congrArg (fun z : PeriodicAutomorphismSequences.StableImage.image C.fold n => (z.val i)) hw

theorem nonempty_stablePhase_equiv [Finite ι] (i j : ι) :
    Nonempty (C.stablePhase i ≃* C.stablePhase j) := by
  classical
  let A := C.stablePhase
  have hf (l : ι) (x : A (C.prev l)) : C.edge l x ∈ A l := by
    change _ ∈ C.stablePhase l
    rw [← C.stablePhase_map_edge l]
    exact ⟨x, x.property, rfl⟩
  let f (l : ι) : A (C.prev l) →* A l :=
    ((C.edge l).comp (A (C.prev l)).subtype).codRestrict (A l) (hf l)
  have hsur (l : ι) : Function.Surjective (f l) := by
    intro x
    have hx := x.property
    change _ ∈ C.stablePhase l at hx
    rw [← C.stablePhase_map_edge l] at hx
    obtain ⟨y, hy, he⟩ := hx
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  have chains (l : ι) (n : ℕ) :
      ∃ g : A ((C.prev^[n]) l) →* A l, Function.Surjective g := by
    induction n generalizing l with
    | zero => exact ⟨MonoidHom.id _, Function.surjective_id⟩
    | succ n ih =>
      obtain ⟨g, hg⟩ := ih (C.prev l)
      exact ⟨(f l).comp g, (hsur l).comp hg⟩
  have between (a b : ι) : ∃ g : A a →* A b, Function.Surjective g := by
    obtain ⟨n, hn⟩ := C.orbit b a
    rw [← hn]
    exact chains b n
  obtain ⟨g, hg⟩ := between i j
  obtain ⟨t, ht⟩ := between j i
  have hcard := le_antisymm (Nat.card_le_card_of_surjective t ht)
    (Nat.card_le_card_of_surjective g hg)
  exact ⟨MulEquiv.ofBijective g ((Nat.bijective_iff_surjective_and_card g).mpr ⟨hg, hcard⟩)⟩

theorem exists_stablePhase_retract [Finite ι] (i : ι) :
    ∃ r : C.Phase i →* C.stablePhase i, (∀ a : C.stablePhase i, r a = a) ∧
      (∀ z : center (C.Phase i), r z = 1) := by
  classical
  obtain ⟨n, hn, hid, hperm⟩ := C.exists_coordinate_retract_power
  let single := MonoidHom.mulSingle C.Phase i
  let f := (C.eval i).comp ((C.fold ^ n).comp single)
  have hf (x : C.Phase i) : f x ∈ C.stablePhase i := by
    refine ⟨(C.fold ^ n) (single x), ?_, rfl⟩
    rw [eventualImage_eq C.fold n hn hid]
    exact ⟨single x, rfl⟩
  refine ⟨f.codRestrict (C.stablePhase i) hf, ?_, ?_⟩
  · rintro ⟨a, v, hv, rfl⟩
    rw [eventualImage_eq C.fold n hn hid] at hv
    apply Subtype.ext
    change (C.fold ^ n) (single (v i)) i = v i
    have he : (C.fold ^ n) v = v := PeriodicAutomorphismSequences.StableImage.retract_fixes C.fold n hid hv
    have hloc : (C.fold ^ n) (single (v i)) i = (C.fold ^ n) v i := by
      apply C.fold_pow_depends
      rw [hperm]
      exact Pi.mulSingle_eq_same i (v i)
    simpa only [he] using! hloc
  · intro z
    have hcen (l : ι) : single (z : C.Phase i) l ∈ center (C.Phase l) := by
      by_cases h : l = i
      · subst l; simp [single]
      · rw [show single (z : C.Phase i) l = 1 from Pi.mulSingle_eq_of_ne h _]
        exact (center (C.Phase l)).one_mem
    have hk : single (z : C.Phase i) ∈ C.fold.ker := by
      exact funext fun l => (C.edge_eq_one_iff l _).mpr (hcen (C.prev l))
    apply Subtype.ext
    exact congrFun (PeriodicAutomorphismSequences.StableImage.ker_le_power_ker C.fold n hn hk) i

private theorem centers_roots_pos [Finite ι] (p : ℕ) [Fact p.Prime]
    (hG : ∀ i, IsPGroup p (C.Phase i)) (i : ι) [Nontrivial (C.Phase i)] :
    1 < TwoRoots.rootsCard C.Centers p := by
  classical
  obtain ⟨l, rfl⟩ := C.prev.surjective i
  letI := (hG (C.prev l)).center_nontrivial
  let s := MonoidHom.mulSingle (fun j => center (C.Phase (C.prev j))) l
  have hs : Function.Injective s := by
    intro a b he
    simpa [s] using! congrFun he l
  have hpos : 1 < TwoRoots.rootsCard (center (C.Phase (C.prev l))) p :=
    TwoRoots.card_gt_one_of_nontrivial_pgroup ((hG (C.prev l)).to_subgroup _)
  apply lt_of_lt_of_le hpos
  exact Nat.card_le_card_of_injective _ (TwoRoots.Roots.map_injective s hs)

theorem isCyclic_stablePhase [Finite ι] (p : ℕ) [Fact p.Prime]
    (hG : ∀ i, IsPGroup p (C.Phase i)) (i : ι) :
    IsCyclic ((eventualImage C.fold).map (C.eval i)) := by
  classical
  change IsCyclic (C.stablePhase i)
  rcases subsingleton_or_nontrivial (C.Phase i) with h | h
  · infer_instance
  choose r hr hz using C.exists_stablePhase_retract
  let e (j : ι) := (C.nonempty_stablePhase_equiv i j).some
  apply PeriodicAutomorphismSequences.Elementary.isCyclic_of_modP_finrank_le_one p ((hG i).to_subgroup _)
  apply PeriodicAutomorphismSequences.Elementary.finrank_le_one_of_torsion_bound p (C := C.Centers)
  · exact C.character_bound_of_phase_retracts C.stablePhase e r hr hz C.stablePhase_map_edge p
  · exact C.centers_roots_pos p hG i

end MannPeriodic.Cycle

namespace MannPeriodic.Cycle
open Subgroup MannOdd
universe u v w
variable {ι : Type u} (C : Cycle.{u,v} ι)

theorem stablePhase_surjects_of_injective_arrows [Finite ι]
    {Y : ι → Type w} [∀ i, Group (Y i)] [∀ i, Finite (Y i)]
    (q : ∀ i, C.Phase i →* Y i) (hq : ∀ i, Function.Surjective (q i))
    (f : ∀ i, Y (C.prev i) →* Y i) (hf : ∀ i, Function.Injective (f i))
    (hcomm : ∀ i x, q i (C.edge i x) = f i (q (C.prev i) x)) (i : ι) :
    Function.Surjective ((q i).comp (C.stablePhase i).subtype) := by
  classical
  let F : Monoid.End ((j : ι) → Y j) := {
    toFun := fun x j => f j (x (C.prev j))
    map_one' := funext fun j => map_one (f j)
    map_mul' := fun x y => funext fun j => map_mul (f j) _ _ }
  have hFi : Function.Injective F := by
    intro x y hxy
    funext j
    obtain ⟨l, rfl⟩ := C.prev.surjective j
    exact hf l (congrFun hxy l)
  have hFs : Function.Surjective F := Finite.injective_iff_surjective.mp hFi
  let Q (x : ∀ j, C.Phase j) (j : ι) : Y j := q j (x j)
  have hpow (n : ℕ) (x : ∀ j, C.Phase j) : Q ((C.fold ^ n) x) = (F ^ n) (Q x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact (funext fun j => hcomm j (((C.fold ^ n) x) (C.prev j))).trans (congrArg F ih)
  obtain ⟨n, hn, hid, _⟩ := C.exists_coordinate_retract_power
  intro a
  let b : ∀ j, Y j := Pi.mulSingle i a
  obtain ⟨t, ht⟩ := hFs.iterate n b
  choose x hx using fun j => hq j (t j)
  have he : Q x = t := funext hx
  have hval : Q ((C.fold ^ n) x) = b := (hpow n x).trans ((congrArg (F ^ n) he).trans ht)
  refine ⟨⟨(C.fold ^ n) x i, (C.fold ^ n) x, ?_, rfl⟩, ?_⟩
  · rw [eventualImage_eq C.fold n hn hid]
    exact ⟨x, rfl⟩
  · exact (congrFun hval i).trans (Pi.mulSingle_eq_same i a)

theorem isCyclic_quotient_of_comap [Finite ι] (p : ℕ) [Fact p.Prime]
    (hG : ∀ i, IsPGroup p (C.Phase i))
    (N : ∀ i, Subgroup (C.Phase i)) [∀ i, (N i).Normal]
    (hpre : ∀ i, (N i).comap (C.edge i) = N (C.prev i)) (i : ι) :
    IsCyclic (C.Phase i ⧸ N i) := by
  let q (j : ι) := QuotientGroup.mk' (N j)
  let f (j : ι) := QuotientGroup.map (N (C.prev j)) (N j) (C.edge j) (hpre j).ge
  have hf (j : ι) : Function.Injective (f j) := by
    apply (injective_iff_map_eq_one _).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (N (C.prev j)) y
    have hx : x ∈ (N j).comap (C.edge j) := (QuotientGroup.eq_one_iff (N := N j) (C.edge j x)).mp hy
    exact (QuotientGroup.eq_one_iff x).mpr ((hpre j) ▸ hx)
  letI : IsCyclic (C.stablePhase i) := C.isCyclic_stablePhase p hG i
  apply isCyclic_of_surjective ((q i).comp (C.stablePhase i).subtype)
  exact C.stablePhase_surjects_of_injective_arrows q (fun j => QuotientGroup.mk'_surjective (N j))
    f hf (fun _ _ => rfl) i

end MannPeriodic.Cycle

namespace MannPeriodic.Cycle
open MannOdd MannOdd.Transport Subgroup
universe u v
variable {ι : Type u} (C : Cycle.{u,v} ι)

private def tail (E : ∀ i, Subgroup (C.Phase i)) :
    ℕ → ∀ i, Subgroup (C.Phase i)
  | 0, i => E i
  | n + 1, i => (tail E n (C.prev i)).map (C.edge i)

private theorem tail_le_range (E : ∀ i, Subgroup (C.Phase i)) (n : ℕ) (i : ι) :
    C.tail E n i ≤ ((C.fold ^ n).range).map (C.eval i) := by
  classical
  induction n generalizing i with
  | zero =>
    intro x _
    let w := Function.update (1 : ∀ j, C.Phase j) i x
    refine ⟨w, ⟨w, rfl⟩, ?_⟩
    exact Function.update_self i x _
  | succ n ih =>
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨w, rfl⟩, he⟩ := ih (C.prev i) hx
    refine ⟨_, ⟨w, rfl⟩, ?_⟩
    rw [pow_succ']
    exact congrArg (C.edge i) he

private theorem tail_killed {p : ℕ} (E : ∀ i, Subgroup (C.Phase i))
    (h : ∀ i, KilledBy p (E i)) (n : ℕ) (i : ι) : KilledBy p (C.tail E n i) := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih => exact killedBy_map (ih _) _

private abbrev Fam (p : ℕ) (i : ι) := MaximumElementaryAt p (C.Phase i)

private def shift {p : ℕ} (σ : ∀ i, C.Fam p (C.prev i) → C.Fam p i)
    (E : ∀ i, C.Fam p i) (i : ι) : C.Fam p i := σ i (E (C.prev i))

private theorem shift_injective {p : ℕ} (σ : ∀ i, C.Fam p (C.prev i) → C.Fam p i)
    (hσ : ∀ i, Function.Injective (σ i)) : Function.Injective (C.shift σ) := by
  intro E F he
  funext j
  obtain ⟨i, rfl⟩ := C.prev.surjective j
  exact hσ i (congrFun he i)

private theorem shift_formula {p : ℕ} (D : ∀ i, Subgroup (C.Phase i))
    (σ : ∀ i, C.Fam p (C.prev i) → C.Fam p i)
    (step : ∀ i E, (σ i E).val = D i ⊔ E.val.map (C.edge i)) (n : ℕ) :
    ∃ B : ∀ i, Subgroup (C.Phase i), ∀ (E : ∀ i, C.Fam p i) (i : ι),
      ((C.shift σ)^[n] E i).val = B i ⊔ C.tail (fun j => (E j).val) n i := by
  induction n with
  | zero => exact ⟨fun _ => ⊥, fun E i => (bot_sup_eq (E i).val).symm⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨fun i => D i ⊔ (B (C.prev i)).map (C.edge i), fun E i => ?_⟩
    rw [Function.iterate_succ_apply']
    change (σ i _).val = _
    rw [step, hB, Subgroup.map_sup]
    exact (sup_assoc _ _ _).symm

theorem subsingleton_maxima_of_injections [Finite ι] {p : ℕ} (hp : p.Prime)
    (hcyc : ∀ i, IsCyclic ((eventualImage C.fold).map (C.eval i)))
    (D : ∀ i, Subgroup (C.Phase i))
    (σ : ∀ i, MaximumElementaryAt p (C.Phase (C.prev i)) → MaximumElementaryAt p (C.Phase i))
    (hσ : ∀ i, Function.Injective (σ i))
    (step : ∀ i E, (σ i E).val = D i ⊔ E.val.map (C.edge i)) :
    ∀ i, Subsingleton (MaximumElementaryAt p (C.Phase i)) := by
  classical
  letI : Finite (Monoid.End (∀ i, C.Phase i)) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  obtain ⟨n, hn, hid⟩ := PeriodicAutomorphismSequences.exists_positive_idempotent_power C.fold
  obtain ⟨B, hB⟩ := C.shift_formula D σ step n
  have family_eq (E F : ∀ i, C.Fam p i) : E = F := by
    apply ((C.shift_injective σ hσ).iterate n)
    funext i
    haveI := hcyc i
    let T (K : ∀ i, C.Fam p i) := C.tail (fun j => (K j).val) n i
    have hT (K : ∀ i, C.Fam p i) : T K ≤ (eventualImage C.fold).map (C.eval i) := by
      rw [eventualImage_eq C.fold n hn hid]
      exact C.tail_le_range _ _ _
    have ht (K : ∀ i, C.Fam p i) : KilledBy p (T K) :=
      C.tail_killed _ (fun j => (K j).property.1.1) n i
    have reflect (X Y : ∀ i, C.Fam p i) (hxy : T X ≤ T Y) :
        ((C.shift σ)^[n] X) i = ((C.shift σ)^[n] Y) i := by
      apply Subtype.ext
      apply Subgroup.eq_of_le_of_card_ge
      · rw [hB X i, hB Y i]
        exact sup_le_sup_left hxy _
      · exact (((C.shift σ)^[n] X) i).property.2 _ (((C.shift σ)^[n] Y) i).property.1
    rcases comparable_in_cyclic hp _ _ _ (hT E) (hT F) (ht E) (ht F) with h | h
    · exact reflect E F h
    · exact (reflect F E h).symm
  intro i
  refine ⟨fun E F => ?_⟩
  let base : ∀ j, C.Fam p j := fun j => ⟨_, (MannOdd.Thompson.maximum_nonempty (G := C.Phase j) p).choose_spec⟩
  have h := congrFun (family_eq (Function.update base i E) (Function.update base i F)) i
  simpa using! h

end MannPeriodic.Cycle

namespace MannPeriodic.UniqueStep
open Subgroup MannOdd.Transport
variable {p : ℕ} [Fact p.Prime] {P K : Type} [Group P] [Finite P] [Nontrivial P]
  [Group K] [Nontrivial K]

omit [Fact p.Prime] [Finite P] [Nontrivial P] [Nontrivial K] in
private theorem unique_map (e : K ≃* MulAut P) (hu : Subsingleton (MaximumElementaryAt p K)) :
    Subsingleton (MaximumElementaryAt p (MulAut P)) := by
  refine ⟨fun ⟨E,hE⟩ ⟨F,hF⟩ => Subtype.ext ?_⟩
  have h := congrArg Subtype.val (hu.elim
    (⟨_, maximum_map e.symm hE⟩ : MaximumElementaryAt p K) ⟨_, maximum_map e.symm hF⟩)
  have idcomp : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id _ := MonoidHom.ext e.apply_symm_apply
  simpa only [Subgroup.map_map, idcomp, Subgroup.map_id] using
    congrArg (fun H : Subgroup K => H.map e.toMonoidHom) h

theorem marked_preimage (e : K ≃* MulAut P) (hodd : 2 < p) (hP : IsPGroup p P)
    (hK : IsPGroup p K) (hAutK : IsPGroup p (MulAut K))
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt p P)
    (huW : Subsingleton (MaximumElementaryAt p P))
    (V : Subgroup K) [V.Normal] (hV : V ∈ MaximumElementaryAt p K)
    (huV : Subsingleton (MaximumElementaryAt p K)) (heq : Nat.card W = Nat.card V)
    (hcapV : ActorBound p V) :
    V.comap (e.symm.toMonoidHom.comp MulAut.conj) = W ∧ ¬IsCyclic (P ⧸ W) := by
  letI : Nontrivial (MulAut P) := e.injective.nontrivial
  let T := V.map e.toMonoidHom
  letI : T.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  let f := MulAut.congr e
  have hc : Nat.card V = Nat.card T := Nat.card_congr (e.subgroupMap V).toEquiv
  have cap (E : Subgroup (MulAut (MulAut P))) (hE : IsElementaryAt p E) : Nat.card E ≤ Nat.card T :=
    (Nat.card_congr (f.symm.subgroupMap E).toEquiv).le.trans
      ((hcapV _ (elementary_map f.symm.toMonoidHom hE)).trans hc.le)
  obtain ⟨hpre,hcyc⟩ := inner_preimage hodd hP (hK.of_equiv e) (hAutK.of_equiv f)
    W hW huW T (maximum_map e hV) (unique_map e huV) (heq.trans hc) cap
  exact ⟨by simpa only [T, Subgroup.map_equiv_eq_comap_symm', Subgroup.comap_comap] using! hpre, hcyc⟩

end MannPeriodic.UniqueStep
namespace MannPeriodic.Cycle
open Subgroup MannOdd.Transport UniqueStep

theorem unique_preimage {ι : Type*} (C : Cycle.{_,0} ι) {p : ℕ} [Fact p.Prime]
    [∀ i, Nontrivial (C.Phase i)] (hodd : 2 < p) (hG : ∀ i, IsPGroup p (C.Phase i))
    (W : ∀ i, Subgroup (C.Phase i)) [∀ i, (W i).Normal]
    (hW : ∀ i, W i ∈ MaximumElementaryAt p (C.Phase i))
    (hu : ∀ i, Subsingleton (MaximumElementaryAt p (C.Phase i)))
    (heq : ∀ i, Nat.card (W (C.prev i)) = Nat.card (W i))
    (hcap : ∀ i, ActorBound p (W i)) (i : ι) :
    (W i).comap (C.edge i) = W (C.prev i) ∧ ¬IsCyclic (C.Phase (C.prev i) ⧸ W (C.prev i)) := by
  have hA (j : ι) : IsPGroup p (MulAut (C.Phase j)) := by
    obtain ⟨k,rfl⟩ := C.prev.surjective j
    exact (hG k).of_equiv (C.mark k)
  exact marked_preimage (C.mark i) hodd (hG _) (hG i) (hA i) _ (hW _) (hu _) _ (hW i)
    (hu i) (heq i) (hcap i)

end MannPeriodic.Cycle

namespace MannPeriodic.Cycle
open MannOdd MannOdd.Transport Subgroup
variable {ι : Type*} [Finite ι] (C : Cycle.{_,0} ι) {p : ℕ} [Fact p.Prime]

omit [Finite ι] [Fact p.Prime] in
private theorem transport_to_phase (i : ι) (t : FrattiniTransfer p (C.Phase (C.prev i))) :
    ∃ D : Subgroup (C.Phase i),
      ∃ σ : MaximumElementaryAt p (C.Phase (C.prev i)) → MaximumElementaryAt p (C.Phase i),
      Function.Injective σ ∧ ∀ E, (σ E).val = D ⊔ E.val.map (C.edge i) := by
  obtain ⟨D, σ, hσ, law⟩ := t
  let e := (C.mark i).symm
  let f (E : MaximumElementaryAt p (C.Phase (C.prev i))) : MaximumElementaryAt p (C.Phase i) :=
    ⟨(σ E).val.map e.toMonoidHom, maximum_map e (σ E).property⟩
  refine ⟨D.map e.toMonoidHom, f, ?_, ?_⟩
  · intro E F h
    apply hσ
    apply Subtype.ext
    exact Subgroup.map_injective (f := e.toMonoidHom) e.injective (congrArg Subtype.val h)
  · intro E
    change (σ E).val.map e.toMonoidHom = _
    rw [law, Subgroup.map_sup, Subgroup.map_map]
    rfl

omit [Finite ι] [Fact p.Prime] in

theorem orders_and_caps
    (h : ∀ j, maximumOrder p (C.Phase j) ≤ maximumOrder p (MulAut (C.Phase j))) :
    (∀ i j, maximumOrder p (C.Phase i) = maximumOrder p (C.Phase j)) ∧
    ∀ i, RankCap p (C.Phase i) := by
  let r (i : ι) := maximumOrder p (C.Phase i)
  have edgeLe (i : ι) : r (C.prev i) ≤ r i :=
    (h _).trans_eq (maximumOrder_congr (C.mark i)).symm
  have allLe (i j : ι) : r j ≤ r i :=
    C.all_of_predecessor_step (fun k => r k ≤ r i) (le_refl (r i))
      (fun k hk => (edgeLe k).trans hk) j
  have eqOrd (i j : ι) : r i = r j := le_antisymm (allLe j i) (allLe i j)
  refine ⟨eqOrd, ?_⟩
  intro j
  obtain ⟨i, rfl⟩ := C.prev.surjective j
  exact rankCap_iff.mpr ((maximumOrder_congr (C.mark i)).symm.trans (eqOrd i (C.prev i))).le

theorem all_unique_of_transfer (hG : ∀ i, IsPGroup p (C.Phase i))
    (transfer : ∀ i, ¬ Subsingleton (MaximumElementaryAt p (C.Phase i)) →
      FrattiniTransfer p (C.Phase i)) :
    ∀ i, Subsingleton (MaximumElementaryAt p (C.Phase i)) := by
  classical
  intro i
  by_contra hmany
  have every (j : ι) : ¬ Subsingleton (MaximumElementaryAt p (C.Phase j)) := by
    apply C.all_of_successor_step (fun k => ¬ Subsingleton (MaximumElementaryAt p (C.Phase k))) hmany _ j
    intro k hk hu
    obtain ⟨_,_,hinj,_⟩ := C.transport_to_phase k (transfer _ hk)
    letI := hu
    exact hk hinj.subsingleton
  choose D σ injective law using fun j : ι => C.transport_to_phase j (transfer _ (every _))
  exact hmany (C.subsingleton_maxima_of_injections (Fact.out : p.Prime)
    (C.isCyclic_stablePhase p hG) D σ injective law i)

theorem contradiction_of_local_steps [∀ j, Nontrivial (C.Phase j)]
    (hodd : 2 < p) (hG : ∀ j, IsPGroup p (C.Phase j))
    (mono : ∀ j, maximumOrder p (C.Phase j) ≤ maximumOrder p (MulAut (C.Phase j)))
    (transfer : ∀ j, RankCap p (C.Phase j) →
      ¬ Subsingleton (MaximumElementaryAt p (C.Phase j)) → FrattiniTransfer p (C.Phase j))
    (i : ι) : False := by
  obtain ⟨orders, caps⟩ := C.orders_and_caps mono
  have hu := C.all_unique_of_transfer hG fun j => transfer j (caps j)
  let W (j : ι) := (Thompson.maximum_nonempty (G := C.Phase j) p).choose
  have hW (j : ι) : W j ∈ MaximumElementaryAt p (C.Phase j) :=
    (Thompson.maximum_nonempty (G := C.Phase j) p).choose_spec
  letI hchar (j : ι) : (W j).Characteristic := UniqueMaximum.characteristic_of_unique _ (hW j) (hu j)
  have heq (j : ι) : Nat.card (W (C.prev j)) = Nat.card (W j) :=
    (maximumOrder_eq (hW _)).symm.trans ((orders _ _).trans (maximumOrder_eq (hW _)))
  have hpairs := C.unique_preimage hodd hG W hW hu heq (fun j => caps j _ (hW j))
  exact (hpairs i).2 (C.isCyclic_quotient_of_comap p hG W (fun j => (hpairs j).1) _)

end MannPeriodic.Cycle

namespace MannPeriodic.DirectFactors
open MannOdd PeriodicAutomorphismSequences.Elementary MannOdd.Transport Subgroup Module
variable {G H : Type*} [Group G] [Group H]

private theorem elementary_prod {p : ℕ} {E : Subgroup G} {F : Subgroup H}
    (hE : IsElementaryAt p E) (hF : IsElementaryAt p F) :
    IsElementaryAt p (E.prod F) :=
  ⟨fun x hx => Prod.ext (hE.1 x.1 hx.1) (hF.1 x.2 hx.2),
    fun x hx y hy => Prod.ext (hE.2 x.1 hx.1 y.1 hy.1) (hF.2 x.2 hx.2 y.2 hy.2)⟩

private theorem prod_card [Finite G] [Finite H] (E : Subgroup G) (F : Subgroup H) :
    Nat.card (E.prod F) = Nat.card E * Nat.card F :=
  (Nat.card_congr (E.prodEquiv F).toEquiv).trans (Nat.card_prod _ _)

theorem maximumOrder_prod [Finite G] [Finite H] (p : ℕ) :
    maximumOrder p (G × H) = maximumOrder p G * maximumOrder p H := by
  classical
  obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := G) p
  obtain ⟨F,hF⟩ := Thompson.maximum_nonempty (G := H) p
  obtain ⟨K,hK⟩ := Thompson.maximum_nonempty (G := G × H) p
  rw [maximumOrder_eq hK, maximumOrder_eq hE, maximumOrder_eq hF]
  apply le_antisymm
  · let S := K.map (MonoidHom.fst G H)
    let T := K.map (MonoidHom.snd G H)
    have hst : K ≤ S.prod T := fun x hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
    have h := Subgroup.card_le_of_le hst
    rw [prod_card] at h
    exact h.trans (Nat.mul_le_mul (hE.2 S (elementary_map _ hK.1))
      (hF.2 T (elementary_map _ hK.1)))
  · simpa only [← prod_card] using! hK.2 _ (elementary_prod hE.1 hF.1)

variable {p : ℕ} [Fact p.Prime]
variable (T : Type*) [AddCommGroup T] [Module (ZMod p) T]

private abbrev Head (p : ℕ) (G : Type*) [Group G] := Additive (modPAbelianization p G)

private abbrev HeadMaps (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] (T : Type*)
    [AddCommGroup T] [Module (ZMod p) T] := Multiplicative (Head p G →ₗ[ZMod p] T)

variable (A : Subgroup (MulAut G))
variable (hfix : ∀ a ∈ A, ∀ x : G, modPProjection p G (a x) = modPProjection p G x)

private def coeff (ell : HeadMaps p G T) (g : G) : Multiplicative T :=
  Multiplicative.ofAdd (ell.toAdd (Additive.ofMul (modPProjection p G g)))

private theorem coeff_mul (ell : HeadMaps p G T) (g h : G) :
    coeff T ell (g*h) = coeff T ell g * coeff T ell h := by
  change ell.toAdd (Additive.ofMul (modPProjection p G (g*h))) = _
  rw [map_mul]
  exact ell.toAdd.map_add _ _

private def triangularAut (a : A) (ell : HeadMaps p G T) : MulAut (G × Multiplicative T) where
  toFun x := (a.1 x.1, coeff T ell x.1 * x.2)
  invFun x := (a.1.symm x.1, (coeff T ell (a.1.symm x.1))⁻¹ * x.2)
  left_inv x := Prod.ext (a.1.symm_apply_apply _) (by simp)
  right_inv x := Prod.ext (a.1.apply_symm_apply _) (by simp)
  map_mul' x y := Prod.ext (a.1.map_mul x.1 y.1) (by
    change coeff T ell (x.1 * y.1) * (x.2 * y.2) =
      (coeff T ell x.1 * x.2) * (coeff T ell y.1 * y.2)
    rw [coeff_mul]
    ac_rfl)

def shearProduct (hfix : ∀ a ∈ A, ∀ x : G, modPProjection p G (a x) = modPProjection p G x) :
    A × HeadMaps p G T →* MulAut (G × Multiplicative T) where
  toFun al := triangularAut T A al.1 al.2
  map_one' := by
    ext x
    · rfl
    · change (0 : Head p G →ₗ[ZMod p] T) (Additive.ofMul (modPProjection p G x.1)) +
        x.2.toAdd = x.2.toAdd
      simp
  map_mul' := by
    rintro ⟨a,l⟩ ⟨b,m⟩
    apply MulEquiv.ext
    intro x
    apply Prod.ext
    · rfl
    · change (l.toAdd _ + m.toAdd _) + x.2.toAdd =
        l.toAdd (Additive.ofMul (modPProjection p G (b.val x.1))) + (m.toAdd _ + x.2.toAdd)
      rw [hfix b.val b.property x.1, add_assoc]

theorem shearProduct_injective : Function.Injective (shearProduct T A hfix) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨a,l⟩ h
  apply Prod.ext
  · apply Subtype.ext
    apply MulEquiv.ext
    intro g
    exact congrArg (fun f : MulAut (G × Multiplicative T) => (f (g, 1)).1) h
  · apply Multiplicative.toAdd.injective
    apply LinearMap.ext
    intro v
    obtain ⟨g,hg⟩ := modPProjection_surjective p G v.toMul
    have hh := congrArg (fun f : MulAut (G × Multiplicative T) => (f (g, 1)).2.toAdd) h
    change l.toAdd (Additive.ofMul (modPProjection p G g)) + 0 = 0 at hh
    rw [hg, add_zero] at hh
    exact hh

theorem shearImage_elementary (hA : IsElementaryAt p A) :
    IsElementaryAt p (shearProduct T A hfix).range := by
  let f := shearProduct T A hfix
  let X := HeadMaps p G T
  have htop : IsElementaryAt p (⊤ : Subgroup (A × X)) := by
    refine ⟨fun x _ => Prod.ext (Subtype.ext (hA.1 _ x.1.property)) ?_,
      fun x _ y _ => Prod.ext (Subtype.ext (hA.2 _ x.1.property _ y.1.property)) (mul_comm _ _)⟩
    exact ZModModule.char_nsmul_eq_zero p x.2.toAdd
  simpa only [← MonoidHom.range_eq_map] using! elementary_map f htop

theorem shearImage_card [Finite G] [Finite T] :
    Nat.card (shearProduct T A hfix).range =
      Nat.card A * Nat.card T ^ finrank (ZMod p) (Head p G) := by
  let f := shearProduct T A hfix
  have hf := shearProduct_injective T A hfix
  let X := HeadMaps p G T
  have hcard : Nat.card f.range = Nat.card A * Nat.card X := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, Nat.card_prod]
  have hm : Nat.card X = Nat.card T ^ finrank (ZMod p) (Head p G) := by
    change Nat.card (Head p G →ₗ[ZMod p] T) = _
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := Head p G →ₗ[ZMod p] T),
      Module.finrank_linearMap, Module.natCard_eq_pow_finrank (K := ZMod p) (V := T),
      ← pow_mul, Nat.mul_comm]
  exact hcard.trans (congrArg (Nat.card A * ·) hm)

include hfix in

theorem shear_rank_lower [Finite G] [Finite T] (hA : IsElementaryAt p A) :
    Nat.card A * Nat.card T ^ finrank (ZMod p) (Head p G) ≤
      maximumOrder p (MulAut (G × Multiplicative T)) := by
  rw [← shearImage_card T A hfix]
  exact elementary_card_le (shearImage_elementary T A hfix hA)

theorem maximumOrder_vector (r : ℕ) (W : Type*) [AddCommGroup W] [Module (ZMod r) W] [Finite W] :
    maximumOrder r (Multiplicative W) = Nat.card W := by
  have hel : IsElementaryAt r (⊤ : Subgroup (Multiplicative W)) :=
    ⟨fun x _ => ZModModule.char_nsmul_eq_zero r x.toAdd,
      fun x _ y _ => mul_comm x y⟩
  have he : (⊤ : Subgroup (Multiplicative W)) ∈ MaximumElementaryAt r (Multiplicative W) :=
    ⟨hel, fun _ _ => Subgroup.card_le_of_le le_top⟩
  exact (maximumOrder_eq he).trans (Nat.card_congr Subgroup.topEquiv.toEquiv)

theorem kernel_rank_lower {G₀ : Type} [Group G₀] [Finite G₀] [Finite T] :
    maximumOrder p (TwoRankGeometry.headSocleKernel p G₀) *
      Nat.card T ^ finrank (ZMod p) (Additive (modPAbelianization p G₀)) ≤
      maximumOrder p (MulAut (G₀ × Multiplicative T)) := by
  let K := TwoRankGeometry.headSocleKernel p G₀
  obtain ⟨B,hB⟩ := Thompson.maximum_nonempty (G := K) p
  let A := B.map K.subtype
  have hfixA : ∀ a ∈ A, ∀ x, modPProjection p G₀ (a x) = modPProjection p G₀ x := by
    rintro _ ⟨b, _, rfl⟩
    exact b.property.2
  have hc : Nat.card A = Nat.card B := Nat.card_congr
    (B.equivMapOfInjective K.subtype Subtype.val_injective).symm.toEquiv
  change maximumOrder p K * _ ≤ _
  rw [maximumOrder_eq hB]
  simpa only [hc] using
    shear_rank_lower T A hfixA (elementary_map K.subtype hB.1)

theorem elementary_factor_growth {G₀ : Type} [Group G₀] [Finite G₀]
    (hG : IsPGroup p G₀) (hnc : ¬ IsCyclic G₀) [Finite T]
    (hr : maximumOrder p G₀ ≤ maximumOrder p (TwoRankGeometry.headSocleKernel p G₀)) :
    maximumOrder p (G₀ × Multiplicative T) * Nat.card T ≤
      maximumOrder p (MulAut (G₀ × Multiplicative T)) := by
  have hd : 2 ≤ finrank (ZMod p) (Additive (modPAbelianization p G₀)) := by
    by_contra! hd
    exact hnc (isCyclic_of_modP_finrank_le_one p hG (by omega))
  rw [maximumOrder_prod, maximumOrder_vector, Nat.mul_assoc, ← sq]
  exact (Nat.mul_le_mul hr (Nat.pow_le_pow_right Nat.card_pos hd)).trans (kernel_rank_lower T)

theorem elementary_factor_strict {G₀ : Type} [Group G₀] [Finite G₀]
    (hG : IsPGroup p G₀) (hnc : ¬ IsCyclic G₀) [Finite T] [Nontrivial T]
    (hr : maximumOrder p G₀ ≤ maximumOrder p (TwoRankGeometry.headSocleKernel p G₀)) :
    maximumOrder p (G₀ × Multiplicative T) < maximumOrder p (MulAut (G₀ × Multiplicative T)) := by
  have hpos : 0 < maximumOrder p (G₀ × Multiplicative T) := by
    obtain ⟨M,hM⟩ := Thompson.maximum_nonempty (G := G₀ × Multiplicative T) p
    rw [maximumOrder_eq hM]
    exact Nat.card_pos
  exact (lt_mul_of_one_lt_right hpos Finite.one_lt_card).trans_le
    (elementary_factor_growth T hG hnc hr)

private theorem bot_of_commutes {B : Type*} [Group B] (hc : ∀ x y : B, x*y=y*x) :
    commutator B = ⊥ :=
  Subgroup.commutator_eq_bot_iff_le_centralizer.mpr fun x _ =>
    mem_centralizer_iff.mpr fun b _ => hc b x

private theorem commutes_of_bot {B : Type*} [Group B] (h : commutator B = ⊥) (x y : B) :
    x*y=y*x :=
  commutatorElement_eq_one_iff_mul_comm.mp
    (show ⁅x,y⁆ ∈ (⊥ : Subgroup B) from h ▸ commutator_mem_commutator (mem_top x) (mem_top y))

omit [Fact p.Prime] in
theorem split_base_nonabelian {P : Type} [Group P] (S : ElementarySplit p P)
    (hna : commutator P ≠ ⊥) : commutator S.base ≠ ⊥ := by
  intro hc
  apply hna
  apply bot_of_commutes
  intro x y
  obtain ⟨b,rfl⟩ := S.equivalence.surjective x
  obtain ⟨c,rfl⟩ := S.equivalence.surjective y
  rw [← map_mul, ← map_mul]
  exact congrArg S.equivalence (Prod.ext (commutes_of_bot hc _ _) (mul_comm _ _))

theorem step_of_reduced_comparison
    (hS : ∀ (B : Type) [Group B] [Finite B], IsPGroup p B → commutator B ≠ ⊥ →
      RelativeCocycles.elementaryCenter (⊤ : Subgroup B) p ≤ frattini B →
      maximumOrder p B ≤ maximumOrder p (TwoRankGeometry.headSocleKernel p B))
    {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (hN : commutator P ≠ ⊥) :
    maximumOrder p P ≤ maximumOrder p (MulAut P) ∧
    ((¬ RelativeCocycles.elementaryCenter (⊤ : Subgroup P) p ≤ frattini P) →
      maximumOrder p P < maximumOrder p (MulAut P)) := by
  obtain ⟨S⟩ := exists_elementary_split hP
  have hb := split_base_nonabelian S hN
  have hnc : ¬ IsCyclic S.base := fun hc => by
    letI := hc
    letI := IsCyclic.commGroup (α := S.base)
    exact hb (bot_of_commutes fun x y => mul_comm x y)
  have hkernel := hS S.base S.isPGroup hb S.reduced
  have b := elementary_factor_growth S.vectors S.isPGroup hnc hkernel
  have hge : 1 ≤ Nat.card S.vectors := Nat.card_pos
  have hn := (maximumOrder_congr (p := p) S.equivalence)
  have ha := (maximumOrder_congr (p := p) (MulAut.congr S.equivalence))
  rw [← hn, ← ha]
  constructor
  · exact (Nat.le_mul_of_pos_right _ hge).trans b
  · intro h
    letI := S.nontrivial_vectors h
    exact elementary_factor_strict S.vectors S.isPGroup hnc hkernel

end MannPeriodic.DirectFactors
namespace MannPeriodic.Cycle
open MannOdd.RelativeCocycles

theorem socle_and_ranks_of_reduced_comparison {ι : Type*} (C : Cycle.{_,0} ι)
    (hS : ∀ (B : Type) [Group B] [Finite B], IsPGroup 2 B → commutator B ≠ ⊥ →
      elementaryCenter (⊤ : Subgroup B) 2 ≤ frattini B →
      maximumOrder 2 B ≤ maximumOrder 2 (TwoRankGeometry.headSocleKernel 2 B))
    {i : ι} (hi : IsPGroup 2 (C.Phase i)) (hni : Nontrivial (C.Phase i)) :
    (∀ j k, maximumOrder 2 (C.Phase j) = maximumOrder 2 (C.Phase k)) ∧
      ∀ j, elementaryCenter (⊤ : Subgroup (C.Phase j)) 2 ≤ frattini (C.Phase j) := by
  have hall := C.all_nonabelian_two_groups hi hni
  have hstep := fun j => DirectFactors.step_of_reduced_comparison hS (hall j).1 (hall j).2
  obtain ⟨eqord, cap⟩ := C.orders_and_caps (p := 2) fun j => (hstep j).1
  refine ⟨eqord, fun j => ?_⟩
  by_contra h
  exact (not_lt_of_ge (rankCap_iff.mp (cap j))) ((hstep j).2 h)

end MannPeriodic.Cycle

namespace MannPeriodic.TwoReducedRank
open MannOdd MannOdd.Transport MannOdd.RelativeCocycles MannOdd.StrictTransport Subgroup
open MannPeriodic.TwoRankGeometry MannPeriodic.TwoMultipleLift
variable {P : Type} [Group P] [Finite P]

theorem unique_inside_comparison (hP : IsPGroup 2 P) (hn : commutator P ≠ ⊥)
    (hu : Subsingleton (MaximumElementaryAt 2 P)) (hJ : Thompson.thompson 2 P ≤ frattini P) :
    maximumOrder 2 P ≤ maximumOrder 2 (headSocleKernel 2 P) := by
  obtain ⟨W,hW⟩ := Thompson.maximum_nonempty (G := P) 2
  by_cases hzero : W = ⊥
  · rw [maximumOrder_eq hW,hzero,Subgroup.card_bot]
    obtain ⟨V,hV⟩ := Thompson.maximum_nonempty (G := headSocleKernel 2 P) 2
    rw [maximumOrder_eq hV]
    exact Nat.card_pos
  haveI : W.Characteristic := UniqueMaximum.characteristic_of_unique W hW hu
  have hΦ := (Thompson.maximum_le hW).trans hJ
  have hnc : ¬ IsCyclic (P ⧸ W) := by
    intro h
    letI := Thompson.cyclic_of_frattini_quotient W hΦ h
    letI := IsCyclic.commGroup (α := P)
    exact hn (commutator_eq_bot_iff_le_centralizer.mpr fun x _ =>
      mem_centralizer_iff.mpr fun y _ => mul_comm y x)
  obtain ⟨D,hD,hd,hs⟩ := TwoNormalSecondCase.normal_Frattini_rank_witness hP W hW.1
    (elementaryCenter_le_maximum hW le_top) hΦ hzero hnc
  exact (maximumOrder_eq hW).le.trans (hs.trans (elementary_card_le_in hd hD))

private theorem comparison_of_inside_multiple (hP : IsPGroup 2 P) (hn : commutator P ≠ ⊥)
    (hs : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P)
    (hm : (¬ Subsingleton (MaximumElementaryAt 2 P)) →
      Thompson.thompson 2 P ≤ frattini P → maximumOrder 2 P ≤ maximumOrder 2 (headSocleKernel 2 P)) :
    maximumOrder 2 P ≤ maximumOrder 2 (headSocleKernel 2 P) := by
  classical
  by_cases outside : ∃ E ∈ MaximumElementaryAt 2 P, ¬ E ≤ frattini P
  · obtain ⟨E,hE,hout⟩ := outside
    obtain ⟨D,hD,hd,hsiz⟩ := outside_maximum_rank_witness hP hs E hE hout
    exact (maximumOrder_eq hE).le.trans (hsiz.trans (elementary_card_le_in hd hD))
  have hJ : Thompson.thompson 2 P ≤ frattini P :=
    sSup_le fun E hE => by_contra fun h => outside ⟨E,hE,h⟩
  by_cases hu : Subsingleton (MaximumElementaryAt 2 P)
  · exact unique_inside_comparison hP hn hu hJ
  · exact hm hu hJ

theorem reduced_nonabelian_comparison (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) (hn : commutator G ≠ ⊥)
    (hs : elementaryCenter (⊤ : Subgroup G) 2 ≤ frattini G) :
    maximumOrder 2 G ≤ maximumOrder 2 (headSocleKernel 2 G) :=
  comparison_of_inside_multiple hG hn hs (TwoMultipleRank.inside_multiple_comparison hG hn)

end MannPeriodic.TwoReducedRank
namespace MannPeriodic.Cycle
open MannOdd.RelativeCocycles MannPeriodic.TwoReducedRank

theorem two_socle_and_ranks {ι : Type*} (C : Cycle.{_,0} ι) {i : ι}
    (hi : IsPGroup 2 (C.Phase i)) (hni : Nontrivial (C.Phase i)) :
    (∀ j k, maximumOrder 2 (C.Phase j) = maximumOrder 2 (C.Phase k)) ∧
      ∀ j, elementaryCenter (⊤ : Subgroup (C.Phase j)) 2 ≤ frattini (C.Phase j) :=
  C.socle_and_ranks_of_reduced_comparison reduced_nonabelian_comparison hi hni

end MannPeriodic.Cycle

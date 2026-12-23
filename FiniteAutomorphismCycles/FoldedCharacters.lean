import FiniteAutomorphismCycles.Hypercenter

open scoped IsMulCommutative

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates

theorem exists_positive_idempotent_power {M : Type*} [Monoid M] [Finite M] (a : M) :
    ∃ n : ℕ, 0 < n ∧ a ^ (n + n) = a ^ n := by
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ n)
  have hp : ∃ m d : ℕ, 0 < d ∧ a ^ (m + d) = a ^ m := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j - i, Nat.sub_pos_of_lt h, by simpa [Nat.add_sub_of_le h.le] using! he.symm⟩
    · exact ⟨j, i - j, Nat.sub_pos_of_lt h, by simpa [Nat.add_sub_of_le h.le] using! he⟩
  obtain ⟨m, d, hd, hp⟩ := hp
  have ht : ∀ t : ℕ, a ^ (m + t * d) = a ^ m := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, ← Nat.add_assoc, pow_add, ih, ← pow_add, hp]
  let n := (m + 1) * d
  have hn : m + 1 ≤ n := Nat.le_mul_of_pos_right _ hd
  have hmn : m ≤ n := (Nat.le_succ m).trans hn
  refine ⟨n, lt_of_lt_of_le (Nat.succ_pos m) hn, ?_⟩
  calc
    a ^ (n + n) = a ^ ((m + n) + (n - m)) := by congr 1; omega
    _ = a ^ (m + n) * a ^ (n - m) := pow_add _ _ _
    _ = a ^ m * a ^ (n - m) := by rw [ht (m + 1)]
    _ = a ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]

namespace StableImage
variable {G : Type*} [Group G] (f : Monoid.End G) (n : ℕ)

def image : Subgroup G := (f ^ n).range

theorem pow_commute (x : G) : f ((f ^ n) x) = (f ^ n) (f x) :=
  congrArg (fun F : Monoid.End G => F x) (Commute.self_pow f n).eq

theorem image_invariant {x : G} (hx : x ∈ image f n) : f x ∈ image f n := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨f y, (pow_commute f n y).symm⟩

def imageEnd : Monoid.End (image f n) :=
  (f.comp (image f n).subtype).codRestrict (image f n) (fun x => image_invariant f n x.property)

theorem retract_fixes (hn : f ^ (n + n) = f ^ n) {x : G} (hx : x ∈ image f n) :
    (f ^ n) x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact congrArg (fun F : Monoid.End G => F y) ((pow_add f n n).symm.trans hn)

theorem ker_le_power_ker (hn : 0 < n) : f.ker ≤ (f ^ n).ker := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro x hx
  change (f ^ (k + 1)) x = 1
  rw [pow_succ]
  change (f ^ k) (f x) = 1
  rw [show f x = 1 from hx, map_one]

theorem imageEnd_injective (hn : 0 < n) (hidem : f ^ (n + n) = f ^ n) :
    Function.Injective (imageEnd f n) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have hf : f (x : G) = 1 := congrArg Subtype.val hx
  have hr : (f ^ n) (x : G) = 1 := ker_le_power_ker f n hn hf
  rw [retract_fixes f n hidem x.property] at hr
  exact Subtype.ext hr

theorem imageEnd_surjective [Finite G] (hn : 0 < n) (hidem : f ^ (n + n) = f ^ n) :
    Function.Surjective (imageEnd f n) :=
  Finite.injective_iff_surjective.mp (imageEnd_injective f n hn hidem)

theorem image_le_range (hn : 0 < n) : image f n ≤ f.range := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rintro x ⟨y, rfl⟩
  refine ⟨(f ^ k) y, ?_⟩
  rw [pow_succ']
  rfl

theorem centralizer_invariant [Finite G] (hn : 0 < n)
    (hidem : f ^ (n + n) = f ^ n) {x : G}
    (hx : x ∈ centralizer (image f n : Set G)) : f x ∈ centralizer (image f n : Set G) := by
  intro y hy
  obtain ⟨z, hz⟩ := imageEnd_surjective f n hn hidem ⟨y, hy⟩
  have he : f (z : G) = y := congrArg Subtype.val hz
  rw [← he, ← map_mul, ← map_mul, hx z z.property]

theorem power_centralizer_invariant [Finite G] (hn : 0 < n)
    (hidem : f ^ (n + n) = f ^ n) {x : G}
    (hx : x ∈ centralizer (image f n : Set G)) (k : ℕ) :
    (f ^ k) x ∈ centralizer (image f n : Set G) := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [pow_succ']; exact centralizer_invariant f n hn hidem ih

theorem power_kernel_le_hypercenter (hpre : (hypercenter G).comap f ≤ hypercenter G) :
    (f ^ n).ker ≤ hypercenter G := by
  induction n with
  | zero =>
    intro x hx
    change x = 1 at hx
    simp [hx]
  | succ n ih =>
    intro x hx
    apply hpre
    apply ih
    change (f ^ n) (f x) = 1
    simpa only [pow_succ] using! hx

end StableImage
end PeriodicAutomorphismSequences

namespace TwoRoots

def Roots (G : Type*) [Group G] (p : ℕ) := {x : G // x ^ p = 1}

noncomputable def rootsCard (G : Type*) [Group G] (p : ℕ) : ℕ := Nat.card (Roots G p)

instance {G : Type*} [Group G] [Finite G] (p : ℕ) : Finite (Roots G p) :=
  inferInstanceAs (Finite {x : G // x ^ p = 1})

namespace Roots
variable {G H : Type*} [Group G] [Group H] {p : ℕ}

def map (f : G →* H) (x : Roots G p) : Roots H p :=
  ⟨f x.1, by rw [← map_pow, x.2, map_one]⟩

theorem map_injective (f : G →* H) (hf : Function.Injective f) :
    Function.Injective (map (p := p) f) := fun _ _ h =>
  Subtype.ext (hf (congrArg Subtype.val h))

def equiv (f : G ≃* H) : Roots G p ≃ Roots H p where
  toFun := map f.toMonoidHom
  invFun := map f.symm.toMonoidHom
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv x := Subtype.ext (f.apply_symm_apply x.1)

end Roots

theorem rootsCard_congr {G H : Type*} [Group G] [Group H] (p : ℕ) (f : G ≃* H) :
    rootsCard G p = rootsCard H p :=
  Nat.card_congr (Roots.equiv f)

theorem rootsCard_pos (G : Type*) [Group G] [Finite G] (p : ℕ) :
    0 < rootsCard G p := by
  letI : Nonempty (Roots G p) := ⟨⟨1, one_pow p⟩⟩
  exact Nat.card_pos

theorem rootsCard_eq_one_iff {G : Type*} [Group G] [Finite G] (p : ℕ) :
    rootsCard G p = 1 ↔ ∀ x : G, x ^ p = 1 → x = 1 := by
  constructor
  · intro h x hx
    let a : Roots G p := ⟨x,hx⟩
    let b : Roots G p := ⟨1,one_pow p⟩
    haveI : Subsingleton (Roots G p) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact congrArg Subtype.val (Subsingleton.elim a b)
  · intro h
    haveI : Subsingleton (Roots G p) := ⟨fun a b => Subtype.ext ((h _ a.2).trans (h _ b.2).symm)⟩
    haveI : Nonempty (Roots G p) := ⟨⟨1,one_pow p⟩⟩
    exact Nat.card_unique

theorem rootsCard_eq_one_iff_not_dvd_card {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] :
    rootsCard G p = 1 ↔ ¬ p ∣ Nat.card G := by
  rw [rootsCard_eq_one_iff]
  constructor
  · intro h hd
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
    have hp : p ≠ 1 := (Fact.out (p := p.Prime)).ne_one
    have hxne : x ≠ 1 := fun h => hp (hx.symm.trans (h ▸ orderOf_one))
    exact hxne (h _ (hx ▸ pow_orderOf_eq_one x))
  · intro h x hx
    by_contra hne
    have ho : orderOf x = p := orderOf_eq_prime hx hne
    exact h (ho ▸ orderOf_dvd_natCard x)

theorem dvd_card_center_of_nilpotent {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (p : ℕ) [Fact p.Prime] (hpG : p ∣ Nat.card G) :
    p ∣ Nat.card (Subgroup.center G) := by
  classical
  let p' : (Nat.card G).primeFactors := ⟨p, Nat.mem_primeFactors.mpr
    ⟨Fact.out, hpG, Nat.card_pos.ne'⟩⟩
  obtain ⟨f⟩ := ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 5).mp
    (inferInstance : Group.IsNilpotent G)
  let P : Sylow (p' : ℕ) G := Classical.choice inferInstance
  letI : Nontrivial (P : Subgroup G) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr (P.ne_bot_of_dvd_card hpG)
  letI : Nontrivial (Subgroup.center (P : Subgroup G)) :=
    IsPGroup.center_nontrivial P.isPGroup
  have hpPC : p ∣ Nat.card (Subgroup.center (P : Subgroup G)) := by
    exact ((P.isPGroup.to_subgroup (Subgroup.center (P : Subgroup G))).card_eq_or_dvd).resolve_left
      Finite.one_lt_card.ne'
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' p hpPC
  let v : (∀ q : (Nat.card G).primeFactors, ∀ Q : Sylow q G, (Q : Subgroup G)) :=
    Pi.mulSingle p' (Pi.mulSingle P w.1)
  have hvc : v ∈ Subgroup.center _ := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    funext q Q
    change y q Q * v q Q = v q Q * y q Q
    by_cases hq : q = p'
    · subst q
      dsimp [v]
      rw [Pi.mulSingle_eq_same]
      by_cases hQ : Q = P
      · subst Q
        rw [Pi.mulSingle_eq_same]
        exact Subgroup.mem_center_iff.mp w.2 _
      · simp [Pi.mulSingle_eq_of_ne hQ]
    · simp [v, Pi.mulSingle_eq_of_ne hq]
  let z : Subgroup.center G := Subgroup.centerCongr f ⟨v,hvc⟩
  have hz : z ^ p = 1 := by
    rw [← map_pow]
    change (Subgroup.centerCongr f) ((⟨v,hvc⟩ : Subgroup.center _) ^ p) = 1
    rw [← map_one (Subgroup.centerCongr f)]
    apply congrArg (Subgroup.centerCongr f)
    apply Subtype.ext
    change v ^ p = 1
    unfold v
    rw [← Pi.mulSingle_pow, ← Pi.mulSingle_pow,
      (show w.1 ^ p = 1 from congrArg Subtype.val (hw ▸ pow_orderOf_eq_one w))]
    simp
  have hzne : z ≠ 1 := by
    intro h
    have hv1 : v = 1 :=
      congrArg Subtype.val ((Subgroup.centerCongr f).injective (h.trans (map_one _).symm))
    have hw1 : w = 1 := Subtype.ext (by
      have h' := congrFun (congrFun hv1 p') P
      simpa [v] using! h')
    exact (Fact.out (p := p.Prime)).ne_one
      (hw.symm.trans (by rw [hw1, orderOf_one]))
  exact (orderOf_eq_prime hz hzne) ▸ orderOf_dvd_natCard z

theorem rootsCard_le_central_quotient {B : Type*} [Group B] [Finite B]
    (p : ℕ) (C : Subgroup B) [C.Normal] (hC : C ≤ Subgroup.center B) :
    rootsCard B p ≤ rootsCard C p * rootsCard (B ⧸ C) p := by
  classical
  let f : Roots B p → Roots (B ⧸ C) p := Roots.map (QuotientGroup.mk' C)
  let Q := Set.range f
  let q : Roots B p → Q := fun x => ⟨f x, ⟨x, rfl⟩⟩
  let s : Q → Roots B p := fun y => y.2.choose
  have hs (y : Q) : f (s y) = y.1 := y.2.choose_spec
  have hdiff (x : Roots B p) : x.1 / (s (q x)).1 ∈ C := by
    apply QuotientGroup.eq_iff_div_mem.mp
    exact congrArg Subtype.val (hs (q x)).symm
  let diff (x : Roots B p) : C := ⟨x.1 / (s (q x)).1, hdiff x⟩
  have hdiff_mul (x : Roots B p) : (diff x : B) * (s (q x)).1 = x.1 := by
    exact div_mul_cancel _ _
  have hdiff_pow (x : Roots B p) : diff x ^ p = 1 := by
    apply Subtype.ext
    change (diff x : B) ^ p = 1
    have hc : Commute (diff x : B) (s (q x)).1 :=
      (Subgroup.mem_center_iff.mp (hC (hdiff x)) _).symm
    calc
      (diff x : B) ^ p = (diff x : B) ^ p * (s (q x)).1 ^ p := by
        rw [(s (q x)).2, mul_one]
      _ = ((diff x : B) * (s (q x)).1) ^ p := (hc.mul_pow p).symm
      _ = 1 := by rw [hdiff_mul, x.2]
  let enc : Roots B p → Roots C p × Roots (B ⧸ C) p :=
    fun x => (⟨diff x, hdiff_pow x⟩, f x)
  rw [rootsCard, rootsCard, rootsCard, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective enc
  intro x y h
  have hq : q x = q y := Subtype.ext (congrArg Prod.snd h)
  have hd : diff x = diff y := congrArg Subtype.val (congrArg Prod.fst h)
  apply Subtype.ext
  rw [← hdiff_mul x, ← hdiff_mul y, hq, hd]

theorem mul_rootsCard_le_semidirect {M E : Type*} [Group M] [Group E]
    [Finite M] [Finite E] (p k : ℕ) (ρ : E →* MulAut M)
    (hfixed : ∀ e : Roots E p, k ≤ Nat.card {v : M // v ^ p = 1 ∧ ρ e.1 v = v}) :
    k * rootsCard E p ≤ rootsCard (M ⋊[ρ] E) p := by
  classical
  let V (e : Roots E p) := {v : M // v ^ p = 1 ∧ ρ e.1 v = v}
  letI (e : Roots E p) : Fintype (V e) := Fintype.ofFinite (V e)
  have hex (e : Roots E p) : Nonempty (Fin k ↪ V e) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact hfixed e)
  let pick (e : Roots E p) : Fin k ↪ V e := Classical.choice (hex e)
  have hroot (e : Roots E p) (v : V e) : (⟨v.1,e.1⟩ : M ⋊[ρ] E) ^ p = 1 := by
    let v' := (SemidirectProduct.inl v.1 : M ⋊[ρ] E)
    let e' := (SemidirectProduct.inr e.1 : M ⋊[ρ] E)
    have hc : Commute v' e' := by
      show v' * e' = e' * v'
      apply SemidirectProduct.ext <;> simp [v', e', v.2.2]
    rw [SemidirectProduct.mk_eq_inl_mul_inr]
    change (v' * e') ^ p = 1
    rw [hc.mul_pow]
    simp [v', e', ← map_pow, v.2.1, e.2]
  let enc : Fin k × Roots E p → Roots (M ⋊[ρ] E) p := fun (i,e) =>
    ⟨⟨(pick e i).1,e.1⟩, hroot e (pick e i)⟩
  letI : Finite (M ⋊[ρ] E) :=
    Finite.of_injective (fun x => (x.left, x.right)) (by
      intro x y h
      exact SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  rw [rootsCard, rootsCard, ← Nat.card_eq_of_equiv_fin (Equiv.refl (Fin k)), ← Nat.card_prod]
  apply Nat.card_le_card_of_injective enc
  rintro ⟨i,e⟩ ⟨i',e'⟩ h
  have he : e = e' := Subtype.ext (congrArg (fun z => z.1.right) h)
  subst e'
  exact Prod.ext ((pick e).injective (Subtype.ext (congrArg (fun z => z.1.left) h))) rfl

theorem prime_le_card_fixed_roots {M E : Type*} [Group M] [Group E] [Finite M]
    (p : ℕ) [Fact p.Prime] (ρ : E →* MulAut M) (e : E) (v : M)
    (hv : v ^ p = 1) (hne : v ≠ 1) (hfix : ρ e v = v) :
    p ≤ Nat.card {x : M // x ^ p = 1 ∧ ρ e x = x} := by
  let enc : Fin p → {x : M // x ^ p = 1 ∧ ρ e x = x} := fun i =>
    ⟨v ^ (i : ℕ), by
      constructor
      · rw [← pow_mul, Nat.mul_comm, pow_mul, hv, one_pow]
      · rw [map_pow, hfix]⟩
  nth_rw 1 [← Nat.card_eq_of_equiv_fin (Equiv.refl (Fin p))]
  apply Nat.card_le_card_of_injective enc
  intro i j hij
  apply Fin.ext
  have ho : orderOf v = p := orderOf_eq_prime hv hne
  apply pow_injOn_Iio_orderOf (x := v)
  · simpa only [Set.mem_Iio, ho] using! i.isLt
  · simpa only [Set.mem_Iio, ho] using! j.isLt
  · exact congrArg Subtype.val hij

theorem prime_mul_rootsCard_le_semidirect {M E : Type*} [Group M] [Group E]
    [Finite M] [Finite E] (p : ℕ) [Fact p.Prime] (ρ : E →* MulAut M)
    (hfixed : ∀ e : Roots E p, ∃ v : M, v ^ p = 1 ∧ v ≠ 1 ∧ ρ e.1 v = v) :
    p * rootsCard E p ≤ rootsCard (M ⋊[ρ] E) p := by
  apply mul_rootsCard_le_semidirect p p ρ
  intro e
  obtain ⟨v,hv,hne,hfix⟩ := hfixed e
  exact prime_le_card_fixed_roots p ρ e.1 v hv hne hfix

theorem exists_nontrivial_fixed_prime_root {M E : Type*} [CommGroup M] [Group E] [Finite M]
    (p : ℕ) [Fact p.Prime] (ρ : E →* MulAut M) (e : E) (he : e ^ p = 1)
    (v : M) (hv : v ^ p = 1) (hne : v ≠ 1) :
    ∃ w : M, w ^ p = 1 ∧ w ≠ 1 ∧ ρ e w = w := by
  let T := (powMonoidHom (α := M) p).ker
  let H := Subgroup.zpowers e
  letI : MulAction H T := {
    smul := fun g x => ⟨ρ g.1 x.1, by
      change (ρ g.1 x.1) ^ p = 1
      rw [← map_pow, (show x.1 ^ p = 1 from x.2), map_one]⟩
    one_smul := fun x => Subtype.ext (by change ρ 1 x.1 = x.1; simp)
    mul_smul := fun g h x =>
      Subtype.ext (by change ρ (g.1 * h.1) x.1 = ρ g.1 (ρ h.1 x.1); simp) }
  have hH : IsPGroup p H := by
    intro g
    refine ⟨1, Subtype.ext ?_⟩
    change g.1 ^ (p ^ 1) = (1 : E)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
    rw [← hn, pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he, one_zpow]
  have hdvd : p ∣ Nat.card T := by
    let t : T := ⟨v,hv⟩
    have ht : orderOf t = p :=
      orderOf_eq_prime (Subtype.ext hv) (fun h => hne (congrArg Subtype.val h))
    exact ht ▸ orderOf_dvd_natCard t
  have hone : (1 : T) ∈ MulAction.fixedPoints H T := by
    apply MulAction.mem_fixedPoints.mpr
    intro g
    apply Subtype.ext
    change ρ g.1 1 = 1
    exact map_one _
  obtain ⟨w,hw,hne'⟩ := hH.exists_fixed_point_of_prime_dvd_card_of_fixed_point T hdvd hone
  refine ⟨w.1, w.2, fun h => hne' (Subtype.ext h.symm), ?_⟩
  let e' : H := ⟨e, Subgroup.mem_zpowers e⟩
  exact congrArg Subtype.val ((MulAction.mem_fixedPoints.mp hw) e')

theorem prime_mul_rootsCard_le_semidirect_of_nontrivial_roots
    {M E : Type*} [CommGroup M] [Group E] [Finite M] [Finite E]
    (p : ℕ) [Fact p.Prime] (ρ : E →* MulAut M)
    (hv : ∃ v : M, v ^ p = 1 ∧ v ≠ 1) :
    p * rootsCard E p ≤ rootsCard (M ⋊[ρ] E) p := by
  obtain ⟨v,hv,hne⟩ := hv
  exact prime_mul_rootsCard_le_semidirect p ρ fun e =>
    exists_nontrivial_fixed_prime_root p ρ e.1 e.2 v hv hne

end TwoRoots

namespace PeriodicAutomorphismSequences
open Subgroup TwoRoots

theorem forward_image_torsion_bound {D C : Type*} [Group D] [CommGroup C]
    [Finite D] [Finite C] (F : Monoid.End D) (W : Subgroup D) [IsMulCommutative W]
    (hcomm : ∀ w ∈ W, ∀ d : D, Commute w (F d))
    (hdis : ∀ w ∈ W, w ∈ F.range → w = 1)
    (j : F.ker →* C) (hj : Function.Injective j) (k : ℕ) :
    rootsCard W k ≤ rootsCard C k := by
  let U : Set D := {x | ∃ n : ℕ, ∃ w : W, (F ^ n) w = x}
  have hbase (w z : W) (n : ℕ) : Commute (w : D) ((F ^ n) z) := by
    cases n with
    | zero => exact congrArg Subtype.val (mul_comm w z)
    | succ n =>
      rw [pow_succ']
      exact hcomm w w.property ((F ^ n) z)
  have hpair (i l : ℕ) (w z : W) : Commute ((F ^ i) w) ((F ^ l) z) := by
    rcases le_total i l with hi | hl
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [pow_add]
      exact (hbase w z n).map (F ^ i)
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [pow_add]
      exact ((hbase z w n).map (F ^ l)).symm
  let V := Subgroup.closure U
  have : IsMulCommutative V := Subgroup.isMulCommutative_closure (by
    rintro x ⟨i, w, rfl⟩ y ⟨l, z, rfl⟩ _
    exact (hpair i l w z).eq)
  have hV : V ≤ V.comap F := by
    apply (closure_le _).mpr
    rintro x ⟨n, w, rfl⟩
    change F ((F ^ n) w) ∈ V
    apply Subgroup.subset_closure
    refine ⟨n + 1, w, ?_⟩
    rw [pow_succ']
    rfl
  let f : V →* V := (F.comp V.subtype).codRestrict V (fun x => hV x.property)
  let T := (powMonoidHom k : V →* V).ker
  let g : T →* T := (f.comp T.subtype).codRestrict T (by
    intro x
    change (f x.val) ^ k = 1
    rw [← map_pow, show x.val ^ k = 1 from x.property, map_one])
  let wT (w : Roots W k) : T := ⟨⟨w.val.val, Subgroup.subset_closure ⟨0, w.val, rfl⟩⟩,
    by
      change (⟨w.val.val, _⟩ : V) ^ k = 1
      apply Subtype.ext
      exact congrArg (fun x : W => (x : D)) w.property⟩
  have hwT : Function.Injective wT := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun t : T => t.val.val) hab))
  let enc : Roots W k × g.range → T := fun x => wT x.1 * x.2.val
  have henc : Function.Injective enc := by
    rintro ⟨w, a⟩ ⟨z, b⟩ hab
    have hval := congrArg (fun t : T => t.val.val) hab
    change w.val.val * a.val.val.val = z.val.val * b.val.val.val at hval
    have he : z.val.val⁻¹ * w.val.val = b.val.val.val * a.val.val.val⁻¹ := by
      calc
        _ = z.val.val⁻¹ * (w.val.val * a.val.val.val) * a.val.val.val⁻¹ := by group
        _ = _ := by rw [hval]; group
    have hW : z.val.val⁻¹ * w.val.val ∈ W := W.mul_mem (W.inv_mem z.val.property) w.val.property
    have hF (c : g.range) : c.val.val.val ∈ F.range := by
      obtain ⟨t, ht⟩ := c.property
      exact ⟨t.val.val, congrArg (fun t : T => t.val.val) ht⟩
    have he1 := hdis _ hW (he ▸ F.range.mul_mem (hF b) (F.range.inv_mem (hF a)))
    have hw : w = z := Subtype.ext (Subtype.ext (inv_mul_eq_one.mp he1).symm)
    subst z
    have ha : a = b := Subtype.ext (mul_left_cancel hab)
    exact Prod.ext rfl ha
  have hcount : rootsCard W k * Nat.card g.range ≤ Nat.card T := by
    rw [rootsCard, ← Nat.card_prod]
    exact Nat.card_le_card_of_injective enc henc
  have hsize : Nat.card T = Nat.card g.ker * Nat.card g.range := by
    rw [← index_ker g]
    exact g.ker.card_mul_index.symm
  have hbudget : rootsCard W k ≤ Nat.card g.ker :=
    Nat.le_of_mul_le_mul_right (hsize ▸ hcount) Nat.card_pos
  let encK (t : g.ker) : Roots C k := ⟨j ⟨t.val.val.val, congrArg (fun t : T => t.val.val) t.property⟩, by
    rw [← map_pow]
    have ht : (⟨t.val.val.val, congrArg (fun t : T => t.val.val) t.property⟩ : F.ker) ^ k = 1 :=
      Subtype.ext (congrArg (fun x : V => (x : D))
        (show t.val.val ^ k = 1 from t.val.property))
    rw [ht, map_one]⟩
  have hencK : Function.Injective encK := by
    intro a b hab
    have hv : (a.val.val.val : D) = b.val.val.val :=
      congrArg (fun x : F.ker => (x : D)) (hj (congrArg Subtype.val hab))
    exact Subtype.ext (Subtype.ext (Subtype.ext hv))
  exact hbudget.trans (Nat.card_le_card_of_injective encK hencK)

end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates TwoRoots

structure ShearFamily {G A : Type*} [Group G] [Group A]
    (D : Actor G A) (T : Type*) [CommGroup T] where
  character : T →* (G →* center G)
  faithful : Function.Injective character
  kills_hypercenter : ∀ t x, x ∈ hypercenter G → character t x = 1
  actor : T →* A
  actor_apply : ∀ t x, D.act (actor t) x = (character t x : G) * x

namespace ShearFamily
variable {G A T : Type*} [Group G] [Group A] [CommGroup T] [Finite G] [Finite A]
    {D : Actor G A} (e : G ≃* A) (S : ShearFamily D T)

include e S in
theorem torsion_bound (k : ℕ) : rootsCard T k ≤ rootsCard (center G) k := by
  let f := D.stableEnd e
  have hk : f.ker = center G := D.stableEnd_ker e
  have hpre : (hypercenter G).comap f = hypercenter G := D.relative_stable_preimage e
  letI : Finite (Monoid.End G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  obtain ⟨n, hn, hidem⟩ := exists_positive_idempotent_power f
  let r := f ^ n
  let I := StableImage.image f n
  have hrr (x : G) : r (r x) = r x :=
    congrArg (fun F : Monoid.End G => F x) ((pow_add f n n).symm.trans hidem)
  have hrf (x : G) : r (f x) = f (r x) := (StableImage.pow_commute f n x).symm
  have hrI (x : G) : r x ∈ I := ⟨x, rfl⟩
  have hkerH : r.ker ≤ hypercenter G := StableImage.power_kernel_le_hypercenter f n hpre.le
  have hcen {x : G} (hx : x ∈ centralizer (I : Set G)) : f x ∈ centralizer (I : Set G) :=
    StableImage.centralizer_invariant f n hn hidem hx
  let t : T →* G := e.symm.toMonoidHom.comp S.actor
  have het (a : T) : e (t a) = S.actor a := e.apply_symm_apply _
  have htcomm (a : T) (x : G) : Commute (t a) (f x) := by
    apply e.injective
    simp only [map_mul, het, f, Actor.equiv_stableEnd]
    have hcx : D.conj (D.act (S.actor a) x) = D.conj x := by
      rw [S.actor_apply, map_mul]
      have hz : D.conj (S.character a x : G) = 1 := by
        change (S.character a x : G) ∈ D.conj.ker
        rw [D.ker_conj]
        exact (S.character a x).property
      rw [hz, one_mul]
    rw [D.natural] at hcx
    exact mul_inv_eq_iff_eq_mul.mp hcx
  have htI (a : T) : t a ∈ centralizer (I : Set G) := by
    intro x hx
    obtain ⟨y, rfl⟩ := StableImage.image_le_range f n hn hx
    exact (htcomm a y).eq.symm
  have hract (a : T) (x : G) (hx : x ∈ I) : D.act (e (r (t a))) x = x := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hr : r (t a) = f ((f ^ j) (t a)) := by
      change (f ^ n) (t a) = f ((f ^ j) (t a))
      rw [hj, pow_succ']
      rfl
    rw [hr]
    change D.act (e (D.stableEnd e ((f ^ j) (t a)))) x = x
    rw [Actor.equiv_stableEnd, D.act_conj, MulAut.conj_apply]
    have hc := StableImage.power_centralizer_invariant f n hn hidem (htI a) j x hx
    rw [← hc]
    group
  have hchar (a : T) (x : G) : S.character a x = S.character a (r x) := by
    have hm : x / r x ∈ r.ker := by
      change r (x / r x) = 1
      rw [map_div, hrr, div_self']
    have he := S.kills_hypercenter a _ (hkerH hm)
    rw [map_div] at he
    exact div_eq_one.mp he
  have hdetect (a : T) (ha : ∀ x ∈ I, S.character a x = 1) : a = 1 := by
    apply S.faithful
    apply MonoidHom.ext
    intro x
    simpa only [map_one, MonoidHom.one_apply] using! (hchar a x).trans (ha _ (hrI x))
  let u : T →* G :=
    (t.noncommCoprod ((r.comp t).comp (invMonoidHom : T →* T))
      (fun a b => by
        change Commute (t a) (r (t b⁻¹))
        exact (htI a _ (hrI _)).symm)).comp ((MonoidHom.id T).prod (MonoidHom.id T))
  have hu (a : T) : u a = t a * (r (t a))⁻¹ := by
    simp only [u, MonoidHom.comp_apply, MonoidHom.prod_apply, MonoidHom.id_apply,
      MonoidHom.noncommCoprod_apply, invMonoidHom_apply, map_inv]
    rfl
  let K : Subgroup G := r.ker ⊓ centralizer (I : Set G)
  have huK (a : T) : u a ∈ K := by
    constructor
    · change r (u a) = 1
      rw [hu, map_mul, map_inv, hrr, mul_inv_cancel]
    · rw [hu]
      exact (centralizer (I : Set G)).mul_mem (htI a)
        ((centralizer (I : Set G)).inv_mem
          (StableImage.power_centralizer_invariant f n hn hidem (htI a) n))
  have hKF {x : G} (hx : x ∈ K) : f x ∈ K := by
    refine ⟨?_, hcen hx.2⟩
    change r (f x) = 1
    rw [hrf, show r x = 1 from hx.1, map_one]
  let F : Monoid.End K := (f.comp K.subtype).codRestrict K (fun x => hKF x.property)
  let U : T →* K := u.codRestrict K huK
  have huact (a : T) (x : G) (hx : x ∈ I) :
      D.act (e (u a)) x = (S.character a x : G) * x := by
    have hinv : D.act ((e (r (t a)))⁻¹) x = x := by
      apply (D.act (e (r (t a)))).injective
      simpa only [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        MulAut.one_apply] using (hract a x hx).symm
    rw [hu, map_mul, map_inv, het, map_mul, MulAut.mul_apply, hinv, S.actor_apply]
  have huinj : Function.Injective U := by
    apply (injective_iff_map_eq_one U).mpr
    intro a ha
    apply hdetect
    intro x hx
    have hux : u a = 1 := congrArg Subtype.val ha
    have he := huact a x hx
    rw [hux, map_one, map_one, MulAut.one_apply] at he
    apply Subtype.ext
    exact mul_right_cancel (he.symm.trans (one_mul x).symm)
  have hcomm (a : T) (d : K) : Commute (U a) (F d) := by
    apply Subtype.ext
    change u a * f d = f d * u a
    rw [hu]
    apply Commute.mul_left (htcomm a d)
    exact Commute.inv_left ((hKF d.property).2 _ (hrI (t a)))
  have hdis (a : T) (ha : U a ∈ F.range) : U a = 1 := by
    obtain ⟨d, hd⟩ := ha
    have hval : f (d : G) = u a := congrArg Subtype.val hd
    have hat : a = 1 := by
      apply hdetect
      intro x hx
      have he := huact a x hx
      rw [← hval] at he
      change D.act (e (D.stableEnd e d)) x = _ at he
      rw [Actor.equiv_stableEnd, D.act_conj, MulAut.conj_apply] at he
      have hdx := d.property.2 x hx
      have hdact : (d : G) * x * (d : G)⁻¹ = x := by rw [← hdx]; group
      rw [hdact] at he
      apply Subtype.ext
      exact mul_right_cancel (he.symm.trans (one_mul x).symm)
    rw [hat, map_one]
  let j : F.ker →* center G :=
    ((K.subtype.comp F.ker.subtype).codRestrict (center G) (by
      intro d
      rw [← hk]
      exact congrArg (fun z : K => (z : G)) d.property))
  have hj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : center G => (z : G)) h))
  letI : IsMulCommutative U.range := ⟨⟨by
    rintro ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
    apply Subtype.ext
    exact ((Commute.all a b).map U).eq⟩⟩
  have hb := forward_image_torsion_bound F U.range
    (by rintro w ⟨a, rfl⟩ d; exact hcomm a d)
    (by rintro w ⟨a, rfl⟩ hw; exact hdis a hw) j hj k
  rw [← rootsCard_congr k (MonoidHom.ofInjective huinj)] at hb
  exact hb

end ShearFamily
end PeriodicAutomorphismSequences

namespace StableCentralCharacters
variable {P Q D : Type*} [Group P] [Group Q] [CommGroup D]
variable (j : D →* P) (χ : P →* Q)
variable (hj : ∀ d : D, j d ∈ Subgroup.center P)
variable (hχj : ∀ d : D, χ (j d) = 1)

def shear (f : Q →* D) : MulAut P where
  toFun x := j (f (χ x)) * x
  invFun x := (j (f (χ x)))⁻¹ * x
  left_inv x := by
    have hχ : χ (j (f (χ x)) * x) = χ x := by
      rw [map_mul, hχj, one_mul]
    change (j (f (χ (j (f (χ x)) * x))))⁻¹ * (j (f (χ x)) * x) = x
    rw [hχ]
    group
  right_inv x := by
    have hχ : χ ((j (f (χ x)))⁻¹ * x) = χ x := by
      rw [map_mul, map_inv, hχj, inv_one, one_mul]
    change j (f (χ ((j (f (χ x)))⁻¹ * x))) * ((j (f (χ x)))⁻¹ * x) = x
    rw [hχ]
    group
  map_mul' x y := by
    simp only [map_mul]
    have hc := Subgroup.mem_center_iff.mp (hj (f (χ y))) x
    calc
      (j (f (χ x)) * j (f (χ y))) * (x * y) =
          j (f (χ x)) * ((j (f (χ y)) * x) * y) := by group
      _ = j (f (χ x)) * ((x * j (f (χ y))) * y) := by rw [← hc]
      _ = (j (f (χ x)) * x) * (j (f (χ y)) * y) := by group

@[simp] theorem shear_apply (f : Q →* D) (x : P) :
    shear j χ hj hχj f x = j (f (χ x)) * x := rfl

def shearHom : (Q →* D) →* MulAut P where
  toFun := shear j χ hj hχj
  map_one' := by ext x; simp
  map_mul' f g := by
    ext x
    have hχ : χ (j (g (χ x)) * x) = χ x := by rw [map_mul, hχj, one_mul]
    change j ((f * g) (χ x)) * x =
      j (f (χ (j (g (χ x)) * x))) * (j (g (χ x)) * x)
    rw [hχ]
    simp only [MonoidHom.mul_apply, map_mul]
    exact mul_assoc _ _ _

end StableCentralCharacters

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates TwoRoots

theorem map_hypercenter_of_surjective {G K : Type*} [Group G] [Group K]
    (f : G →* K) (hf : Function.Surjective f) :
    (hypercenter G).map f ≤ hypercenter K := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, hn⟩ := mem_hypercenter.mp hx
  exact upper_le_hypercenter n (upperCentralSeries.map hf n (mem_map_of_mem f hn))

namespace FoldedCharacters
variable {I : Type*} (X : I → Type*) [∀ i, Group (X i)]

abbrev Characters := ∀ i, (X i ⧸ hypercenter (X i)) →* center (X i)

def evaluation (a : Characters X) : (∀ i, X i) →* center (∀ i, X i) where
  toFun x := ⟨fun i => a i (QuotientGroup.mk' (hypercenter (X i)) (x i)), by
    apply mem_center_iff.mpr
    intro y
    funext i
    exact mem_center_iff.mp (a i (QuotientGroup.mk' (hypercenter (X i)) (x i))).property (y i)⟩
  map_one' := by apply Subtype.ext; funext i; simp
  map_mul' x y := by apply Subtype.ext; funext i; simp

def characterHom : Characters X →* ((∀ i, X i) →* center (∀ i, X i)) where
  toFun := evaluation X
  map_one' := rfl
  map_mul' _ _ := rfl

theorem characterHom_injective : Function.Injective (characterHom X) := by
  classical
  intro a b hab
  funext i
  apply MonoidHom.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (hypercenter (X i)) q
  apply Subtype.ext
  have he := congrArg (fun χ : (∀ i, X i) →* center (∀ i, X i) =>
    (χ (Pi.mulSingle i x) : ∀ i, X i) i) hab
  change (a i ((QuotientGroup.mk' _) (Pi.mulSingle i x i)) : X i) = (b i ((QuotientGroup.mk' _) (Pi.mulSingle i x i)) : X i) at he
  simpa only [Pi.mulSingle_eq_same] using he

theorem kills_hypercenter (a : Characters X) (x : ∀ i, X i)
    (hx : x ∈ hypercenter (∀ i, X i)) : characterHom X a x = 1 := by
  classical
  apply Subtype.ext
  funext i
  have hf : Function.Surjective (Pi.evalMonoidHom X i) :=
    fun y => ⟨Pi.mulSingle i y, Pi.mulSingle_eq_same i y⟩
  have hi : x i ∈ hypercenter (X i) :=
    map_hypercenter_of_surjective (Pi.evalMonoidHom X i) hf (mem_map_of_mem _ hx)
  have he : QuotientGroup.mk' (hypercenter (X i)) (x i) = 1 :=
    (QuotientGroup.eq_one_iff (x i)).mpr hi
  change (a i (QuotientGroup.mk' (hypercenter (X i)) (x i)) : X i) = 1
  rw [he, map_one]
  rfl

def actorHom : Characters X →* (∀ i, MulAut (X i)) where
  toFun a i := StableCentralCharacters.shearHom (center (X i)).subtype
    (QuotientGroup.mk' (hypercenter (X i))) (fun z => z.property)
    (fun z => (QuotientGroup.eq_one_iff _).mpr (center_le_hypercenter z.property)) (a i)
  map_one' := by funext i; exact map_one _
  map_mul' a b := by funext i; exact map_mul _ _ _

def family : ShearFamily (coordinateActor X) (Characters X) where
  character := characterHom X
  faithful := characterHom_injective X
  kills_hypercenter := kills_hypercenter X
  actor := actorHom X
  actor_apply _ _ := rfl

theorem torsion_bound [Finite I] [∀ i, Finite (X i)]
    (s : Equiv.Perm I) (α : ∀ i, X (s i) ≃* MulAut (X i)) (k : ℕ) :
    rootsCard (Characters X) k ≤ rootsCard (center (∀ i, X i)) k :=
  (family X).torsion_bound (foldEquiv X s α) k

def centerEval (i : I) : center (∀ i, X i) →* center (X i) where
  toFun z := ⟨z.val i, by
    classical
    apply mem_center_iff.mpr
    intro y
    have he := congrArg (fun x : ∀ j, X j => x i) (mem_center_iff.mp z.property (Pi.mulSingle i y))
    simpa only [Pi.mul_apply, Pi.mulSingle_eq_same] using! he⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def commonCharactersEquiv {Q : Type*} [Group Q]
    (d : ∀ i, Q ≃* (X i ⧸ hypercenter (X i))) :
    (Q →* center (∀ i, X i)) ≃* Characters X where
  toFun χ i := ((centerEval X i).comp χ).comp (d i).symm.toMonoidHom
  invFun a :=
    { toFun := fun q => ⟨fun i => a i (d i q), by
        apply mem_center_iff.mpr
        intro x
        funext i
        exact mem_center_iff.mp (a i (d i q)).property (x i)⟩
      map_one' := by apply Subtype.ext; funext i; simp
      map_mul' q r := by apply Subtype.ext; funext i; simp }
  left_inv χ := by
    apply MonoidHom.ext
    intro q
    apply Subtype.ext
    funext i
    change ((χ ((d i).symm (d i q))) : ∀ i, X i) i = _
    rw [MulEquiv.symm_apply_apply]
  right_inv a := by
    funext i
    apply MonoidHom.ext
    intro q
    apply Subtype.ext
    change (a i (d i ((d i).symm q)) : X i) = _
    rw [MulEquiv.apply_symm_apply]
  map_mul' _ _ := rfl

theorem common_quotient_torsion_bound [Finite I] [∀ i, Finite (X i)]
    (s : Equiv.Perm I) (α : ∀ i, X (s i) ≃* MulAut (X i))
    {Q : Type*} [Group Q] (d : ∀ i, Q ≃* (X i ⧸ hypercenter (X i))) (k : ℕ) :
    rootsCard (Q →* center (∀ i, X i)) k ≤ rootsCard (center (∀ i, X i)) k := by
  rw [rootsCard_congr k (commonCharactersEquiv X d)]
  exact torsion_bound X s α k

end FoldedCharacters
end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates
variable {I : Type*} (X : I → Type*) [∀ i, Group (X i)]

theorem mem_upperCentralSeries_pi (n : ℕ) (x : ∀ i, X i) :
    x ∈ upperCentralSeries (∀ i, X i) n ↔ ∀ i, x i ∈ upperCentralSeries (X i) n := by
  classical
  induction n generalizing x with
  | zero => simp only [upperCentralSeries_zero, mem_bot, funext_iff]; rfl
  | succ n ih =>
    simp only [mem_upperCentralSeries_succ_iff]
    constructor
    · intro h i y
      have he := (ih _).mp (h (Pi.mulSingle i y)) i
      simpa only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same] using! he
    · intro h y
      exact (ih _).mpr (fun i => h i (y i))

theorem mem_hypercenter_pi [Finite I] (x : ∀ i, X i) :
    x ∈ hypercenter (∀ i, X i) ↔ ∀ i, x i ∈ hypercenter (X i) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_hypercenter.mp h
    exact fun i => upper_le_hypercenter n ((mem_upperCentralSeries_pi X n x).mp hn i)
  · intro h
    choose k hk using fun i => mem_hypercenter.mp (h i)
    obtain ⟨n, hn⟩ := Finite.exists_le k
    exact mem_hypercenter.mpr ⟨n, (mem_upperCentralSeries_pi X n x).mpr
      (fun i => upperCentralSeries_mono (X i) (hn i) (hk i))⟩

theorem mem_nilpotentResidual_pi [Finite I] (x : ∀ i, X i) :
    x ∈ Residual.nilpotentResidual (∀ i, X i) ↔
      ∀ i, x i ∈ Residual.nilpotentResidual (X i) := by
  simp only [Residual.nilpotentResidual, mem_iInf, top_lowerCentralSeries_pi_of_finite,
    mem_pi, Set.mem_univ, forall_const]
  exact forall_comm

noncomputable def centerSingle (i : I) : center (X i) →* center (∀ j, X j) := by
  classical
  exact
    { toFun := fun z => ⟨Pi.mulSingle i z, by
        apply mem_center_iff.mpr
        intro x
        funext j
        by_cases h : j = i
        · subst j
          simpa only [Pi.mul_apply, Pi.mulSingle_eq_same] using! mem_center_iff.mp z.property (x i)
        · simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne h, mul_one, one_mul]⟩
      map_one' := by apply Subtype.ext; exact Pi.mulSingle_one i
      map_mul' z w := by apply Subtype.ext; exact Pi.mulSingle_mul i z.val w.val }

theorem centerSingle_injective (i : I) : Function.Injective (centerSingle X i) := by
  classical
  intro x y h
  apply Subtype.ext
  have he := congrArg (fun z : center (∀ i, X i) => z.val i) h
  simpa only [centerSingle, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mulSingle_eq_same] using! he

end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates Gluing
variable {I : Type*} [Finite I] (s : Equiv.Perm I)
    (X : I → Type*) [∀ i, Group (X i)] [∀ i, Finite (X i)]
    (α : ∀ i, X (s i) ≃* MulAut (X i))

include α in
theorem cycle_coordinate_residual_disjoint (i : I) :
    Residual.nilpotentResidual (X i) ⊓ hypercenter (X i) = ⊥ := by
  classical
  apply eq_bot_iff.mpr
  intro x hx
  have hU : Pi.mulSingle i x ∈ Residual.nilpotentResidual (∀ i, X i) := by
    apply (mem_nilpotentResidual_pi X _).mpr
    intro j
    by_cases h : j = i
    · subst j; simpa only [Pi.mulSingle_eq_same] using! hx.1
    · simpa only [Pi.mulSingle_eq_of_ne h] using! (Residual.nilpotentResidual (X j)).one_mem
  have hH : Pi.mulSingle i x ∈ hypercenter (∀ i, X i) := by
    apply (mem_hypercenter_pi X _).mpr
    intro j
    by_cases h : j = i
    · subst j; simpa only [Pi.mulSingle_eq_same] using! hx.2
    · simpa only [Pi.mulSingle_eq_of_ne h] using! (hypercenter (X j)).one_mem
  have he : Pi.mulSingle i x = 1 := by
    have hm : Pi.mulSingle i x ∈ Residual.nilpotentResidual (∀ i, X i) ⊓
        hypercenter (∀ i, X i) := ⟨hU, hH⟩
    rwa [(folded_residual_separation X s α).2.1] at hm
  have hi := congrArg (fun y : ∀ i, X i => y i) he
  simpa only [Pi.mulSingle_eq_same, Pi.one_apply] using! hi

omit [∀ i, Finite (X i)] in
theorem eval_mem_residual_sup_hypercenter (x : ∀ i, X i)
    (hx : x ∈ Residual.nilpotentResidual (∀ i, X i) ⊔ hypercenter (∀ i, X i)) (i : I) :
    x i ∈ Residual.nilpotentResidual (X i) ⊔ hypercenter (X i) := by
  have hle : Residual.nilpotentResidual (∀ i, X i) ⊔ hypercenter (∀ i, X i) ≤
      (Residual.nilpotentResidual (X i) ⊔ hypercenter (X i)).comap (Pi.evalMonoidHom X i) := by
    apply sup_le
    · intro y hy
      exact (le_sup_left : Residual.nilpotentResidual (X i) ≤ _)
        ((mem_nilpotentResidual_pi X y).mp hy i)
    · intro y hy
      exact (le_sup_right : hypercenter (X i) ≤ _)
        ((mem_hypercenter_pi X y).mp hy i)
  exact hle hx

include α

theorem coordinateActor_admitsResidualGluing : (coordinateActor X).AdmitsResidualGluing := by
  classical
  intro g hg
  have hex (i : I) := exists_partial_conjugation
    (Residual.nilpotentResidual (X i)) (hypercenter (X i))
    (cycle_coordinate_residual_disjoint s X α i) (g i) (fun x => by
      have hi := eval_mem_residual_sup_hypercenter X _ (hg (Pi.mulSingle i x)) i
      simpa only [MulAut.conj_apply, Pi.mul_apply, Pi.inv_apply, Pi.div_apply,
        Pi.mulSingle_eq_same] using hi)
  choose b hb using hex
  refine ⟨b, fun x => ⟨?_, ?_⟩⟩
  · apply QuotientGroup.eq_iff_div_mem.mpr
    apply (mem_nilpotentResidual_pi X _).mpr
    intro i
    exact QuotientGroup.eq_iff_div_mem.mp (hb i (x i)).1
  · apply QuotientGroup.eq_iff_div_mem.mpr
    apply (mem_hypercenter_pi X _).mpr
    intro i
    exact QuotientGroup.eq_iff_div_mem.mp (hb i (x i)).2

end PeriodicAutomorphismSequences

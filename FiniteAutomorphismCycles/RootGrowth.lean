import FiniteAutomorphismCycles.Splitting

/-! Control the growth of roots under the transition to the next automorphism group. -/

open scoped IsMulCommutative

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates

theorem mem_upperCentralSeries_prod {N K : Type*} [Group N] [Group K]
    (n : ℕ) (x : N × K) :
    x ∈ upperCentralSeries (N × K) n ↔
      x.1 ∈ upperCentralSeries N n ∧ x.2 ∈ upperCentralSeries K n := by
  induction n generalizing x with
  | zero => simp only [upperCentralSeries_zero, mem_bot, Prod.ext_iff, Prod.fst_one, Prod.snd_one]
  | succ n ih =>
    simp only [mem_upperCentralSeries_succ_iff]
    constructor
    · intro h
      exact ⟨fun y => ((ih _).mp (h (y, 1))).1, fun y => ((ih _).mp (h (1, y))).2⟩
    · intro h y
      exact (ih _).mpr ⟨h.1 y.1, h.2 y.2⟩

theorem mem_hypercenter_prod {N K : Type*} [Group N] [Group K] (x : N × K) :
    x ∈ hypercenter (N × K) ↔ x.1 ∈ hypercenter N ∧ x.2 ∈ hypercenter K := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_hypercenter.mp hx
    have h := (mem_upperCentralSeries_prod n x).mp hn
    exact ⟨upper_le_hypercenter n h.1, upper_le_hypercenter n h.2⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨n, hn⟩ := mem_hypercenter.mp hx
    obtain ⟨m, hm⟩ := mem_hypercenter.mp hy
    exact mem_hypercenter.mpr ⟨max n m, (mem_upperCentralSeries_prod _ x).mpr
      ⟨upperCentralSeries_mono N (le_max_left _ _) hn,
        upperCentralSeries_mono K (le_max_right _ _) hm⟩⟩

theorem hypercenter_eq_bot_of_center_eq_bot {K : Type*} [Group K]
    (hc : center K = ⊥) : hypercenter K = ⊥ := by
  have hu (n : ℕ) : upperCentralSeries K n = ⊥ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply eq_bot_iff.mpr
      intro x hx
      have hz : x ∈ center K := by
        apply mem_center_iff.mpr
        intro y
        have h := mem_upperCentralSeries_succ_iff.mp hx y
        rw [ih] at h
        exact (commutatorElement_eq_one_iff_mul_comm.mp h).symm
      rwa [hc] at hz
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨n, hn⟩ := mem_hypercenter.mp hx
  rwa [hu n] at hn

theorem hypercenter_eq_top_of_nilpotent {N : Type*} [Group N] [Group.IsNilpotent N] :
    hypercenter N = ⊤ := by
  obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent N
  exact top_unique (hn ▸ upper_le_hypercenter (G := N) n)

theorem center_eq_bot_of_conj_injective {K : Type*} [Group K]
    (hc : Function.Injective (MulAut.conj : K →* MulAut K)) : center K = ⊥ := by
  rw [← conj_ker_eq_center]
  exact (MonoidHom.ker_eq_bot_iff _).mpr hc

theorem mem_hypercenter_nilpotent_prod_centerless {N K : Type*} [Group N] [Group K]
    [Group.IsNilpotent N] (hc : center K = ⊥) (x : N × K) :
    x ∈ hypercenter (N × K) ↔ x.2 = 1 := by
  rw [mem_hypercenter_prod, hypercenter_eq_top_of_nilpotent,
    hypercenter_eq_bot_of_center_eq_bot hc]
  simp only [mem_top, true_and, mem_bot]

end PeriodicAutomorphismSequences

namespace TwoCentralShears
open Subgroup
variable {S D : Type*} [Group S] [CommGroup D]

private def cyclicLift (p : ℕ) (d : D) (hd : d ^ p = 1) : ZMod p →+ Additive D :=
  ZMod.lift p ⟨zmultiplesHom (Additive D) (Additive.ofMul d), by
    change d ^ (p : ℤ) = 1
    exact_mod_cast hd⟩

private def cyclicCharacterAt (p : ℕ) (d : D) (hd : d ^ p = 1) :
    Multiplicative (ZMod p) →* D where
  toFun a := (cyclicLift p d hd a.toAdd).toMul
  map_one' := (cyclicLift p d hd).map_zero
  map_mul' a b := (cyclicLift p d hd).map_add a.toAdd b.toAdd

private theorem cyclicCharacterAt_intCast (p : ℕ) (d : D) (hd : d ^ p = 1) (k : ℤ) :
    cyclicCharacterAt p d hd (Multiplicative.ofAdd (k : ZMod p)) = d ^ k := by
  change (cyclicLift p d hd (k : ZMod p)).toMul = d ^ k
  unfold cyclicLift
  rw [ZMod.lift_coe]; rfl

def cyclicCharacter (p : ℕ) (hp : ∀ d : D, d ^ p = 1) :
    D →* (Multiplicative (ZMod p) →* D) where
  toFun d := cyclicCharacterAt p d (hp d)
  map_one' := by
    apply MonoidHom.ext; intro a
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective a.toAdd
    have ha : a = Multiplicative.ofAdd (k : ZMod p) := hk.symm
    subst a
    change cyclicCharacterAt p 1 (hp 1) (Multiplicative.ofAdd (k : ZMod p)) = 1
    rw [cyclicCharacterAt_intCast, one_zpow]
  map_mul' d e := by
    apply MonoidHom.ext; intro a
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective a.toAdd
    have ha : a = Multiplicative.ofAdd (k : ZMod p) := hk.symm
    subst a
    simp only [MonoidHom.mul_apply, cyclicCharacterAt_intCast]
    exact mul_zpow d e k

@[simp] theorem cyclicCharacter_gen (p : ℕ) (hp : ∀ d : D, d ^ p = 1) (d : D) :
    cyclicCharacter p hp d (Multiplicative.ofAdd (1 : ZMod p)) = d := by
  change cyclicCharacterAt p d (hp d) (Multiplicative.ofAdd (1 : ZMod p)) = d
  rw [← Int.cast_one (R := ZMod p), cyclicCharacterAt_intCast, zpow_one]

variable (p : ℕ) (j : D →* S) (χ : S →* Multiplicative (ZMod p))
variable (hj : ∀ d : D, j d ∈ center S)
variable (hχ : ∀ d : D, χ (j d) = 1)
variable (hp : ∀ d : D, d ^ p = 1)

def cyclicShearHom : D →* MulAut S :=
  (StableCentralCharacters.shearHom j χ hj hχ).comp
    (cyclicCharacter p hp)

@[simp] theorem cyclicShearHom_apply (d : D) (x : S) :
    cyclicShearHom p j χ hj hχ hp d x = j (cyclicCharacter p hp d (χ x)) * x := rfl

theorem cyclicShear_commutes_conj (d : D) (g : S) :
    Commute (cyclicShearHom p j χ hj hχ hp d) (MulAut.conj g) := by
  ext x
  have h1 : χ (g * x * g⁻¹) = χ x := by
    simp only [map_mul, map_inv]
    exact mul_inv_cancel_comm _ _
  have h2 := Subgroup.mem_center_iff.mp (hj (cyclicCharacter p hp d (χ x))) g
  simp only [MulAut.mul_apply, MulAut.conj_apply, cyclicShearHom_apply, h1]
  calc
    j (cyclicCharacter p hp d (χ x)) * (g * x * g⁻¹) =
        (j (cyclicCharacter p hp d (χ x)) * g) * x * g⁻¹ := by group
    _ = (g * j (cyclicCharacter p hp d (χ x))) * x * g⁻¹ := by rw [h2]
    _ = g * (j (cyclicCharacter p hp d (χ x)) * x) * g⁻¹ := by group

def innShearHom : (MulAut.conj : S →* MulAut S).range × D →* MulAut S where
  toFun a := a.1.1 * cyclicShearHom p j χ hj hχ hp a.2
  map_one' := by simp
  map_mul' a b := by
    let f := cyclicShearHom p j χ hj hχ hp
    change (a.1.1 * b.1.1) * f (a.2 * b.2) =
      (a.1.1 * f a.2) * (b.1.1 * f b.2)
    have hc : Commute (f a.2) b.1.1 := by
      obtain ⟨g, hg⟩ := b.1.property
      rw [← hg]
      exact cyclicShear_commutes_conj p j χ hj hχ hp a.2 g
    rw [map_mul]
    calc
      (a.1.1 * b.1.1) * (f a.2 * f b.2) =
          a.1.1 * (b.1.1 * f a.2) * f b.2 := by group
      _ = a.1.1 * (f a.2 * b.1.1) * f b.2 := by rw [hc.eq]
      _ = (a.1.1 * f a.2) * (b.1.1 * f b.2) := by group

theorem innShearHom_injective
    (M : Subgroup S) [M.Normal] (hdis : ∀ d : D, j d ∈ M → d = 1)
    (m : S) (hm : m ∈ M) (hχm : χ m = Multiplicative.ofAdd (1 : ZMod p)) :
    Function.Injective (innShearHom p j χ hj hχ hp) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro a ha
  change a.1.1 * cyclicShearHom p j χ hj hχ hp a.2 = 1 at ha
  have hs : cyclicShearHom p j χ hj hχ hp a.2 = a.1.1⁻¹ :=
    eq_inv_of_mul_eq_one_right ha
  obtain ⟨g, hg⟩ := a.1.property
  have hsg : cyclicShearHom p j χ hj hχ hp a.2 = MulAut.conj g⁻¹ := by
    rw [hs, ← hg, map_inv]
  have hm' : cyclicShearHom p j χ hj hχ hp a.2 m ∈ M := by
    rw [hsg, MulAut.conj_apply]
    exact (inferInstance : M.Normal).conj_mem m hm g⁻¹
  rw [cyclicShearHom_apply, hχm, cyclicCharacter_gen] at hm'
  have hd : a.2 = 1 := hdis a.2 (by
    simpa only [mul_inv_cancel_right] using! M.mul_mem hm' (M.inv_mem hm))
  rw [hd, map_one, mul_one] at ha
  exact Subgroup.mem_bot.mpr (Prod.ext (Subtype.ext ha) hd)

include hj hχ hp in

theorem roots_card_mul_le [Finite S]
    (M : Subgroup S) [M.Normal] (hdis : ∀ d : D, j d ∈ M → d = 1)
    (m : S) (hm : m ∈ M) (hχm : χ m = Multiplicative.ofAdd (1 : ZMod p)) :
    Nat.card {a : (MulAut.conj : S →* MulAut S).range // a ^ p = 1} * Nat.card D ≤
      Nat.card {a : MulAut S // a ^ p = 1} := by
  let F := innShearHom p j χ hj hχ hp
  let f : {a : (MulAut.conj : S →* MulAut S).range // a ^ p = 1} × D →
      {a : MulAut S // a ^ p = 1} := fun a => ⟨F (a.1.1, a.2), by
        rw [← map_pow, Prod.pow_def]
        change F (a.1.1 ^ p, a.2 ^ p) = 1
        rw [a.1.property, hp]
        exact F.map_one⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  intro a b hab
  have h := innShearHom_injective p j χ hj hχ hp M hdis m hm hχm
    (congrArg Subtype.val hab)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : (MulAut.conj : S →* MulAut S).range × D => q.2) h)

end TwoCentralShears

namespace TwoSemidirectCenter
open Subgroup
variable {M B : Type*} [CommGroup M] [Group B] (ρ : B →* MulAut M)

def fixed : Subgroup M where
  carrier := {m | ∀ b : B, ρ b m = m}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb g
    rw [map_mul, ha g, hb g]
  inv_mem' := by
    intro a ha g
    rw [map_inv, ha g]

@[simp] theorem mem_fixed (m : M) : m ∈ fixed ρ ↔ ∀ b : B, ρ b m = m := Iff.rfl

def centralKernel : Subgroup B := center B ⊓ ρ.ker

instance centralKernel_normal : (centralKernel ρ).Normal := by
  unfold centralKernel
  infer_instance

theorem centralKernel_le_center : centralKernel ρ ≤ center B := inf_le_left

theorem centralKernel_le_ker : centralKernel ρ ≤ ρ.ker := inf_le_right

theorem mem_center_iff (x : M ⋊[ρ] B) :
    x ∈ center (M ⋊[ρ] B) ↔ x.left ∈ fixed ρ ∧ x.right ∈ centralKernel ρ := by
  constructor
  · intro hx
    have hc := Subgroup.mem_center_iff.mp hx
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · intro b
      have h := congrArg SemidirectProduct.left (hc (SemidirectProduct.inr b))
      simpa using! h
    · apply Subgroup.mem_center_iff.mpr
      intro b
      exact congrArg SemidirectProduct.right (hc (SemidirectProduct.inr b))
    · apply DFunLike.ext
      intro m
      have h := congrArg SemidirectProduct.left (hc (SemidirectProduct.inl m))
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] at h
      rw [mul_comm m x.left] at h
      exact (mul_left_cancel h).symm
  · rintro ⟨hm, hb, hρ⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply SemidirectProduct.ext
    · change y.left * ρ y.right x.left = x.left * ρ x.right y.left
      rw [(mem_fixed ρ _).mp hm, MonoidHom.mem_ker.mp hρ]
      simpa using! mul_comm y.left x.left
    · exact Subgroup.mem_center_iff.mp hb y.right

theorem fixed_map (b : B) : (fixed ρ).map (ρ b).toMonoidHom = fixed ρ := by
  ext m
  constructor
  · rintro ⟨u, hu, rfl⟩
    change ρ b u ∈ fixed ρ
    rw [(mem_fixed ρ _).mp hu b]
    exact hu
  · intro hm
    exact ⟨m, hm, (mem_fixed ρ _).mp hm b⟩

def actionOnQuotient : B →* MulAut (M ⧸ fixed ρ) where
  toFun b := QuotientGroup.congr (fixed ρ) (fixed ρ) (ρ b) (fixed_map ρ b)
  map_one' := by
    ext q
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (fixed ρ) q
    change QuotientGroup.mk' (fixed ρ) (ρ 1 m) = QuotientGroup.mk' (fixed ρ) m
    simp
  map_mul' b c := by
    ext q
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (fixed ρ) q
    change QuotientGroup.mk' (fixed ρ) (ρ (b*c) m) =
      QuotientGroup.mk' (fixed ρ) (ρ b (ρ c m))
    simp

def quotientAction : (B ⧸ centralKernel ρ) →* MulAut (M ⧸ fixed ρ) :=
  QuotientGroup.lift (centralKernel ρ) (actionOnQuotient ρ) (by
    intro b hb
    apply MonoidHom.mem_ker.mpr
    ext q
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (fixed ρ) q
    change QuotientGroup.mk' (fixed ρ) (ρ b m) = QuotientGroup.mk' (fixed ρ) m
    rw [MonoidHom.mem_ker.mp (centralKernel_le_ker ρ hb)]
    rfl)

@[simp] theorem quotientAction_mk (b : B) (m : M) :
    quotientAction ρ (QuotientGroup.mk' (centralKernel ρ) b)
      (QuotientGroup.mk' (fixed ρ) m) = QuotientGroup.mk' (fixed ρ) (ρ b m) := rfl

def quotientMap : (M ⋊[ρ] B) →* ((M ⧸ fixed ρ) ⋊[quotientAction ρ] (B ⧸ centralKernel ρ)) :=
  SemidirectProduct.map (QuotientGroup.mk' (fixed ρ)) (QuotientGroup.mk' (centralKernel ρ))
    (fun b => by ext m; exact (quotientAction_mk ρ b m).symm)

theorem quotientMap_surjective : Function.Surjective (quotientMap ρ) := by
  intro x
  obtain ⟨m, hm⟩ := QuotientGroup.mk'_surjective (fixed ρ) x.left
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (centralKernel ρ) x.right
  exact ⟨⟨m,b⟩, SemidirectProduct.ext hm hb⟩

theorem quotientMap_ker : (quotientMap ρ).ker = center (M ⋊[ρ] B) := by
  ext x
  rw [mem_center_iff, MonoidHom.mem_ker]
  constructor
  · intro h
    exact ⟨(QuotientGroup.eq_one_iff x.left).mp (congrArg SemidirectProduct.left h),
      (QuotientGroup.eq_one_iff x.right).mp (congrArg SemidirectProduct.right h)⟩
  · rintro ⟨hm,hb⟩
    exact SemidirectProduct.ext ((QuotientGroup.eq_one_iff x.left).mpr hm)
      ((QuotientGroup.eq_one_iff x.right).mpr hb)

noncomputable def centerQuotientEquiv :
    ((M ⋊[ρ] B) ⧸ center (M ⋊[ρ] B)) ≃*
      ((M ⧸ fixed ρ) ⋊[quotientAction ρ] (B ⧸ centralKernel ρ)) :=
  (QuotientGroup.quotientMulEquivOfEq (quotientMap_ker ρ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (quotientMap ρ) (quotientMap_surjective ρ))

end TwoSemidirectCenter

namespace TwoInvariantCharacter
open Subgroup
variable {G : Type*} [Group G] [Finite G]

private theorem prime_card_quotient_coatom (M : Subgroup G) [M.Normal]
    (hM : IsCoatom M) : (Nat.card (G ⧸ M)).Prime := by
  let q := QuotientGroup.mk' M
  have hqs := QuotientGroup.mk'_surjective M
  letI : Nontrivial (G ⧸ M) := by
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hM.1)
    exact ⟨⟨q x, 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  obtain ⟨p, hp, hdvd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp
    (ne_of_gt (Finite.one_lt_card (α := G ⧸ M)))
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let T := zpowers x
  have hx1 : x ≠ 1 := fun h => hp.ne_one (hx.symm.trans (by rw [h, orderOf_one]))
  have hT : (⊥ : Subgroup (G ⧸ M)) < T := by
    apply bot_lt_iff_ne_bot.mpr
    intro h
    exact hx1 (show x ∈ (⊥ : Subgroup (G ⧸ M)) from h ▸ mem_zpowers x)
  have hMbot : (⊥ : Subgroup (G ⧸ M)).comap q = M := by
    ext y
    exact QuotientGroup.eq_one_iff y
  have hMlt : M < T.comap q := by
    exact Eq.mp (congrArg (fun A : Subgroup G => A < T.comap q) hMbot)
      ((comap_lt_comap_of_surjective hqs).2 hT)
  have hTtop : T = ⊤ := by
    apply comap_injective hqs
    rw [comap_top]
    exact hM.2 _ hMlt
  have hcT : Nat.card T = p := (Nat.card_zpowers x).trans hx
  rw [hTtop, Nat.card_congr (Subgroup.topEquiv :
    (⊤ : Subgroup (G ⧸ M)) ≃* (G ⧸ M)).toEquiv] at hcT
  rwa [hcT]

theorem exists_surjective_prime_character [Group.IsNilpotent G]
    (L : Subgroup G) (hL : L ≠ ⊤) :
    ∃ (p : ℕ) (χ : G →* Multiplicative (ZMod p)), p.Prime ∧
      Function.Surjective χ ∧ L ≤ χ.ker := by
  classical
  obtain ⟨M, hM, hLM⟩ := (eq_top_or_exists_le_coatom L).resolve_left hL
  have hnormal : ∀ K : Subgroup G, IsCoatom K → K.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 3).mp (inferInstance : Group.IsNilpotent G)
  letI : M.Normal := hnormal M hM
  let p := Nat.card (G ⧸ M)
  have hp : p.Prime := prime_card_quotient_coatom M hM
  letI : Fact p.Prime := ⟨hp⟩
  let e : (G ⧸ M) ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq (p := p) rfl (by
      change Nat.card (ZMod p) = p
      exact Nat.card_zmod p)
  let q := QuotientGroup.mk' M
  refine ⟨p, e.toMonoidHom.comp q, hp, e.surjective.comp (QuotientGroup.mk'_surjective M), ?_⟩
  intro x hx
  change e (q x) = 1
  have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr (hLM hx)
  rw [hqx, map_one]

end TwoInvariantCharacter

namespace PeriodicAutomorphismSequences
open Subgroup TwoSemidirectCenter TwoRoots
variable {M B : Type*} [CommGroup M] [Group B]

instance centralKernel_commutative (ρ : B →* MulAut M) :
    IsMulCommutative (centralKernel ρ) :=
  ⟨⟨fun a b => Subtype.ext
    ((Subgroup.mem_center_iff.mp (centralKernel_le_center ρ a.property) b.val).symm)⟩⟩

noncomputable def innerEquiv (ρ : B →* MulAut M) :
    (MulAut.conj : (M ⋊[ρ] B) →* MulAut (M ⋊[ρ] B)).range ≃*
      ((M ⧸ fixed ρ) ⋊[quotientAction ρ] (B ⧸ centralKernel ρ)) :=
  (((QuotientGroup.quotientMulEquivOfEq
    (HypercenterCertificates.conj_ker_eq_center (G := M ⋊[ρ] B)).symm).trans
      (QuotientGroup.quotientKerEquivRange (MulAut.conj : (M ⋊[ρ] B) →* _))).symm).trans
    (centerQuotientEquiv ρ)

def powersTimesComplement (ρ : B →* MulAut M) (p : ℕ) : Subgroup (M ⋊[ρ] B) where
  carrier := {x | x.left ∈ (powMonoidHom p : M →* M).range}
  one_mem' := ⟨1, one_pow p⟩
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * ρ x.right b, ?_⟩
    change a ^ p = x.left at ha
    change b ^ p = y.left at hb
    change (a * ρ x.right b) ^ p = x.left * ρ x.right y.left
    rw [mul_pow, ← map_pow, ha, hb]
  inv_mem' := by
    rintro x ⟨a, ha⟩
    refine ⟨ρ x.right⁻¹ a⁻¹, ?_⟩
    change a ^ p = x.left at ha
    change (ρ x.right⁻¹ a⁻¹) ^ p = ρ x.right⁻¹ x.left⁻¹
    rw [← map_pow, inv_pow, ha]

theorem exists_character_killing_complement (ρ : B →* MulAut M)
    [Finite M] [Finite B] [Group.IsNilpotent (M ⋊[ρ] B)]
    (p : ℕ) [Fact p.Prime] (hpM : p ∣ Nat.card M) :
    ∃ χ : (M ⋊[ρ] B) →* Multiplicative (ZMod p),
      Function.Surjective χ ∧ (∀ b : B, χ (SemidirectProduct.inr b) = 1) := by
  classical
  letI : Finite (M ⋊[ρ] B) := Finite.of_injective SemidirectProduct.equivProd
    SemidirectProduct.equivProd.injective
  let L := powersTimesComplement ρ p
  have hL : L ≠ ⊤ := by
    intro ht
    have hs : Function.Surjective (powMonoidHom p : M →* M) := by
      intro m
      have hm : (SemidirectProduct.inl m : M ⋊[ρ] B) ∈ L := ht ▸ mem_top _
      exact hm
    have hi := (Finite.injective_iff_surjective).mpr hs
    obtain ⟨m, hm⟩ := exists_prime_orderOf_dvd_card' p hpM
    have he : m = 1 := hi (by
      change m ^ p = 1 ^ p
      rw [one_pow, ← hm, pow_orderOf_eq_one])
    exact (Fact.out : p.Prime).ne_one (hm.symm.trans (by rw [he, orderOf_one]))
  obtain ⟨q, χ, hq, hs, hk⟩ :=
    TwoInvariantCharacter.exists_surjective_prime_character L hL
  have hb (b : B) : χ (SemidirectProduct.inr b) = 1 :=
    hk (show (SemidirectProduct.inr b : M ⋊[ρ] B) ∈ L from ⟨1, one_pow p⟩)
  have hx (s : M ⋊[ρ] B) : χ (SemidirectProduct.inl s.left) = χ s := by
    calc
      _ = χ (SemidirectProduct.inl s.left * SemidirectProduct.inr s.right) := by
        rw [map_mul, hb, mul_one]
      _ = _ := by rw [SemidirectProduct.inl_left_mul_inr_right]
  have hexp (s : M ⋊[ρ] B) : (χ s) ^ p = 1 := by
    rw [← hx s, ← map_pow, ← map_pow]
    exact hk (show (SemidirectProduct.inl (s.left ^ p) : M ⋊[ρ] B) ∈ L from ⟨s.left, rfl⟩)
  obtain ⟨s, hgen⟩ := hs (Multiplicative.ofAdd (1 : ZMod q))
  have hdvd : q ∣ p := by
    have hpq := hexp s
    rw [hgen] at hpq
    change p • (1 : ZMod q) = 0 at hpq
    simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] using! hpq
  have hqp : q = p := ((Fact.out : p.Prime).eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one
  subst q
  exact ⟨χ, hs, hb⟩

theorem inner_roots_mul_centralKernel_le (ρ : B →* MulAut M)
    [Finite M] [Finite B] (p : ℕ)
    (χ : (M ⋊[ρ] B) →* Multiplicative (ZMod p))
    (hb : ∀ b : B, χ (SemidirectProduct.inr b) = 1)
    (m : M) (hm : χ (SemidirectProduct.inl m) = Multiplicative.ofAdd (1 : ZMod p)) :
    rootsCard (MulAut.conj : (M ⋊[ρ] B) →* MulAut (M ⋊[ρ] B)).range p *
      rootsCard (centralKernel ρ) p ≤ rootsCard (MulAut (M ⋊[ρ] B)) p := by
  let C := centralKernel ρ
  let S := M ⋊[ρ] B
  let D := (powMonoidHom p : C →* C).ker
  let V : Subgroup S := (SemidirectProduct.rightHom : S →* B).ker
  let j : D →* S := SemidirectProduct.inr.comp (C.subtype.comp D.subtype)
  letI : Finite S := Finite.of_injective SemidirectProduct.equivProd
    SemidirectProduct.equivProd.injective
  have hj (d : D) : j d ∈ center S := by
    apply (TwoSemidirectCenter.mem_center_iff ρ _).mpr
    exact ⟨(fixed ρ).one_mem, (d.val : C).property⟩
  have hd (d : D) : d ^ p = 1 := Subtype.ext d.property
  have hdis (d : D) (h : j d ∈ V) : d = 1 := Subtype.ext (Subtype.ext h)
  change Nat.card {a : (MulAut.conj : S →* MulAut S).range // a ^ p = 1} * Nat.card D ≤
    Nat.card {a : MulAut S // a ^ p = 1}
  exact TwoCentralShears.roots_card_mul_le p j χ hj (fun d => hb d.val.val) hd V hdis
    (SemidirectProduct.inl m) (SemidirectProduct.rightHom_inl m) hm

theorem roots_aut_semidirect_ge (ρ : B →* MulAut M)
    [Finite M] [Finite B] [Group.IsNilpotent (M ⋊[ρ] B)]
    (p : ℕ) [Fact p.Prime] (hpM : p ∣ Nat.card M) :
    rootsCard B p ≤ rootsCard (MulAut (M ⋊[ρ] B)) p := by
  letI : Finite (M ⋊[ρ] B) := Finite.of_injective SemidirectProduct.equivProd
    SemidirectProduct.equivProd.injective
  obtain ⟨χ, hs, hb⟩ := exists_character_killing_complement ρ p hpM
  obtain ⟨s, hm⟩ := hs (Multiplicative.ofAdd (1 : ZMod p))
  have hm' : χ (SemidirectProduct.inl s.left) = Multiplicative.ofAdd (1 : ZMod p) := by
    calc
      _ = χ (SemidirectProduct.inl s.left * SemidirectProduct.inr s.right) := by
        rw [map_mul, hb, mul_one]
      _ = _ := by rw [SemidirectProduct.inl_left_mul_inr_right]; exact hm
  have hi := inner_roots_mul_centralKernel_le ρ p χ hb s.left hm'
  have he : rootsCard (B ⧸ centralKernel ρ) p ≤
      rootsCard (MulAut.conj : (M ⋊[ρ] B) →* MulAut (M ⋊[ρ] B)).range p := by
    rw [rootsCard_congr p (innerEquiv ρ)]
    letI : Finite ((M ⧸ fixed ρ) ⋊[quotientAction ρ] (B ⧸ centralKernel ρ)) :=
      Finite.of_injective SemidirectProduct.equivProd SemidirectProduct.equivProd.injective
    exact Nat.card_le_card_of_injective
      (Roots.map (SemidirectProduct.inr : (B ⧸ centralKernel ρ) →* _))
      (Roots.map_injective _ SemidirectProduct.inr_injective)
  calc
    rootsCard B p ≤ rootsCard (centralKernel ρ) p * rootsCard (B ⧸ centralKernel ρ) p :=
      rootsCard_le_central_quotient p _ (centralKernel_le_center ρ)
    _ = rootsCard (B ⧸ centralKernel ρ) p * rootsCard (centralKernel ρ) p := mul_comm _ _
    _ ≤ _ := (Nat.mul_le_mul_right _ he).trans hi

theorem roots_aut_semidirect_ge_prime_mul (ρ : B →* MulAut M)
    [Finite M] [Finite B] [Group.IsNilpotent (M ⋊[ρ] B)]
    (p : ℕ) [Fact p.Prime] (hpQ : p ∣ Nat.card (M ⧸ fixed ρ)) :
    p * rootsCard B p ≤ rootsCard (MulAut (M ⋊[ρ] B)) p := by
  letI : Finite (M ⋊[ρ] B) := Finite.of_injective SemidirectProduct.equivProd
    SemidirectProduct.equivProd.injective
  have hpM : p ∣ Nat.card M := hpQ.trans (card_quotient_dvd_card (fixed ρ))
  obtain ⟨χ, hs, hb⟩ := exists_character_killing_complement ρ p hpM
  obtain ⟨s, hm⟩ := hs (Multiplicative.ofAdd (1 : ZMod p))
  have hm' : χ (SemidirectProduct.inl s.left) = Multiplicative.ofAdd (1 : ZMod p) := by
    calc
      _ = χ (SemidirectProduct.inl s.left * SemidirectProduct.inr s.right) := by
        rw [map_mul, hb, mul_one]
      _ = _ := by rw [SemidirectProduct.inl_left_mul_inr_right]; exact hm
  have hi := inner_roots_mul_centralKernel_le ρ p χ hb s.left hm'
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' p hpQ
  have ht : ∃ v : M ⧸ fixed ρ, v ^ p = 1 ∧ v ≠ 1 :=
    ⟨v, hv ▸ pow_orderOf_eq_one v, fun he => (Fact.out : p.Prime).ne_one
      (hv.symm.trans (by rw [he, orderOf_one]))⟩
  have he : p * rootsCard (B ⧸ centralKernel ρ) p ≤
      rootsCard (MulAut.conj : (M ⋊[ρ] B) →* MulAut (M ⋊[ρ] B)).range p := by
    rw [rootsCard_congr p (innerEquiv ρ)]
    exact prime_mul_rootsCard_le_semidirect_of_nontrivial_roots p (quotientAction ρ) ht
  calc
    p * rootsCard B p ≤ p * (rootsCard (centralKernel ρ) p *
        rootsCard (B ⧸ centralKernel ρ) p) :=
      Nat.mul_le_mul_left p (rootsCard_le_central_quotient p _ (centralKernel_le_center ρ))
    _ = (p * rootsCard (B ⧸ centralKernel ρ) p) * rootsCard (centralKernel ρ) p := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_right _ he).trans hi

end PeriodicAutomorphismSequences
namespace PeriodicAutomorphismSequences
open Subgroup TwoSemidirectCenter TwoRoots
end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup TwoRoots

theorem exists_surjective_character_of_dvd {A : Type*} [CommGroup A] [Finite A]
    (p : ℕ) [Fact p.Prime] (hpA : p ∣ Nat.card A) :
    ∃ χ : A →* Multiplicative (ZMod p), Function.Surjective χ := by
  let L := (powMonoidHom p : A →* A).range
  let q := QuotientGroup.mk' L
  have hL : L ≠ ⊤ := by
    intro h
    have hsur := MonoidHom.range_eq_top.mp h
    have hinj := Finite.injective_iff_surjective.mpr hsur
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hpA
    have hx1 : x ^ p = 1 := hx ▸ pow_orderOf_eq_one x
    have hx' : x = 1 := hinj (hx1.trans (map_one (powMonoidHom p)).symm)
    exact (Fact.out (p := p.Prime)).ne_one (hx.symm.trans (hx' ▸ orderOf_one))
  have hQ : (⊥ : Subgroup (A ⧸ L)) ≠ ⊤ := by
    intro h
    apply hL
    apply eq_top_iff.mpr
    intro x _
    apply (QuotientGroup.eq_one_iff x).mp
    exact Subgroup.mem_bot.mp (h ▸ (show q x ∈ (⊤ : Subgroup (A ⧸ L)) from trivial))
  obtain ⟨l,χ,hl,hs,_⟩ := TwoInvariantCharacter.exists_surjective_prime_character
    (⊥ : Subgroup (A ⧸ L)) hQ
  letI : Fact l.Prime := ⟨hl⟩
  have hlp : l = p := by
    letI : NeZero l := ⟨hl.ne_zero⟩
    obtain ⟨z,hz⟩ := hs (Multiplicative.ofAdd (1 : ZMod l))
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L z
    have hx : (q x) ^ p = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (x ^ p)).mpr ⟨x,rfl⟩
    have hroot : (Multiplicative.ofAdd (1 : ZMod l)) ^ p = 1 := by
      rw [← hz, ← map_pow, hx, map_one]
    have hne : Multiplicative.ofAdd (1 : ZMod l) ≠ 1 := by
      intro h
      exact (one_ne_zero : (1 : ZMod l) ≠ 0) (congrArg Multiplicative.toAdd h)
    have horder : orderOf (Multiplicative.ofAdd (1 : ZMod l)) = l := by
      apply orderOf_eq_prime _ hne
      change l • (1 : ZMod l) = 0
      simp
    exact ((Nat.dvd_prime (Fact.out (p := p.Prime))).mp
      (horder ▸ orderOf_dvd_of_pow_eq_one hroot)).resolve_left hl.ne_one
  subst l
  exact ⟨χ.comp q, hs.comp (QuotientGroup.mk'_surjective L)⟩

instance finiteCentralHom {A C : Type*} [MulOneClass A] [MulOneClass C]
    [Finite A] [Finite C] : Finite (A →* C) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

theorem prime_dvd_hom_iff {A C : Type*} [CommGroup A] [CommGroup C]
    [Finite A] [Finite C] (p : ℕ) [Fact p.Prime] :
    p ∣ Nat.card (A →* C) ↔ p ∣ Nat.card A ∧ p ∣ Nat.card C := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_prime_orderOf_dvd_card' p h
    have hfne : f ≠ 1 := fun he => (Fact.out : p.Prime).ne_one
      (hf.symm.trans (by rw [he, orderOf_one]))
    have hex : ∃ a, f a ≠ 1 := by
      by_contra hn
      push Not at hn
      exact hfne (MonoidHom.ext hn)
    obtain ⟨a, ha⟩ := hex
    have hpow : (f a) ^ p = 1 := by
      have ht := DFunLike.congr_fun (hf ▸ pow_orderOf_eq_one f) a
      exact ht
    have ho : orderOf (f a) = p := orderOf_eq_prime hpow ha
    exact ⟨ho ▸ (orderOf_map_dvd f a).trans (orderOf_dvd_natCard a),
      ho ▸ orderOf_dvd_natCard (f a)⟩
  · rintro ⟨hpA, hpC⟩
    obtain ⟨χ, hs⟩ := exists_surjective_character_of_dvd p hpA
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' p hpC
    let D := (powMonoidHom p : C →* C).ker
    let d : D := ⟨c, show c ^ p = 1 from hc ▸ pow_orderOf_eq_one c⟩
    have hd (x : D) : x ^ p = 1 := Subtype.ext x.property
    let f : A →* C := D.subtype.comp ((TwoCentralShears.cyclicCharacter p hd d).comp χ)
    have hfp : f ^ p = 1 := by
      ext a
      exact congrArg Subtype.val (hd ((TwoCentralShears.cyclicCharacter p hd d) (χ a)))
    have hfne : f ≠ 1 := by
      intro he
      obtain ⟨a, ha⟩ := hs (Multiplicative.ofAdd (1 : ZMod p))
      have h := DFunLike.congr_fun he a
      change ((TwoCentralShears.cyclicCharacter p hd d) (χ a) : C) = 1 at h
      rw [ha, TwoCentralShears.cyclicCharacter_gen] at h
      exact (Fact.out : p.Prime).ne_one (hc.symm.trans (by rw [show c = 1 from h, orderOf_one]))
    exact (orderOf_eq_prime hfp hfne) ▸ orderOf_dvd_natCard f

theorem prime_dvd_centralHom_iff {A N : Type*} [CommGroup A] [Group N]
    [Finite A] [Finite N] [Group.IsNilpotent N] (p : ℕ) [Fact p.Prime] :
    p ∣ Nat.card (A →* center N) ↔ p ∣ Nat.card A ∧ p ∣ Nat.card N := by
  rw [prime_dvd_hom_iff]
  exact and_congr_right (fun _ => ⟨fun h => h.trans (card_subgroup_dvd_card (center N)),
    dvd_card_center_of_nilpotent p⟩)

end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup TwoRoots TwoSemidirectCenter

theorem semidirect_actions_trivial_on_cycle
    {I : Type*} [Fintype I] (s : Equiv.Perm I)
    (M B : I → Type*) [∀ i, CommGroup (M i)] [∀ i, Group (B i)]
    [∀ i, Finite (M i)] [∀ i, Finite (B i)]
    (ρ : ∀ i, B i →* MulAut (M i))
    [∀ i, Group.IsNilpotent (M i ⋊[ρ i] B i)]
    (α : ∀ i, B (s i) ≃* MulAut (M i ⋊[ρ i] B i))
    (hprop : ∀ (p : ℕ), p.Prime → ∀ i,
      p ∣ Nat.card (M i) → p ∣ Nat.card (M (s i))) :
    ∀ i, ρ i = 1 := by
  classical
  intro i
  have hQ : Nat.card (M i ⧸ fixed (ρ i)) = 1 := by
    by_contra hn
    obtain ⟨p, hp, hpQ⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hn
    letI : Fact p.Prime := ⟨hp⟩
    have hsupport (j : I) : (p ∣ Nat.card (M j)) ↔ (p ∣ Nat.card (M (s j))) := by
      have hm := stationary_of_le_successor s (fun j => if p ∣ Nat.card (M j) then 1 else 0)
        (by
          intro j
          by_cases h : p ∣ Nat.card (M j)
          · simp [h, hprop p hp j h]
          · simp [h])
      by_cases h : p ∣ Nat.card (M j)
      · exact iff_of_true h (hprop p hp j h)
      · have h' : ¬ p ∣ Nat.card (M (s j)) := by
          intro h'
          simpa [h, h'] using! hm j
        exact iff_of_false h h'
    let a (j : I) := if p ∣ Nat.card (M j) then rootsCard (B j) p else 0
    have hmono (j : I) : a j ≤ a (s j) := by
      by_cases h : p ∣ Nat.card (M j)
      · simp only [a, ite_eq_left h, ite_eq_left ((hsupport j).mp h)]
        exact (roots_aut_semidirect_ge (ρ j) p h).trans_eq
          (rootsCard_congr p (α j)).symm
      · simp [a, h]
    have he := stationary_of_le_successor s a hmono i
    have hpM : p ∣ Nat.card (M i) := hpQ.trans (card_quotient_dvd_card (fixed (ρ i)))
    simp only [a, ite_eq_left hpM, ite_eq_left ((hsupport i).mp hpM)] at he
    have hstrict := roots_aut_semidirect_ge_prime_mul (ρ i) p hpQ
    rw [← rootsCard_congr p (α i), ← he] at hstrict
    have hp1 : p ≤ 1 := Nat.le_of_mul_le_mul_right
      (by simpa only [one_mul] using! hstrict) (rootsCard_pos (B i) p)
    exact (not_le_of_gt hp.one_lt) hp1
  have hsub : Subsingleton (M i ⧸ fixed (ρ i)) := Finite.card_le_one_iff_subsingleton.mp hQ.le
  ext b m
  have hm : m ∈ fixed (ρ i) :=
    (QuotientGroup.eq_one_iff m).mp (hsub.elim _ _)
  exact (mem_fixed (ρ i) m).mp hm b

def postAction {A N : Type*} [Group A] [Group N] :
    MulAut N →* MulAut (A →* center N) where
  toFun α :=
    { toFun := fun f => (centerCongr α).toMonoidHom.comp f
      invFun := fun f => (centerCongr α.symm).toMonoidHom.comp f
      left_inv := by intro f; ext a; exact α.symm_apply_apply _
      right_inv := by intro f; ext a; exact α.apply_symm_apply _
      map_mul' := by intro f g; ext a; exact α.map_mul _ _ }
  map_one' := by ext f a; rfl
  map_mul' := by intro α β; ext f a; rfl

theorem postAction_trivial_on_cycle {I : Type*} [Fintype I]
    (s : Equiv.Perm I) (A : Type*) [CommGroup A] [Finite A]
    (N : I → Type*) [∀ i, Group (N i)] [∀ i, Finite (N i)]
    [∀ i, Group.IsNilpotent (N i)]
    (α : ∀ i, N (s i) ≃* ((A →* center (N i)) ⋊[postAction] MulAut (N i))) :
    ∀ i, (postAction : MulAut (N i) →* MulAut (A →* center (N i))) = 1 := by
  let M (i : I) := A →* center (N i)
  let B (i : I) := MulAut (N i)
  let ρ (i : I) : B i →* MulAut (M i) := postAction
  letI (i : I) : Group.IsNilpotent (M i ⋊[ρ i] B i) :=
    Group.nilpotent_of_surjective (α i).toMonoidHom (α i).surjective
  apply semidirect_actions_trivial_on_cycle s M B ρ (fun i => MulAut.congr (α i))
  intro p hp i hi
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hpA, _⟩ := (prime_dvd_centralHom_iff (A := A) (N := N i) p).mp hi
  apply (prime_dvd_centralHom_iff (A := A) (N := N (s i)) p).mpr
  refine ⟨hpA, ?_⟩
  let j : M i →* N (s i) := (α i).symm.toMonoidHom.comp SemidirectProduct.inl
  have hj : Function.Injective j := (α i).symm.injective.comp SemidirectProduct.inl_injective
  exact hi.trans (card_dvd_of_injective j hj)

noncomputable def homCycleProduct {I : Type*} [Fintype I]
    (s : Equiv.Perm I) (A : Type*) [CommGroup A] [Finite A]
    (N : I → Type*) [∀ i, Group (N i)] [∀ i, Finite (N i)]
    [∀ i, Group.IsNilpotent (N i)]
    (α : ∀ i, N (s i) ≃* ((A →* center (N i)) ⋊[postAction] MulAut (N i)))
    (i : I) : N (s i) ≃* (A →* center (N i)) × MulAut (N i) := by
  have he := α i
  rw [postAction_trivial_on_cycle s A N α i] at he
  exact he.trans SemidirectProduct.mulEquivProd

end PeriodicAutomorphismSequences

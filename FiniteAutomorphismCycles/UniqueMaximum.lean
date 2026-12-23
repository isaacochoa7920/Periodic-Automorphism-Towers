import FiniteAutomorphismCycles.Detection

/-! Study the action on a unique elementary abelian subgroup of maximum order. -/

open scoped IsMulCommutative

open scoped commutatorElement

namespace MannOdd.UniqueMaximum
open Transport Subgroup
variable {G : Type*} [Group G]

def QuadraticAt (W : Subgroup G) (x : G) : Prop :=
  ∀ w ∈ W, Commute x (x * w * x⁻¹ * w⁻¹)

theorem characteristic_of_unique {p : ℕ} (W : Subgroup G)
    (hW : W ∈ MaximumElementaryAt p G) (hu : Subsingleton (MaximumElementaryAt p G)) :
    W.Characteristic := by
  apply Subgroup.characteristic_iff_map_eq.mpr
  intro a
  exact congrArg Subtype.val (hu.elim (⟨_, maximum_map a hW⟩ : MaximumElementaryAt p G) ⟨W, hW⟩)

open RelativeCocycles

theorem inner_le_relative_of_elementary {p : ℕ} (W : Subgroup G) [W.Normal]
    (hW : IsElementaryAt p W) : W.map MulAut.conj ≤ relativeGroup W p := by
  have hcenter : elementaryCenter W p = W :=
    le_antisymm (elementaryCenter_le W p)
      (fun x hx ↦ ⟨hx, fun y hy ↦ hW.2 x hx y hy, hW.1 x hx⟩)
  have h := relativeGroup_inf_innerImage W W p le_rfl (elementaryCenter_le W p) hW.1
  rw [hcenter] at h
  exact inf_eq_right.mp h

theorem card_relative_times_center [Finite G] {p : ℕ} (W : Subgroup G) [W.Normal]
    (hW : W ∈ MaximumElementaryAt p G) :
    Nat.card (relativeGroup W p) * Nat.card (elementaryCenter (⊤ : Subgroup G) p) =
      Nat.card W * Nat.card (crossedH1 (quotientAction W p)) := by
  have h := card_relative_sup_innerImage W W p le_rfl (elementaryCenter_le W p) hW.1.1
  rwa [sup_eq_left.mpr (inner_le_relative_of_elementary W hW.1),
    Nat.card_congr (StrictTransport.centerPartEquiv W hW)] at h

section Representation
variable {P : Type} [Group P]

theorem action_square_zero_of_quadratic (W : Subgroup P) [W.Normal] (p : ℕ)
    (x : P) (hq : QuadraticAt W x) :
    ((relativeRepresentation W p).ρ ((QuotientGroup.mk' W) x) - 1) ^ 2 = 0 := by
  classical
  let q := (QuotientGroup.mk' W) x
  let a := quotientAction W p q
  apply LinearMap.ext
  intro v
  let w := Additive.toMul (show Additive (elementaryCenter W p) from v)
  change a (a w / w) / (a w / w) = 1
  apply div_eq_one.mpr
  apply Subtype.ext
  change x * ((x * w.val * x⁻¹) / w.val) * x⁻¹ = (x * w.val * x⁻¹) / w.val
  rw [div_eq_mul_inv]
  exact mul_inv_eq_iff_eq_mul.mpr (hq w.val w.property.1)

end Representation
end MannOdd.UniqueMaximum

namespace MannOdd.UniqueMaximum
open Subgroup Transport RelativeCocycles
variable {G : Type*} [Group G]

theorem exists_central_prime_order [Finite G] (p : ℕ) [Fact p.Prime]
    (hG : IsPGroup p G) (K : Subgroup G) [K.Normal] (hk : K ≠ ⊥) :
    ∃ z : G, z ∈ K ∧ z ∈ center G ∧ orderOf z = p := by
  classical
  letI : MulAction G K := MulAction.compHom K (MulAut.conjNormal (H := K))
  have hd := (hG.to_subgroup K).card_eq_or_dvd.resolve_left
    ((Subgroup.one_lt_card_iff_ne_bot K).mpr hk).ne'
  have h1 : (1 : K) ∈ MulAction.fixedPoints G K := fun g ↦ (MulAut.conjNormal g).map_one
  obtain ⟨b, hb, hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hd h1
  let L := K ⊓ center G
  have hbL : b.val ∈ L := by
    refine ⟨b.2, Subgroup.mem_center_iff.mpr (fun g ↦ ?_)⟩
    have h := congrArg Subtype.val (hb g)
    exact mul_inv_eq_iff_eq_mul.mp h
  have hnL : L ≠ ⊥ := by
    intro h
    rw [h] at hbL
    exact hne (Subtype.ext (show b.val = 1 from hbL).symm)
  have hl := (hG.to_subgroup L).card_eq_or_dvd.resolve_left
    ((Subgroup.one_lt_card_iff_ne_bot L).mpr hnL).ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hl
  exact ⟨z.1, z.2.1, z.2.2, (Subgroup.orderOf_coe z).trans hz⟩

end MannOdd.UniqueMaximum

namespace MannOdd.Outer
section Iteration
variable {A M : Type*} [Group A] [AddCommGroup M]

def embed (ι : Multiplicative M →* A) (x : M) : A :=
  ι (Multiplicative.ofAdd x)

@[simp] theorem embed_zero (ι : Multiplicative M →* A) : embed ι 0 = 1 :=
  ι.map_one

theorem embed_add (ι : Multiplicative M →* A) (x y : M) :
    embed ι (x + y) = embed ι x * embed ι y :=
  ι.map_mul _ _

theorem lift_pow_apply (ι : Multiplicative M →* A) (S : MulAut A)
    (L : M →+ M) (d : A → M)
    (hS : ∀ a, S a = embed ι (d a) * a)
    (hM : ∀ m, S (embed ι m) = embed ι (m + L m))
    (hL : ∀ m, L (L m) = 0) (n : ℕ) (a : A) :
    (S ^ n) a = embed ι (n • d a + n.choose 2 • L (d a)) * a := by
  have step (m : M) :
      S (embed ι m * a) = embed ι (m + L m + d a) * a := by
    rw [map_mul, hM, hS a, embed_add ι (m + L m) (d a), mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, step]
    apply congrArg (fun z : M => embed ι z * a)
    simp only [map_add, map_nsmul, hL, nsmul_zero, add_zero, Nat.choose_succ_succ,
      Nat.choose_one_right, add_nsmul, succ_nsmul]
    abel

theorem lift_pow_prime (ι : Multiplicative M →* A) (S : MulAut A)
    (L : M →+ M) (d : A → M)
    (hS : ∀ a, S a = embed ι (d a) * a)
    (hM : ∀ m, S (embed ι m) = embed ι (m + L m))
    (hL : ∀ m, L (L m) = 0) {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    (hExp : ∀ m : M, p • m = 0) : S ^ p = 1 := by
  obtain ⟨k, hk⟩ := hp.dvd_choose_self (by decide : (2 : ℕ) ≠ 0) hp₂
  ext a
  rw [lift_pow_apply ι S L d hS hM hL, MulAut.one_apply, hExp, hk, mul_nsmul, hExp]
  simp

end Iteration
section Pencil
variable {k M B : Type*} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup B] [Module k B] [FiniteDimensional k B]
end Pencil
section KernelInversion
variable {A : Type*} [Group A]
end KernelInversion
section CrossedLifts
variable {A Q M k : Type*} [Group A] [Group Q] [Field k] [AddCommGroup M] [Module k M]
variable (χ : A →* Q) (ι : Multiplicative M →* A) (ρ : Q →* (M →ₗ[k] M))
variable (hconj : ∀ a m, embed ι (ρ (χ a) m) = a * embed ι m * a⁻¹)
variable (d : Q → M) (hd : ∀ x y, d (x * y) = d x + ρ x (d y))
end CrossedLifts
section CyclicRestriction
variable {A Q M : Type*} [Group A] [Group Q] [AddCommGroup M] {p : ℕ}
    [Fact p.Prime] [Module (ZMod p) M]
variable (χ : A →* Q) (ι : Multiplicative M →* A)
    (ρ : Q →* (M →ₗ[ZMod p] M))
    (hconj : ∀ a m, embed ι (ρ (χ a) m) = a * embed ι m * a⁻¹)
    (hincl : Function.Injective ι)
    (d : Q → M) (hd : ∀ x y, d (x * y) = d x + ρ x (d y))
end CyclicRestriction
section ActualOuterClasses
open RelativeCocycles OuterQuotient
variable {A Q M : Type*} [Group A] [Group Q] [AddCommGroup M] {p : ℕ}
    [Fact p.Prime] [Module (ZMod p) M]
end ActualOuterClasses
end MannOdd.Outer

namespace MannOdd.ElementaryEnlargement
open RelativeCocycles Transport Subgroup
variable {P : Type*} [Group P]

theorem enlargement (p : ℕ) (hp : p.Prime) (hodd : 2 < p) (W : Subgroup P) [W.Normal]
    (b : Monoid.End (elementaryCenter W p))
    (hbSq : ∀ w, b (b w) = 1) (hb : ∃ w, b w ≠ 1)
    (hkill : ∀ d : cocycles (quotientAction W p), ∀ q, b (d.val q) = 1)
    (β : MulAut P)
    (hdisp : ∀ g : P, β g * g⁻¹ ∈ elementaryCenter W p)
    (hres : ∀ w : elementaryCenter W p, β w.val = (w * b w).val) :
    IsElementaryAt p (relativeGroup W p ⊔ zpowers β) ∧
      relativeGroup W p < relativeGroup W p ⊔ zpowers β := by
  let B := elementaryCenter W p
  let d (g : P) : Additive B := Additive.ofMul ⟨β g * g⁻¹, hdisp g⟩
  have hpow : β ^ p = 1 := by
    apply Outer.lift_pow_prime (A := P) (M := Additive B) B.subtype β b.toAdditive d
    · intro g
      change β g = (β g * g⁻¹) * g
      group
    · exact hres
    · exact hbSq
    · exact hp
    · exact hodd
    · intro w
      change w.toMul ^ p = 1
      exact Subtype.ext w.toMul.property.2.2
  have hbase (g : P) : (QuotientGroup.mk' W) (β g) = (QuotientGroup.mk' W) g := by
    have hk := (QuotientGroup.eq_one_iff _).mpr (elementaryCenter_le W p (hdisp g))
    change (QuotientGroup.mk' W) (β g * g⁻¹) = 1 at hk
    rw [map_mul, map_inv, mul_inv_eq_one] at hk
    exact hk
  have hcomm (a : MulAut P) (ha : a ∈ relativeGroup W p) : Commute β a := by
    obtain ⟨c, rfl⟩ := ha
    apply DFunLike.ext
    intro g
    change β ((c.val ((QuotientGroup.mk' W) g)).val * g) =
      (c.val ((QuotientGroup.mk' W) (β g))).val * β g
    rw [map_mul, hres, hkill, mul_one, hbase]
  have hnot : β ∉ relativeGroup W p := by
    intro hβ
    obtain ⟨w, hw⟩ := hb
    have hf := ((mem_relativeGroup_iff W p β).mp hβ).1 w.val w.property.1
    have he : w * b w = w := Subtype.ext ((hres w).symm.trans hf)
    exact hw (mul_left_cancel (he.trans (mul_one w).symm))
  have hcyc : IsElementaryAt p (zpowers β) := by
    rw [zpowers_eq_closure]
    apply StrictTransport.elementary_closure
    · rintro _ (rfl : _ = _)
      exact hpow
    · rintro _ (rfl : _ = _) _ (rfl : _ = _)
      rfl
  refine ⟨StrictTransport.elementary_sup_of_commuting
      ⟨fun _ ha ↦ relativeGroup_pow_eq_one W p ha, fun _ ha _ hc ↦ (relativeGroup_commute W p ha hc).eq⟩
      hcyc ?_, lt_of_le_of_ne le_sup_left ?_⟩
  · rintro a ha _ ⟨n, rfl⟩
    exact (hcomm a ha).symm.zpow_right n
  · intro he
    exact hnot (he.ge (Subgroup.mem_sup_right (Subgroup.mem_zpowers β)))

end MannOdd.ElementaryEnlargement

namespace MannOdd.ScalarShears
section Linear
variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Nontrivial V] [Nontrivial W]
end Linear
variable {p : ℕ} [Fact p.Prime]
section ActualShears
open PeriodicAutomorphismSequences.Elementary MannOdd.CentralCharacters Subgroup
variable (p : ℕ) {G H : Type*} [Group G] [Group H]

def mapHead (f : G →* H) : modPAbelianization p G →* modPAbelianization p H :=
  let t := (modPProjection p H).comp f
  let t' := t.codRestrict (pTorsion p (modPAbelianization p H)) (fun x => modP_pow p H (t x))
  (pTorsion p (modPAbelianization p H)).subtype.comp (elementaryLift p t')

@[simp] theorem mapHead_projection (f : G →* H) (g : G) :
    mapHead p f (modPProjection p G g) = modPProjection p H (f g) := rfl

def headAction (G : Type*) [Group G] :
    MulAut G →* Module.End (ZMod p) (Additive (modPAbelianization p G)) where
  toFun a := (mapHead p a.toMonoidHom).toAdditive.toZModLinearMap p
  map_one' := by
    apply LinearMap.ext
    intro v
    obtain ⟨g, hg⟩ := modPProjection_surjective p G v.toMul
    change mapHead p _ v.toMul = v.toMul
    rw [← hg]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    obtain ⟨g, hg⟩ := modPProjection_surjective p G v.toMul
    change mapHead p _ v.toMul = mapHead p _ (mapHead p _ v.toMul)
    rw [← hg]
    rfl

def mapCentralTorsion (a : MulAut G) :
    pTorsion p (center G) →* pTorsion p (center G) :=
  let t := (centerCongr a).toMonoidHom.comp (pTorsion p (center G)).subtype
  t.codRestrict _ (fun z => by
    change (centerCongr a z.val) ^ p = 1
    rw [← map_pow, show z.val ^ p = 1 from z.property, map_one])

def torsionAction (G : Type*) [Group G] :
    MulAut G →* Module.End (ZMod p) (Additive (pTorsion p (center G))) where
  toFun a := (mapCentralTorsion p a).toAdditive.toZModLinearMap p
  map_one' := by
    apply LinearMap.ext
    intro v
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    rfl

def includeTorsion (G : Type*) [Group G] : pTorsion p (center G) →* G :=
  (center G).subtype.comp (pTorsion p (center G)).subtype

end ActualShears
section DisplacementNorm
variable {B : Type*} [AddCommGroup B] {p : ℕ} [Fact p.Prime]

theorem p_multiple_is_p_sq_multiple (hodd : 2 < p) (D : AddMonoid.End B)
    (hD : ∀ x, ∃ y, D x = p • y)
    (hnorm : ∀ x, ∑ i ∈ Finset.range p, ((1 + D : AddMonoid.End B) ^ i) x = 0)
    (x : B) : ∃ y : B, p • x = (p * p) • y := by
  let N := (nsmulAddMonoidHom (α := B) (p * p)).range
  let π := QuotientAddGroup.mk' N
  have hpp (y : B) : π ((p * p) • y) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨y, rfl⟩
  have hpD (y : B) : p • π (D y) = 0 := by
    obtain ⟨z, hz⟩ := hD y
    rw [hz, ← map_nsmul, ← mul_nsmul]
    exact hpp z
  have hDD (y : B) : π (D (D y)) = 0 := by
    obtain ⟨z, hz⟩ := hD y
    rw [hz, map_nsmul, map_nsmul]
    exact hpD z
  let F := (1 + D : AddMonoid.End B)
  have hfixed (k : ℕ) : π (D ((F ^ k) x)) = π (D x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change π (D (((F ^ k) x) + D ((F ^ k) x))) = _
      rw [map_add, map_add, hDD, add_zero, ih]
  have hlin (k : ℕ) : π ((F ^ k) x) = π x + k • π (D x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change π (((F ^ k) x) + D ((F ^ k) x)) = _
      rw [map_add, ih, hfixed, succ_nsmul, add_assoc]
  have htri : p ∣ ∑ i ∈ Finset.range p, i := by
    have hd : p ∣ (∑ i ∈ Finset.range p, i) * 2 := by
      rw [Finset.sum_range_id_mul_two]
      exact dvd_mul_right p _
    exact ((Fact.out : p.Prime).dvd_mul.mp hd).resolve_right
      (fun h => (Nat.not_le_of_gt hodd) (Nat.le_of_dvd (by decide : 0 < 2) h))
  obtain ⟨k, hk⟩ := htri
  have hzero := congrArg π (hnorm x)
  change π (∑ i ∈ Finset.range p, (F ^ i) x) = π 0 at hzero
  rw [map_zero, map_sum] at hzero
  simp only [hlin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    Finset.sum_nsmul_assoc, hk] at hzero
  rw [mul_nsmul, hpD, nsmul_zero, add_zero, ← map_nsmul] at hzero
  obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff _).1 hzero
  exact ⟨y, hy.symm⟩

theorem p_exponent_of_norm (hodd : 2 < p) (D : AddMonoid.End B)
    (hD : ∀ x, ∃ y, D x = p • y)
    (hnorm : ∀ x, ∑ i ∈ Finset.range p, ((1 + D : AddMonoid.End B) ^ i) x = 0)
    (k : ℕ) (hk : ∀ x : B, p ^ k • x = 0) : ∀ x : B, p • x = 0 := by
  intro x
  have he (n : ℕ) : ∃ z : B, p • x = p ^ n • (p • z) := by
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨w, hw⟩ := p_multiple_is_p_sq_multiple hodd D hD hnorm z
      refine ⟨w, ?_⟩
      rw [hz, hw, pow_succ, ← mul_nsmul, ← mul_nsmul]
      congr 1
      ac_rfl
  obtain ⟨z, hz⟩ := he k
  exact hz.trans (hk (p • z))

end DisplacementNorm
section CentralDisp
open PeriodicAutomorphismSequences.Elementary MannOdd.CentralCharacters MannOdd.OuterQuotient Subgroup
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

omit [Fact p.Prime] in

theorem character_on_head_kernel {B : Type*} [CommGroup B] (f : G →* B)
    (x : G) (hx : modPProjection p G x = 1) :
    ∃ y : B, f x = y ^ p := by
  let N := (powMonoidHom p : B →* B).range
  let π := QuotientGroup.mk' N
  let t := π.comp f
  have hpow (c : B ⧸ N) : c ^ p = 1 := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N c
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 ⟨b, rfl⟩
  let t' := t.codRestrict (pTorsion p (B ⧸ N)) (fun g => hpow (t g))
  have ht : elementaryLift p t' (modPProjection p G x) = 1 := by rw [hx, map_one]
  have ht' : π (f x) = 1 := congrArg Subtype.val ht
  obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff _).1 ht'
  exact ⟨y, hy.symm⟩

theorem centralDisplacement_pow_eq_one [Finite G] (hG : IsPGroup p G) (hodd : 2 < p)
    (a : MulAut G) (ha : a ^ p = 1)
    (hc : a ∈ Subgroup.centralizer (innerAut G : Set (MulAut G)))
    (hhead : ∀ g, modPProjection p G (a g) = modPProjection p G g)
    (g : G) : centralDisplacement a hc g ^ p = 1 := by
  let d := centralDisplacement a hc
  let B := d.range
  let j := (center G).subtype.comp B.subtype
  let δ := d.rangeRestrict
  let D : AddMonoid.End (Additive B) := (δ.comp j).toAdditive
  let F := (1 + D : AddMonoid.End (Additive B))
  have hd (y : G) : a y = j (δ y) * y := by
    change a y = a y * y⁻¹ * y
    group
  have hj (x : B) : modPProjection p G (j x) = 1 := by
    obtain ⟨y, rfl⟩ := MonoidHom.rangeRestrict_surjective d x
    change modPProjection p G (a y * y⁻¹) = 1
    rw [map_mul, map_inv, hhead, mul_inv_cancel]
  have hD (x : Additive B) : ∃ y, D x = p • y := by
    obtain ⟨y, hy⟩ := character_on_head_kernel δ (j x.toMul) (hj x.toMul)
    exact ⟨Additive.ofMul y, hy⟩
  have hδ (y : G) : Additive.ofMul (δ (a y)) = F (Additive.ofMul (δ y)) := by
    rw [hd y, map_mul]
    change δ (j (δ y)) * δ y = δ y * δ (j (δ y))
    exact mul_comm _ _
  have hiter (n : ℕ) (y : G) : Additive.ofMul (δ ((a ^ n) y)) =
      (F ^ n) (Additive.ofMul (δ y)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change Additive.ofMul (δ (a ((a ^ n) y))) = F ((F ^ n) (Additive.ofMul (δ y)))
      rw [hδ, ih]
  have hm (n : ℕ) (y : G) : (a ^ n) y =
      j (Additive.toMul (∑ i ∈ Finset.range n, (F ^ i) (Additive.ofMul (δ y)))) * y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, hd, Finset.sum_range_succ]
      let s := (∑ i ∈ Finset.range n, (F ^ i) (Additive.ofMul (δ y))).toMul
      let w := ((F ^ n) (Additive.ofMul (δ y))).toMul
      change j (δ ((a ^ n) y)) * (a ^ n) y = j (s * w) * y
      calc
        j (δ ((a ^ n) y)) * (a ^ n) y = j w * (j s * y) :=
          congrArg₂ (· * ·) (congrArg j (congrArg Additive.toMul (hiter n y))) ih
        _ = j (s * w) * y := by rw [← mul_assoc, ← map_mul, mul_comm w s]
  have hnorm (x : Additive B) : ∑ i ∈ Finset.range p, (F ^ i) x = 0 := by
    obtain ⟨y, hy⟩ := MonoidHom.rangeRestrict_surjective d x.toMul
    have hi := hm p y
    rw [ha, MulAut.one_apply] at hi
    have hzero : j ((∑ i ∈ Finset.range p, (F ^ i) (Additive.ofMul (δ y))).toMul) = 1 :=
      mul_right_cancel (hi.symm.trans (one_mul y).symm)
    have hji : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
    have hy' : Additive.ofMul (δ y) = x := congrArg Additive.ofMul hy
    rw [← hy']
    exact hji (hzero.trans j.map_one.symm)
  obtain ⟨k, hk⟩ := ((hG.to_subgroup (center G)).to_subgroup B).exists_card_eq
  have hk' (x : Additive B) : p ^ k • x = 0 := by
    change x.toMul ^ p ^ k = 1
    rw [← hk]
    exact pow_card_eq_one'
  have h := p_exponent_of_norm hodd D hD hnorm k hk' (Additive.ofMul (δ g))
  exact congrArg Subtype.val (show (δ g) ^ p = 1 from h)

end CentralDisp
section FixedSubgroups
open PeriodicAutomorphismSequences.Elementary MannOdd.CentralCharacters MannOdd.OuterQuotient
  MannOdd.RelativeCocycles Subgroup
variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

def elementaryTopEquivTorsion (G : Type*) [Group G] (p : ℕ) :
    elementaryCenter (⊤ : Subgroup G) p ≃ pTorsion p (center G) where
  toFun z :=
    ⟨⟨z.val, mem_center_iff.mpr (fun g => (z.property.2.1 g (mem_top _)).eq.symm)⟩,
      Subtype.ext z.property.2.2⟩
  invFun z :=
    ⟨z.val.val, mem_top _, fun g _ => (mem_center_iff.mp z.val.property g).symm,
      congrArg Subtype.val (show z.val ^ p = 1 from z.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end FixedSubgroups
end MannOdd.ScalarShears

namespace MannOdd.CyclicFactor
open CategoryTheory groupCohomology ExtensionFactors Restriction Subgroup
open Module
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [Group E]
variable {A : Rep (ZMod p) Q} (S : GroupExtension (Multiplicative A) E Q)

private theorem coord_inl_mul (s : S.Section) (w : A) (x : E) :
    coordinate S s (inlA S w * x) = w + coordinate S s x := by
  apply S.inl_injective
  change inlA S (coordinate S s (inlA S w * x)) = inlA S (w + coordinate S s x)
  rw [inl_coordinate, inlA_add, inl_coordinate, map_mul, S.rightHom_inl, one_mul]
  group

private theorem trivial_on_zpowers {K H : Type} [CommRing K] [Group H] {V : Rep K H}
    (z : H) (hz : V.ρ z = 1) (t : zpowers z) : V.ρ t.val = 1 := by
  have hk : z ∈ V.ρ.asGroupHom.ker := Units.ext ((V.ρ.asGroupHom_apply z).trans hz)
  have h := (Subgroup.zpowers_le.mpr hk) t.property
  exact (V.ρ.asGroupHom_apply t.val).symm.trans (congrArg Units.val h)

theorem lift_power_invariant (act : CompatibleAction S) (z : Q) (hcen : z ∈ center Q)
    (horder : orderOf z = p) (htriv : A.ρ z = 1) (x : E) (hx : S.rightHom x = z) :
    ∃ w : A, inlA S w = x ^ p ∧ w ∈ A.ρ.invariants := by
  have hxk : x ^ p ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, hx, ← horder, pow_orderOf_eq_one]
  obtain ⟨v, hv⟩ := hxk
  refine ⟨v.toAdd, hv, fun q ↦ ?_⟩
  obtain ⟨y, rfl⟩ := S.rightHom_surjective q
  have hkey : y * x * y⁻¹ * x⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv,
      map_inv, hx, Subgroup.mem_center_iff.mp hcen (S.rightHom y)]
    group
  obtain ⟨u, hu⟩ := hkey
  have he : y * x * y⁻¹ = S.inl u * x := by rw [hu]; group
  have hc : Commute (S.inl u) x := by
    have h := act x u.toAdd
    rw [hx, htriv, one_apply_eq_self] at h
    exact (mul_inv_eq_iff_eq_mul.mp h.symm).symm
  have hexp : u ^ p = 1 := by
    change p • u.toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have hpwr := congrArg (fun a : E ↦ a ^ p) he
  change (MulAut.conj y x) ^ p = (S.inl u * x) ^ p at hpwr
  rw [← map_pow, hc.mul_pow, ← map_pow, hexp, map_one, one_mul] at hpwr
  apply S.inl_injective
  change inlA S (A.ρ (S.rightHom y) v.toAdd) = S.inl v
  rw [act, hv]
  change y * S.inl v * y⁻¹ = x ^ p
  rw [hv]
  exact hpwr

theorem restricted_coboundary (act : CompatibleAction S) (s : S.Section) (b : A ⟶ A)
    (z : Q) (horder : orderOf z = p) (htriv : A.ρ z = 1) (x : E) (hx : S.rightHom x = z)
    (w : A) (hw : inlA S w = x ^ p) (hb : b.hom w = 0) :
    (fun q : zpowers z × zpowers z ↦ (pushFactor S act s b).val (q.1.val,q.2.val))
      ∈ coboundaries₂ (restrictRep (zpowers z).subtype A) := by
  classical
  let n (a : zpowers z) : ℤ := a.2.choose
  have hn (a : zpowers z) : z ^ n a = a.val := a.2.choose_spec
  let f (m : ℤ) := b.hom (coordinate S s (x ^ m))
  have periodic (i j : ℤ) (hij : z ^ i = z ^ j) : f i = f j := by
    have hmod := (zpow_eq_zpow_iff_modEq.mp hij).dvd
    rw [horder] at hmod
    obtain ⟨t, ht⟩ := hmod
    have hshift : j = (p : ℤ) * t + i := by omega
    have hxpow : x ^ j = inlA S (t • w) * x ^ i := by
      rw [hshift, zpow_add, zpow_mul, zpow_natCast, ← hw]
      exact congrArg (fun y : E ↦ y * x ^ i)
        (S.inl.map_zpow (Multiplicative.ofAdd w) t).symm
    change _ = b.hom (coordinate S s (x ^ j))
    rw [hxpow, coord_inl_mul, map_add, map_zsmul, hb, zsmul_zero, zero_add]
  let primitive (a : zpowers z) := -f (n a)
  refine ⟨primitive, ?_⟩
  funext q
  rcases q with ⟨a,c⟩
  have ha : S.rightHom (x ^ n a) = a.val := by rw [map_zpow, hx, hn]
  have hc : S.rightHom (x ^ n c) = c.val := by rw [map_zpow, hx, hn]
  have hadd := congrArg b.hom (coordinate_mul S act s (x ^ n a) (x ^ n c))
  rw [ha, hc, trivial_on_zpowers z htriv a, one_apply_eq_self, ← zpow_add, map_add, map_add] at hadd
  have hper : f (n a + n c) = f (n (a*c)) := by
    apply periodic
    rw [zpow_add, hn, hn, hn]
    rfl
  change A.ρ a.val (-f (n c)) - (-f (n (a*c))) + (-f (n a)) =
    b.hom (factor S s a.val c.val)
  rw [trivial_on_zpowers z htriv a, one_apply_eq_self, ← hper]
  change f (n a + n c) = f (n a) + f (n c) + b.hom (factor S s a.val c.val) at hadd
  rw [hadd]
  abel

theorem pushFactor_class_zero [Finite Q] [FiniteDimensional (ZMod p) A] (hQ : IsPGroup p Q)
    (act : CompatibleAction S) (s : S.Section) (b : A ⟶ A)
    (hbinv : ∀ v ∈ A.ρ.invariants, b.hom v = 0)
    (hbound : finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants)
    (z : Q) (hcen : z ∈ center Q) (horder : orderOf z = p) (htriv : A.ρ z = 1) :
    H2π A (pushFactor S act s b) = 0 := by
  obtain ⟨x, hx⟩ := S.rightHom_surjective z
  obtain ⟨w, hw, hinv⟩ := lift_power_invariant S act z hcen horder htriv x hx
  have hc := restricted_coboundary S act s b z horder htriv x hx w hw (hbinv w hinv)
  have hi := DegreeTwoDetection.prime_H2restriction_injective_of_trivial hQ A hbound z horder htriv
  apply hi
  rw [map_zero]
  exact DegreeTwoDetection.H2restriction_π_eq_zero_of_coboundary A (zpowers z) _ hc

end MannOdd.CyclicFactor

namespace MannOdd.Thompson
open RelativeCocycles Transport Module groupCohomology
variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

noncomputable abbrev thompsonRep (p : ℕ) (G : Type) [Group G] :=
  relativeRepresentation (thompson p G) p

omit hp in
theorem centralRoots_le_thompson : elementaryCenter (⊤ : Subgroup G) p ≤ thompson p G := by
  obtain ⟨E, hE⟩ := maximum_nonempty (G := G) p
  exact (StrictTransport.elementaryCenter_le_maximum hE le_top).trans (maximum_le hE)

end MannOdd.Thompson

namespace MannOdd.RelativeRestriction
open Module MannOdd.RelativeCocycles MannOdd.StrictTransport MannOdd.Transport
open scoped BigOperators
section FixedCodimension
universe u
variable {k G : Type u} [Field k] [Group G]

noncomputable abbrev motion (A : Rep k G) (g : G) : A →ₗ[k] A := A.ρ g - LinearMap.id

private def fixingSubgroup (A : Rep k G) (v : A) : Subgroup G where
  carrier := {g | A.ρ g v = v}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change A.ρ x v = v at hx
    change A.ρ y v = v at hy
    change A.ρ (x * y) v = v
    rw [map_mul, mul_apply_eq_comp, hy, hx]
  inv_mem' := by
    intro x hx
    change A.ρ x v = v at hx
    change A.ρ x⁻¹ v = v
    calc
      A.ρ x⁻¹ v = A.ρ x⁻¹ (A.ρ x v) := congrArg (A.ρ x⁻¹) hx.symm
      _ = A.ρ (x⁻¹ * x) v := by rw [map_mul, mul_apply_eq_comp]
      _ = v := by simp

theorem dimension_le_fixed_add_generator_motions (A : Rep k G) [FiniteDimensional k A]
    {m b : ℕ} (g : Fin m → G) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (hb : ∀ i, finrank k (LinearMap.range (motion A (g i))) ≤ b) :
    finrank k A ≤ finrank k A.ρ.invariants + m * b := by
  let L := LinearMap.pi fun i => (motion A (g i)).rangeRestrict
  have hk : LinearMap.ker L = A.ρ.invariants := by
    ext v
    change L v = 0 ↔ ∀ x, A.ρ x v = v
    constructor
    · intro h
      have hle : (⊤ : Subgroup G) ≤ fixingSubgroup A v := by
        rw [← hgen]
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨i, rfl⟩
        have he := congrArg Subtype.val (congrFun h i)
        change A.ρ (g i) v - v = 0 at he
        exact sub_eq_zero.mp he
      exact fun x => hle (Subgroup.mem_top x)
    · intro h
      funext i
      apply Subtype.ext
      exact sub_eq_zero.mpr (h (g i))
  have hc : finrank k (LinearMap.range L) ≤ m * b := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi_fintype]
    calc
      ∑ i : Fin m, finrank k (LinearMap.range (motion A (g i))) ≤ ∑ _ : Fin m, b :=
        Finset.sum_le_sum fun i _ => hb i
      _ = m * b := by simp
  have hr := L.finrank_range_add_finrank_ker
  rw [hk] at hr
  omega

end FixedCodimension
section RelativeOrder
variable {P : Type} [Group P] [Finite P]

private theorem card_primeModule (p : ℕ) [Fact p.Prime] (V : Type)
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] :
    Nat.card V = p ^ finrank (ZMod p) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

omit [Finite P] in

theorem card_quotient_image_mul_inf (X E : Subgroup P) [X.Normal] :
    Nat.card (E.map (QuotientGroup.mk' X)) * Nat.card ↥(E ⊓ X) = Nat.card E := by
  let f := (QuotientGroup.mk' X).comp E.subtype
  have hk : f.ker = X.subgroupOf E := by
    ext x
    exact QuotientGroup.eq_one_iff x.val
  have hR : f.range = E.map (QuotientGroup.mk' X) := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hR, hk,
    ← Subgroup.inf_subgroupOf_left X E,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show E ⊓ X ≤ E from inf_le_left)).toEquiv] at hc
  exact hc.symm

theorem motion_card_mul_intersection_le (p : ℕ) [Fact p.Prime] (X E : Subgroup P) [X.Normal]
    (hE : IsElementaryAt p E) (g : P) (hg : g ∈ E) :
    Nat.card (LinearMap.range (motion (relativeRepresentation X p) (QuotientGroup.mk' X g))) *
      Nat.card ↥(elementaryCenter X p ⊓ E) ≤ Nat.card (elementaryCenter X p) := by
  let A := relativeRepresentation X p
  let L := motion A (QuotientGroup.mk' X g)
  have hker : Nat.card ↥(elementaryCenter X p ⊓ E) ≤ Nat.card (LinearMap.ker L) := by
    let i : ↥(elementaryCenter X p ⊓ E) → LinearMap.ker L := fun v =>
      ⟨Additive.ofMul (⟨v.val, v.property.1⟩ : elementaryCenter X p), by
        apply sub_eq_zero.mpr
        change quotientAction X p (QuotientGroup.mk' X g) ⟨v.val, v.property.1⟩ =
          ⟨v.val, v.property.1⟩
        apply Subtype.ext
        change g * v.val * g⁻¹ = v.val
        rw [hE.2 g hg v.val v.property.2]
        simp [mul_assoc]⟩
    apply Nat.card_le_card_of_injective i
    intro x y h
    exact Subtype.ext (congrArg (fun z : LinearMap.ker L =>
      (Additive.toMul (z.val : A) : elementaryCenter X p).val) h)
  refine (Nat.mul_le_mul_left (Nat.card (LinearMap.range L)) hker).trans_eq ?_
  change _ = Nat.card A
  rw [card_primeModule p (LinearMap.range L), card_primeModule p (LinearMap.ker L),
    card_primeModule p A, ← pow_add, L.finrank_range_add_finrank_ker]

noncomputable def cohomologicalExcess (X : Subgroup P) [X.Normal] (p : ℕ) [Fact p.Prime] : ℕ :=
  finrank (ZMod p) (groupCohomology.H1 (relativeRepresentation X p)) -
    finrank (ZMod p) (relativeRepresentation X p).ρ.invariants

end RelativeOrder
end MannOdd.RelativeRestriction

namespace MannOdd.SimultaneousInversion
variable {G : Type*} [Group G]

theorem collect_zpowers (x y c : G) (h : y * x = c * (x * y))
    (hx : Commute c x) (hy : Commute c y) (a b : ℤ) :
    y ^ a * x ^ b = c ^ (a * b) * (x ^ b * y ^ a) := by
  have hs : SemiconjBy x y (c⁻¹ * y) := by
    change x * y = c⁻¹ * y * x
    rw [mul_assoc, h, inv_mul_cancel_left]
  have hsa := hs.zpow_right a
  change x * y ^ a = (c⁻¹ * y) ^ a * x at hsa
  rw [hy.inv_left.mul_zpow] at hsa
  have ht : SemiconjBy (y ^ a) x (c ^ a * x) := by
    change y ^ a * x = c ^ a * x * y ^ a
    rw [mul_assoc, hsa, inv_zpow]
    group
  have htb := ht.zpow_right b
  change y ^ a * x ^ b = (c ^ a * x) ^ b * y ^ a at htb
  rwa [(hx.zpow_left a).mul_zpow, ← zpow_mul, mul_assoc] at htb

theorem collect_mul (x y c : G) (h : y * x = c * (x * y))
    (hx : Commute c x) (hy : Commute c y) (a b u v : ℤ) (k l : G)
    (hkx : Commute k x) (hky : Commute k y) :
    (x ^ a * y ^ b * k) * (x ^ u * y ^ v * l) =
      x ^ (a + u) * y ^ (b + v) * (c ^ (b * u) * (k * l)) := by
  have hk := (hkx.zpow_right u).mul_right (hky.zpow_right v)
  have hc := (((hx.zpow_right u).mul_right (hy.zpow_right b)).mul_right (hy.zpow_right v)).zpow_left (b * u)
  calc
    _ = x ^ a * y ^ b * (k * (x ^ u * y ^ v)) * l := by group
    _ = x ^ a * (y ^ b * x ^ u) * y ^ v * (k * l) := by rw [hk.eq]; group
    _ = x ^ a * (c ^ (b * u) * (x ^ u * y ^ b * y ^ v)) * (k * l) := by
      rw [collect_zpowers x y c h hx hy]; group
    _ = _ := by rw [hc.eq, zpow_add, zpow_add]; group

private def pairedWords (x y : G) (K : Subgroup G) : Set (G × G) :=
  {z | ∃ (a b : ℤ) (k : G), k ∈ K ∧
    z = (x ^ a * y ^ b * k, x ^ (-a) * y ^ (-b) * k)}

private theorem paired_one (x y : G) (K : Subgroup G) : (1 : G × G) ∈ pairedWords x y K :=
  ⟨0, 0, 1, K.one_mem, by ext <;> simp⟩

private theorem paired_mul (x y c : G) (K : Subgroup G) (hc : c ∈ K)
    (h : y * x = c * (x * y)) (hcx : ∀ k ∈ K, Commute k x) (hcy : ∀ k ∈ K, Commute k y)
    {z w : G × G} (hz : z ∈ pairedWords x y K) (hw : w ∈ pairedWords x y K) :
    z * w ∈ pairedWords x y K := by
  obtain ⟨a, b, k, hk, rfl⟩ := hz
  obtain ⟨u, v, l, hl, rfl⟩ := hw
  refine ⟨a + u, b + v, c ^ (b * u) * (k * l),
    K.mul_mem (K.zpow_mem hc _) (K.mul_mem hk hl), ?_⟩
  apply Prod.ext
  · exact collect_mul x y c h (hcx c hc) (hcy c hc) a b u v k l (hcx k hk) (hcy k hk)
  · simpa only [neg_add_rev, neg_mul_neg, add_comm] using!
      collect_mul x y c h (hcx c hc) (hcy c hc) (-a) (-b) (-u) (-v) k l (hcx k hk) (hcy k hk)

private def graph [Finite G] (x y c : G) (K : Subgroup G) (hc : c ∈ K)
    (h : y * x = c * (x * y)) (hcx : ∀ k ∈ K, Commute k x) (hcy : ∀ k ∈ K, Commute k y) :
    Subgroup (G × G) :=
  let E : Submonoid (G × G) :=
    { carrier := pairedWords x y K
      one_mem' := paired_one x y K
      mul_mem' := paired_mul x y c K hc h hcx hcy }
  { E with
    inv_mem' := by
      intro z hz
      have hn : 1 ≤ orderOf z := orderOf_pos z
      have hs : orderOf z - 1 + 1 = orderOf z := Nat.sub_add_cancel hn
      have heq : z ^ (orderOf z - 1) = z⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, hs, pow_orderOf_eq_one]
      exact heq ▸ E.pow_mem hz _ }

theorem exists_simultaneous_inversion [Finite G] (x y c : G) (K : Subgroup G)
    (hc : c ∈ K) (h : y * x = c * (x * y))
    (hcx : ∀ k ∈ K, Commute k x) (hcy : ∀ k ∈ K, Commute k y)
    (hgen : Subgroup.closure (insert x (insert y (K : Set G))) = ⊤)
    (hsep : ∀ a b : ℤ, x ^ a * y ^ b ∈ K → x ^ a = 1 ∧ y ^ b = 1) :
    ∃ S : MulAut G, S ^ 2 = 1 ∧ S x = x⁻¹ ∧ S y = y⁻¹ ∧ ∀ k ∈ K, S k = k := by
  let R := graph x y c K hc h hcx hcy
  let f : R →* G := (MonoidHom.fst G G).comp R.subtype
  have hxx : (x, x⁻¹) ∈ R := ⟨1, 0, 1, K.one_mem, by simp⟩
  have hyy : (y, y⁻¹) ∈ R := ⟨0, 1, 1, K.one_mem, by simp⟩
  have hkk (k : G) (hk : k ∈ K) : (k, k) ∈ R := ⟨0, 0, k, hk, by simp⟩
  have hsurj : Function.Surjective f := by
    apply (MonoidHom.range_eq_top).mp
    apply top_unique
    rw [← hgen]
    apply (Subgroup.closure_le _).mpr
    intro z hz
    rcases hz with (rfl | rfl | hz)
    · exact ⟨⟨_, hxx⟩, rfl⟩
    · exact ⟨⟨_, hyy⟩, rfl⟩
    · exact ⟨⟨_, hkk z hz⟩, rfl⟩
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).2
    rintro ⟨⟨z, w⟩, hr⟩ h1
    change z = 1 at h1
    subst z
    obtain ⟨a, b, k, hk, heq⟩ := hr
    have hfst : 1 = x ^ a * y ^ b * k := congrArg Prod.fst heq
    have hsnd : w = x ^ (-a) * y ^ (-b) * k := congrArg Prod.snd heq
    have hk' : x ^ a * y ^ b = k⁻¹ := eq_inv_of_mul_eq_one_left hfst.symm
    obtain ⟨hx, hy⟩ := hsep a b (hk' ▸ K.inv_mem hk)
    have hkone : k = 1 := by simpa only [hx, hy, one_mul] using! hfst.symm
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simpa only [zpow_neg, hx, hy, inv_one, one_mul, hkone] using! hsnd
  let E := MulEquiv.ofBijective f ⟨hinj, hsurj⟩
  let α : G →* G := ((MonoidHom.snd G G).comp R.subtype).comp E.symm.toMonoidHom
  have hval {z w : G} (hw : (z, w) ∈ R) : α z = w :=
    congrArg (fun t : R => t.1.2) (E.symm_apply_apply ⟨(z,w), hw⟩)
  have hflip {z w : G} (hz : (z, w) ∈ R) : (w, z) ∈ R := by
    obtain ⟨a, b, k, hk, hh⟩ := hz
    refine ⟨-a, -b, k, hk, ?_⟩
    simpa only [neg_neg] using! congrArg Prod.swap hh
  have hinv (z : G) : α (α z) = z := by
    let u := E.symm z
    have hz : u.1.1 = z := E.apply_symm_apply z
    have hu : (z, α z) ∈ R := by
      change (z, u.1.2) ∈ R
      rw [← hz]
      exact u.property
    exact hval (hflip hu)
  let S := MulEquiv.ofBijective α (Function.Involutive.bijective hinv)
  refine ⟨S, ?_, hval hxx, hval hyy, fun k hk => hval (hkk k hk)⟩
  ext g
  exact hinv g

section PrimeQuotient
variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

theorem separate_powers (π : G →* Multiplicative V) (K : Subgroup G) (hK : K ≤ π.ker)
    (x y : G) (hx : x ^ p = 1) (hy : y ^ p = 1)
    (hi : LinearIndependent (ZMod p) ![(π x).toAdd, (π y).toAdd])
    (a b : ℤ) (hab : x ^ a * y ^ b ∈ K) : x ^ a = 1 ∧ y ^ b = 1 := by
  have h := congrArg Multiplicative.toAdd (show π (x ^ a * y ^ b) = 1 from hK hab)
  simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, toAdd_one] at h
  let f : Fin 2 → ZMod p := ![(a : ZMod p), (b : ZMod p)]
  have hs : ∑ i, f i • ![(π x).toAdd, (π y).toAdd] i = 0 := by
    rw [Fin.sum_univ_two]
    change (a : ZMod p) • (π x).toAdd + (b : ZMod p) • (π y).toAdd = 0
    simpa only [Int.cast_smul_eq_zsmul] using! h
  have hf := Fintype.linearIndependent_iff.mp hi f hs
  obtain ⟨s, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (hf 0)
  obtain ⟨t, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp (hf 1)
  simp only [zpow_mul, zpow_natCast, hx, hy, one_zpow, and_self]

theorem independent_pair_involution [Finite G] (hp₂ : 2 < p)
    (π : G →* Multiplicative V) (K : Subgroup G) (hK : K ≤ π.ker)
    (x y : G) (hx : x ^ p = 1) (hy : y ^ p = 1)
    (hi : LinearIndependent (ZMod p) ![(π x).toAdd, (π y).toAdd])
    (hcomm : ⁅y, x⁆ ∈ K) (hcx : ∀ k ∈ K, Commute k x) (hcy : ∀ k ∈ K, Commute k y)
    (hgen : Subgroup.closure (insert x (insert y (K : Set G))) = ⊤) :
    ∃ S : MulAut G, orderOf S = 2 ∧ S x = x⁻¹ ∧ S y = y⁻¹ ∧ ∀ k ∈ K, S k = k := by
  have hcollect : y * x = ⁅y, x⁆ * (x * y) := by rw [commutatorElement_def]; group
  obtain ⟨S, hS, hSx, hSy, hSK⟩ := exists_simultaneous_inversion x y _ K hcomm hcollect hcx hcy
    hgen (separate_powers π K hK x y hx hy hi)
  refine ⟨S, orderOf_eq_prime hS ?_, hSx, hSy, hSK⟩
  intro he
  have hxx : x = x⁻¹ := by simpa only [he, MulAut.one_apply] using! hSx
  have htwo : x ^ 2 = 1 := by
    calc
      x ^ 2 = x * x := pow_two x
      _ = x * x⁻¹ := congrArg (fun z => x * z) hxx
      _ = 1 := mul_inv_cancel x
  have hxn : x ≠ 1 := by
    intro h1
    have hnon := hi.ne_zero (0 : Fin 2)
    apply hnon
    change (π x).toAdd = 0
    rw [h1, map_one]
    rfl
  have hd := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one htwo)
  rw [orderOf_eq_prime hx hxn] at hd
  omega

theorem closure_pair_ker (π : G →* Multiplicative V) (x y : G)
    (hdim : Module.finrank (ZMod p) V = 2)
    (hi : LinearIndependent (ZMod p) ![(π x).toAdd, (π y).toAdd]) :
    Subgroup.closure (insert x (insert y (π.ker : Set G))) = ⊤ := by
  let S := Subgroup.closure (insert x (insert y (π.ker : Set G)))
  let B := basisOfLinearIndependentOfCardEqFinrank hi (by simpa using! hdim.symm)
  have hB : ⇑B = ![(π x).toAdd, (π y).toAdd] := by
    exact coe_basisOfLinearIndependentOfCardEqFinrank hi _
  have hx : x ∈ S := Subgroup.subset_closure (Set.mem_insert x _)
  have hy : y ∈ S := Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_insert y _))
  have hker : π.ker ≤ S := fun _ hz =>
    Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y hz))
  apply top_unique
  intro g _
  let a := B.repr (π g).toAdd 0
  let b := B.repr (π g).toAdd 1
  let t := x ^ a.val * y ^ b.val
  have hπ : π t = π g := by
    apply Multiplicative.toAdd.injective
    have h := B.sum_repr (π g).toAdd
    rw [Fin.sum_univ_two, hB] at h
    change a • (π x).toAdd + b • (π y).toAdd = (π g).toAdd at h
    simp only [t, map_mul, map_pow, toAdd_mul, toAdd_pow,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    exact h
  have hk : t⁻¹ * g ∈ π.ker := by
    change π (t⁻¹ * g) = 1
    rw [map_mul, map_inv, hπ, inv_mul_cancel]
  have ht : t ∈ S := S.mul_mem (S.pow_mem hx _) (S.pow_mem hy _)
  simpa only [mul_inv_cancel_left] using! S.mul_mem ht (hker hk)

theorem rank_two_kernel_obstruction [Finite G] (hAut : Odd (Nat.card (MulAut G)))
    (hp₂ : 2 < p) (π : G →* Multiplicative V) (x y : G)
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hdim : Module.finrank (ZMod p) V = 2)
    (hi : LinearIndependent (ZMod p) ![(π x).toAdd, (π y).toAdd])
    (hcx : ∀ k ∈ π.ker, Commute k x) (hcy : ∀ k ∈ π.ker, Commute k y) : False := by
  have hc : ⁅y, x⁆ ∈ π.ker := by
    change π ⁅y, x⁆ = 1
    rw [map_commutatorElement]
    exact (Commute.all _ _).commutator_eq
  obtain ⟨S, hS, _⟩ := independent_pair_involution hp₂ π π.ker le_rfl x y hx hy hi hc hcx hcy
    (closure_pair_ker π x y hdim hi)
  have hd := orderOf_dvd_natCard S
  rw [hS] at hd
  obtain ⟨n, hn⟩ := hAut
  omega

end PrimeQuotient
end MannOdd.SimultaneousInversion

namespace MannOdd.CommonLine
open Subgroup Transport RelativeCocycles StrictTransport OuterQuotient
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

def CommonImage (p : ℕ) (X : Subgroup G) [X.Normal] : Prop :=
  ∀ E ∈ MaximumElementaryAt p G, ∀ F ∈ MaximumElementaryAt p G,
    E.map (QuotientGroup.mk' X) ≠ ⊥ → F.map (QuotientGroup.mk' X) ≠ ⊥ →
    E.map (QuotientGroup.mk' X) = F.map (QuotientGroup.mk' X)

theorem root_mem_of_common_image (X : Subgroup G) [X.Normal]
    (hB : ∀ E ∈ MaximumElementaryAt p G, elementaryCenter X p ≤ E)
    (hline : CommonImage p X)
    (hbound : ∀ E ∈ MaximumElementaryAt p G, Nat.card (E.map (QuotientGroup.mk' X)) ≤ p)
    (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G)
    (x : G) (hxp : x ^ p = 1) (hcomm : ∀ k ∈ X, Commute x k) : x ∈ E := by
  by_cases hxX : x ∈ X
  · exact hB E hE ⟨hxX, hcomm, hxp⟩
  let q := QuotientGroup.mk' X
  have hx1 : q x ≠ 1 := fun h => hxX ((QuotientGroup.eq_one_iff x).1 h)
  have hxord : orderOf (q x) = p := orderOf_eq_prime
    (by rw [← map_pow, hxp, map_one]) hx1
  by_cases hE0 : E.map q = ⊥
  · have hEX : E ≤ X := by simpa only [q, QuotientGroup.ker_mk'] using! ((Subgroup.map_eq_bot_iff E).mp hE0)
    exact mem_maximum_of_commuting hE hxp (fun y hy => hcomm y (hEX hy))
  let C := E ⊓ X
  let F := zpowers x ⊔ C
  have hC0 : C.map q = ⊥ := by
    apply (Subgroup.map_eq_bot_iff C).mpr
    rw [QuotientGroup.ker_mk']
    exact inf_le_right
  have hFmap : F.map q = zpowers (q x) := by
    change (zpowers x ⊔ C).map q = _
    rw [Subgroup.map_sup, hC0, sup_bot_eq, MonoidHom.map_zpowers]
  have hpF : Nat.card (F.map q) = p := by rw [hFmap, Nat.card_zpowers, hxord]
  have heF : IsElementaryAt p F := by
    apply elementary_sup_of_commuting
    · constructor
      · rintro _ ⟨n, rfl⟩
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxp, one_zpow]
      · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
        exact (((Commute.refl x).zpow_left n).zpow_right m).eq
    · exact ⟨fun y hy => hE.1.1 y hy.1, fun y hy z hz => hE.1.2 y hy.1 z hz.1⟩
    · rintro _ ⟨n, rfl⟩ y hy
      exact (hcomm y hy.2).zpow_left n
  have hCle : C ≤ F ⊓ X := le_inf le_sup_right inf_le_right
  have hmax : F ∈ MaximumElementaryAt p G := by
    refine ⟨heF, fun T hT => (hE.2 T hT).trans ?_⟩
    rw [← RelativeRestriction.card_quotient_image_mul_inf X E,
      ← RelativeRestriction.card_quotient_image_mul_inf X F]
    exact Nat.mul_le_mul (hpF ▸ hbound E hE) (Subgroup.card_le_of_le hCle)
  have hF0 : F.map q ≠ ⊥ := by rw [hFmap]; exact mt zpowers_eq_bot.mp hx1
  have hEline := (hline E hE F hmax hE0 hF0).trans hFmap
  apply mem_maximum_of_commuting hE hxp
  intro y hy
  have hym : q y ∈ zpowers (q x) := hEline ▸ Subgroup.mem_map_of_mem q hy
  obtain ⟨n, hn⟩ := hym
  change q x ^ n = q y at hn
  have hk : (x ^ n)⁻¹ * y ∈ X := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ((x ^ n)⁻¹ * y) = 1
    rw [map_mul, map_inv, map_zpow, hn, inv_mul_cancel]
  simpa only [mul_inv_cancel_left] using
    ((Commute.refl x).zpow_right n).mul_right (hcomm _ hk)

omit [Finite G] in

theorem conj_mem_centralizer_iff (x : G) :
    MulAut.conj x ∈ Subgroup.centralizer (innerAut G : Set (MulAut G)) ↔
      x ∈ upperCentralSeries G 2 := by
  rw [mem_centralizer_inner_iff, mem_upperCentralSeries_succ_iff,
    upperCentralSeries_one]
  rfl

omit [Finite G] hp in

theorem central_commutator_pow (x y : G) (hxp : x ^ p = 1)
    (hc : ⁅x, y⁆ ∈ Subgroup.center G) : ⁅x, y⁆ ^ p = 1 := by
  let c := ⁅x, y⁆
  have h (z : G) : Commute c z := (Subgroup.mem_center_iff.mp hc z).symm
  have hm : x * y = c * (y * x) := by dsimp [c, commutatorElement_def]; group
  have hh := SimultaneousInversion.collect_zpowers y x c hm (h y) (h x) (p : ℤ) 1
  simp only [zpow_natCast, zpow_one, mul_one, hxp, one_mul] at hh
  exact mul_right_cancel ((one_mul y).trans hh) |>.symm

theorem zTwo_root_centralizes_frattini (x : G) (hz : x ∈ upperCentralSeries G 2)
    (hxp : x ^ p = 1) : ∀ y ∈ frattini G, Commute x y := by
  have hα := (conj_mem_centralizer_iff x).2 hz
  let D := centralDisplacement (MulAut.conj x) hα
  have hex (y : G) : D y ^ p = 1 := by
    apply Subtype.ext
    exact central_commutator_pow x y hxp (D y).property
  let f := D.codRestrict (PeriodicAutomorphismSequences.Elementary.pTorsion p (Subgroup.center G)) hex
  intro y hy
  have h : PeriodicAutomorphismSequences.Elementary.elementaryLift p f (PeriodicAutomorphismSequences.Elementary.modPProjection p G y) = 1 := by
    rw [show PeriodicAutomorphismSequences.Elementary.modPProjection p G y = 1 from frattini_le_modP_ker hy, map_one]
  have h' : x * y * x⁻¹ * y⁻¹ = 1 := congrArg (fun z : PeriodicAutomorphismSequences.Elementary.pTorsion p (Subgroup.center G) => (z.val : G)) h
  exact commutatorElement_eq_one_iff_commute.mp h'

omit [Finite G] in

theorem power_of_central_commutator (x y c : G) (h : y * x = c * (x * y))
    (hc : c ∈ Subgroup.center G) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * c ^ (n.choose 2) := by
  have hcx : Commute c x := (Subgroup.mem_center_iff.mp hc x).symm
  have hcy : Commute c y := (Subgroup.mem_center_iff.mp hc y).symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    have hh := SimultaneousInversion.collect_mul x y c h hcx hcy (n : ℤ) n 1 1
      (c ^ n.choose 2) 1 (hcx.pow_left _) (hcy.pow_left _)
    simpa only [zpow_one, mul_one, ← Nat.cast_add_one, zpow_natCast, ← pow_add] using! hh

omit [Finite G] in

theorem difference_pow_eq_one (hp₂ : 2 < p) (x y : G) (hx : x ^ p = 1) (hy : y ^ p = 1)
    (hz : x * y⁻¹ ∈ upperCentralSeries G 2) : (x * y⁻¹) ^ p = 1 := by
  let c := ⁅y⁻¹, x⁆
  have hc : c ∈ Subgroup.center G := by
    have hh := (mem_upperCentralSeries_succ_iff.mp hz) y⁻¹
    rw [upperCentralSeries_one] at hh
    have heq : c = ((x * y⁻¹) * y⁻¹ * (x * y⁻¹)⁻¹ * (y⁻¹)⁻¹)⁻¹ := by
      dsimp [c, commutatorElement_def]; group
    rw [heq]
    exact (Subgroup.center G).inv_mem hh
  have hh : y⁻¹ * x = c * (x * y⁻¹) := by dsimp [c, commutatorElement_def]; group
  have hyp : (y⁻¹) ^ p = 1 := by rw [inv_pow, hy, inv_one]
  have hcp : c ^ p = 1 := central_commutator_pow y⁻¹ x hyp hc
  obtain ⟨t, ht⟩ := hp.out.dvd_choose_self (by decide : 2 ≠ 0) hp₂
  rw [power_of_central_commutator x y⁻¹ c hh hc, hx, hyp, ht, pow_mul, hcp, one_pow, one_mul, one_mul]

omit [Finite G] in

theorem actorProduct_reflects_le (hp₂ : 2 < p) (D : Subgroup (MulAut G))
    (hD : D ≤ Subgroup.centralizer (innerAut G : Set (MulAut G)))
    (hroots : ∀ K ∈ MaximumElementaryAt p G, ∀ z : G,
      z ∈ upperCentralSeries G 2 → z ^ p = 1 → z ∈ K)
    {E K : Subgroup G} (hE : IsElementaryAt p E) (hK : K ∈ MaximumElementaryAt p G)
    (hle : D ⊔ E.map MulAut.conj ≤ D ⊔ K.map MulAut.conj) : E ≤ K := by
  intro x hx
  have hmem : MulAut.conj x ∈ D ⊔ K.map MulAut.conj :=
    hle (Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ hx))
  have hc : ∀ d ∈ D, ∀ t ∈ K.map MulAut.conj, Commute d t := by
    rintro d hd _ ⟨y, _, rfl⟩
    exact (Subgroup.mem_centralizer_iff.mp (hD hd) _ ⟨y, rfl⟩).symm
  change MulAut.conj x ∈ ((D ⊔ K.map MulAut.conj : Subgroup (MulAut G)) : Set _) at hmem
  rw [coe_sup_of_commuting D _ hc] at hmem
  obtain ⟨a, ha, _, ⟨y, hy, rfl⟩, he⟩ := hmem
  have hzD : MulAut.conj (x * y⁻¹) ∈ D := by
    rw [map_mul, map_inv, ← he, mul_assoc, mul_inv_cancel, mul_one]
    exact ha
  have hz := (conj_mem_centralizer_iff (x * y⁻¹)).1 (hD hzD)
  have hk := hroots K hK _ hz (difference_pow_eq_one hp₂ x y (hE.1 x hx) (hK.1.1 y hy) hz)
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using! K.mul_mem hk hy

end MannOdd.CommonLine

namespace MannOdd.LocalNormalizer
open Subgroup PeriodicAutomorphismSequences.Elementary MannOdd.ScalarShears MannOdd.OuterQuotient
variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

theorem cyclic_aut_displacement [IsCyclic G] (hodd : 2 < p) (hG : IsPGroup p G)
    (b : MulAut G) (hb : b ^ p = 1) (x : G) : (b x * x⁻¹) ^ p = 1 := by
  letI := IsCyclic.commGroup (α := G)
  obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨r, hr⟩ := (mem_powers_iff_mem_zpowers).2 (hy (b y))
  have hpow (z : G) : b z = z ^ r := by
    obtain ⟨k, rfl⟩ := (mem_powers_iff_mem_zpowers).2 (hy z)
    rw [map_pow, ← hr, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hscalar : headAction p G b = (r : ZMod p) • 1 := by
    apply LinearMap.ext
    intro v
    obtain ⟨g, hg⟩ := modPProjection_surjective p G v.toMul
    change mapHead p b.toMonoidHom v.toMul = ((r : ZMod p) • v).toMul
    rw [Nat.cast_smul_eq_nsmul]
    change mapHead p b.toMonoidHom v.toMul = v.toMul ^ r
    rw [← hg, mapHead_projection]
    change modPProjection p G (b g) = _
    rw [hpow, map_pow]
  have hT : (headAction p G b) ^ p = 1 := by rw [← map_pow, hb, map_one]
  rw [hscalar, smul_pow, one_pow, ZMod.pow_card] at hT
  have hhead (g : G) : modPProjection p G (b g) = modPProjection p G g :=
    LinearMap.congr_fun (hscalar.trans hT) (Additive.ofMul (modPProjection p G g))
  have hc : b ∈ Subgroup.centralizer (innerAut G : Set (MulAut G)) :=
    (mem_centralizer_inner_iff _).2 (fun g => mem_center_iff.mpr (fun z => mul_comm _ _))
  exact congrArg Subtype.val (centralDisplacement_pow_eq_one hG hodd b hb hc hhead x)

theorem root_in_prime_subgroup [IsCyclic G] (C : Subgroup G) (hC : Nat.card C = p)
    {x : G} (hx : x ^ p = 1) : x ∈ C := by
  letI := IsCyclic.commGroup (α := G)
  let R := (powMonoidHom p : G →* G).ker
  have hle : C ≤ R := by
    intro c hc
    have h := pow_card_eq_one' (x := (⟨c,hc⟩ : C))
    rw [hC] at h
    exact congrArg Subtype.val h
  obtain ⟨r, he⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic R)
  have he' : Nat.card R ≤ Nat.card C := by
    rw [← he, hC]
    exact Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one (show r ^ p = 1 from Subtype.ext r.property))
  exact (Subgroup.eq_of_le_of_card_ge hle he').symm ▸ (show x ∈ R from hx)

theorem normalizer_lift (hG : IsPGroup p G) (H : Subgroup G) (hH : H ≠ ⊤) :
    ∃ t : (Subgroup.normalizer H), t.val ∉ H ∧ t.val ^ p ∈ H := by
  letI := hG.isNilpotent
  have hlt := Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.mpr hH)
  obtain ⟨x, hx, hxH⟩ := exists_mem_notMem_of_lt hlt
  let N := Subgroup.normalizer (H : Set G)
  let K := H.subgroupOf N
  let π := QuotientGroup.mk' K
  haveI : Nontrivial (N ⧸ K) := nontrivial_of_ne (π ⟨x,hx⟩) 1
    (fun h => hxH ((QuotientGroup.eq_one_iff (N := K) (⟨x,hx⟩ : N)).1 h))
  have hP := (hG.to_subgroup N).to_quotient K
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' p
    (hP.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective K b
  change orderOf (π t) = p at hb
  refine ⟨t, ?_, ?_⟩
  · intro ht
    have h1 : π t = 1 := (QuotientGroup.eq_one_iff _).2 ht
    exact hp.out.ne_one (by simpa only [h1, orderOf_one] using! hb.symm)
  · change t ^ p ∈ K
    apply (QuotientGroup.eq_one_iff (N := K) (t ^ p)).1
    change π (t ^ p) = 1
    rw [map_pow, ← hb, pow_orderOf_eq_one]

theorem normalizer_displacement_mem (hodd : 2 < p) (hG : IsPGroup p G)
    (C H : Subgroup G) [IsCyclic H] (hCH : C ≤ H) (hC : Nat.card C = p)
    (t : (Subgroup.normalizer H)) (ht : t.val ^ p ∈ H) (h : H) :
    t.val * h.val * t.val⁻¹ * h.val⁻¹ ∈ C := by
  let a := H.normalizerMonoidHom t
  have hα : a ^ p = 1 := by
    change (H.normalizerMonoidHom t) ^ p = 1
    rw [← map_pow]
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    change t.val ^ p * u.val * (t.val ^ p)⁻¹ = u.val
    exact mul_inv_eq_iff_eq_mul.mpr (congrArg Subtype.val (mul_comm (⟨t.val ^ p, ht⟩ : H) u))
  have hdp := cyclic_aut_displacement hodd (hG.to_subgroup H) a hα h
  have hcard : Nat.card (C.subgroupOf H) = p :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCH).toEquiv).trans hC
  exact root_in_prime_subgroup (C.subgroupOf H) hcard hdp

theorem root_or_generator [IsCyclic G] (hG : IsPGroup p G) (z : G) :
    (∃ w : G, w ^ p = z) ∨ zpowers z = ⊤ := by
  obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨r, hr⟩ := mem_powers_iff_mem_zpowers.2 (hy z)
  change y ^ r = z at hr
  by_cases hpr : p ∣ r
  · obtain ⟨k, rfl⟩ := hpr
    exact Or.inl ⟨y ^ k, by rw [← pow_mul, Nat.mul_comm, hr]⟩
  · obtain ⟨n, hn⟩ := (IsPGroup.iff_orderOf.mp hG) y
    have hcop : (orderOf y).Coprime r := hn ▸ (hp.out.coprime_iff_not_dvd.mpr hpr).pow_left n
    apply Or.inr
    apply ((zpowers z).card_eq_iff_eq_top).1
    rw [Nat.card_zpowers, ← hr, hcop.orderOf_pow]
    exact orderOf_eq_card_of_forall_mem_zpowers hy

omit [Finite G] in
private theorem ne_top_of_cyclic (hn : ¬ IsCyclic G) (H : Subgroup G) [IsCyclic H] : H ≠ ⊤ := by
  intro htop
  apply hn
  exact isCyclic_of_surjective H.subtype (fun x => ⟨⟨x, htop ▸ mem_top x⟩, rfl⟩)

theorem order_p_outside_central (hodd : 2 < p) (hG : IsPGroup p G) (hn : ¬IsCyclic G)
    (C : Subgroup G) (hc : C ≤ center G) (hC : Nat.card C = p) :
    ∃ a : G, orderOf a = p ∧ a ∉ C := by
  classical
  let S : Set (Subgroup G) := {H | C ≤ H ∧ IsCyclic H}
  obtain ⟨H, hmax⟩ := (Set.toFinite S).exists_maximal
    ⟨C, le_rfl, isCyclic_of_prime_card hC⟩
  have hCH : C ≤ H := hmax.1.1
  letI : IsCyclic H := hmax.1.2
  obtain ⟨t, ht, htp⟩ := normalizer_lift hG H (ne_top_of_cyclic hn H)
  let b : H := ⟨t.val ^ p, htp⟩
  have hnot : zpowers b ≠ ⊤ := by
    intro hgen
    let L := zpowers t.val
    have hHL : H ≤ L := by
      intro x hx
      have hx' : (⟨x,hx⟩ : H) ∈ zpowers b := hgen ▸ mem_top _
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hx'
      have hpL : b.val ∈ L := L.pow_mem (mem_zpowers t.val) p
      have hk' : b.val ^ k = x := congrArg Subtype.val hk
      rw [← hk']
      exact L.zpow_mem hpL k
    have he : H = L := hmax.eq_of_le ⟨hCH.trans hHL, L.isCyclic_iff_exists_zpowers_eq.mpr ⟨t.val, rfl⟩⟩ hHL
    exact ht (show t.val ∈ H from he.ge (mem_zpowers t.val))
  obtain ⟨z, hz⟩ := (root_or_generator (hG.to_subgroup H) b).resolve_right hnot
  let w := z⁻¹
  have hw : w.val ^ p = (t.val ^ p)⁻¹ := by
    change z.val⁻¹ ^ p = (t.val ^ p)⁻¹
    rw [inv_pow, show z.val ^ p = t.val ^ p from congrArg Subtype.val hz]
  let c := t.val * w.val * t.val⁻¹ * w.val⁻¹
  have hc' : c ∈ C := normalizer_displacement_mem hodd hG C H hCH hC t htp w
  have hcp : c ^ p = 1 := congrArg Subtype.val
    (pow_card_eq_one' (x := (⟨c,hc'⟩ : C)) |> fun e => hC ▸ e)
  have hcomp : t.val * w.val = c * (w.val * t.val) := by dsimp [c]; group
  obtain ⟨k, hk⟩ := hp.out.dvd_choose_self (by decide : 2 ≠ 0) hodd
  have harr : (w.val * t.val) ^ p = 1 := by
    rw [MannOdd.CommonLine.power_of_central_commutator w.val t.val c hcomp (hc hc') p,
      hw, hk, pow_mul, hcp, one_pow, inv_mul_cancel, one_mul]
  have hout : w.val * t.val ∉ C := by
    intro hint
    exact ht ((H.mul_mem_cancel_left w.property).mp (hCH hint))
  have hne : w.val * t.val ≠ 1 := fun he => hout (he ▸ C.one_mem)
  exact ⟨_, ((Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one harr)).resolve_left
    (fun h => hne (orderOf_eq_one_iff.mp h)), hout⟩

theorem order_p_commuting_mod_central (hodd : 2 < p) (hG : IsPGroup p G) (hn : ¬IsCyclic G)
    (C : Subgroup G) (hc : C ≤ center G) (hC : Nat.card C = p) (x : G) :
    ∃ a : G, orderOf a = p ∧ a ∉ C ∧ a * x * a⁻¹ * x⁻¹ ∈ C := by
  letI : C.Normal := ⟨fun c hcC q => by
    rw [Subgroup.mem_center_iff.mp (hc hcC) q, mul_inv_cancel_right]
    exact hcC⟩
  let π := QuotientGroup.mk' C
  let H := (Subgroup.centralizer ({π x} : Set (G ⧸ C))).comap π
  have hx : x ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hCH : C ≤ H := by
    intro g hg
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [show π g = 1 from (QuotientGroup.eq_one_iff _).2 hg]
    exact Commute.one_left _
  have hnon : ¬IsCyclic H := by
    intro hcyc
    letI := hcyc
    obtain ⟨t, ht, ht'⟩ := normalizer_lift hG H (ne_top_of_cyclic hn H)
    have hmem := normalizer_displacement_mem hodd hG C H hCH hC t ht' ⟨x, hx⟩
    have hquot : π (t.val * x * t.val⁻¹ * x⁻¹) = 1 := (QuotientGroup.eq_one_iff _).2 hmem
    simp only [map_mul, map_inv, mul_inv_eq_iff_eq_mul, one_mul] at hquot
    exact ht (Subgroup.mem_centralizer_singleton_iff.mpr hquot)
  have hc' : C.subgroupOf H ≤ center H := by
    intro c hmem
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Subgroup.mem_center_iff.mp (hc hmem) y.val)
  have hC' : Nat.card (C.subgroupOf H) = p :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCH).toEquiv).trans hC
  obtain ⟨a, ha, hout⟩ := order_p_outside_central hodd (hG.to_subgroup H) hnon (C.subgroupOf H) hc' hC'
  refine ⟨a.val, (Subgroup.orderOf_coe a).trans ha, hout, ?_⟩
  apply (QuotientGroup.eq_one_iff (N := C) _).1
  change π (a.val * x * a.val⁻¹ * x⁻¹) = 1
  simp only [map_mul, map_inv, mul_inv_eq_iff_eq_mul, one_mul]
  exact Subgroup.mem_centralizer_singleton_iff.mp a.property

end MannOdd.LocalNormalizer

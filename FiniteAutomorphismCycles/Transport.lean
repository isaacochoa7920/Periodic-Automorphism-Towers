import FiniteAutomorphismCycles.Cohomology
import FiniteAutomorphismCycles.PrimeActions

/-! Transport elementary subgroups and crossed homomorphisms through group actions. -/

open scoped IsMulCommutative

namespace MannOdd.Dimension

theorem defect_eq_one {q t δ : Nat} (hq : 2 < q) (hδ : 0 < δ)
    (lower : q * δ ≤ t) (upper : t ≤ q + 2) : δ = 1 := by
  apply Classical.byContradiction
  intro h
  have htwo : 2 ≤ δ := by omega
  have hmul := Nat.mul_le_mul_left q htwo
  omega

theorem center_rank_le_two {q t u h cok dQ : Nat}
    (hq : 2 < q) (hdQ : 2 ≤ dQ) (hpos : h < u)
    (hexact : t = q * (u - h) + cok)
    (hupper : t ≤ q + 2) (htop : h ≤ cok)
    (generators : cok = h → h * dQ ≤ u) :
    u - h = 1 ∧ cok ≤ 2 ∧ h ≤ 1 ∧ u ≤ 2 := by
  have hδ := defect_eq_one (δ := u - h) hq (by omega) (by omega) hupper
  rw [hδ, Nat.mul_one] at hexact
  have hc : cok ≤ 2 := by omega
  have hh : h ≤ 1 := by
    apply Classical.byContradiction
    intro hnot
    have htwo : h = 2 := by omega
    have hgen := generators (by omega)
    rw [htwo] at hgen
    omega
  exact ⟨hδ, hc, hh, by omega⟩

end MannOdd.Dimension

namespace TwoRoots

theorem card_gt_one_of_nontrivial_pgroup {G : Type*} [CommGroup G] [Finite G]
    [Nontrivial G] {p : ℕ} [hp : Fact p.Prime] (hg : IsPGroup p G) : 1 < rootsCard G p := by
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p
    (hg.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  let a : Roots G p := ⟨z, hz ▸ pow_orderOf_eq_one z⟩
  let b : Roots G p := ⟨1, one_pow p⟩
  have hne : a ≠ b := by
    intro he
    have hv : z = 1 := congrArg Subtype.val he
    exact hp.out.ne_one (by simpa [hv] using! hz.symm)
  letI : Nontrivial (Roots G p) := ⟨⟨a, b, hne⟩⟩
  exact Finite.one_lt_card

end TwoRoots
namespace MannOdd.Transport
variable {G : Type*} [Group G]

def KilledBy (p : ℕ) (H : Subgroup G) : Prop :=
  ∀ x ∈ H, x ^ p = 1

def IsElementaryAt (p : ℕ) (H : Subgroup G) : Prop :=
  KilledBy p H ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x

def MaximumElementaryAt (p : ℕ) (G : Type*) [Group G] : Set (Subgroup G) :=
  {H | IsElementaryAt p H ∧
    ∀ K : Subgroup G, IsElementaryAt p K → Nat.card K ≤ Nat.card H}

theorem killedBy_map {p : ℕ} {H : Subgroup G} (hH : KilledBy p H)
    {K : Type*} [Group K] (f : G →* K) : KilledBy p (H.map f) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [← map_pow, hH x hx, map_one]

theorem elementary_map {p : ℕ} {H : Subgroup G}
    {K : Type*} [Group K] (f : G →* K) (h : IsElementaryAt p H) :
    IsElementaryAt p (H.map f) := by
  refine ⟨killedBy_map h.1 f, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (f.map_mul x y).symm.trans ((congrArg f (h.2 x hx y hy)).trans (f.map_mul y x))

theorem maximum_map {p : ℕ} {H : Subgroup G}
    {K : Type*} [Group K] (e : G ≃* K) (h : H ∈ MaximumElementaryAt p G) :
    H.map e.toMonoidHom ∈ MaximumElementaryAt p K := by
  refine ⟨elementary_map _ h.1, ?_⟩
  intro L hL
  calc
    Nat.card L = Nat.card (L.map e.symm.toMonoidHom) :=
      Nat.card_congr (e.symm.subgroupMap L).toEquiv
    _ ≤ Nat.card H := h.2 _ (elementary_map _ hL)
    _ = Nat.card (H.map e.toMonoidHom) := Nat.card_congr (e.subgroupMap H).toEquiv

theorem comparable_in_cyclic [Finite G] {p : ℕ} (hp : p.Prime)
    (S H K : Subgroup G) [IsCyclic S]
    (hHS : H ≤ S) (hKS : K ≤ S) (hH : KilledBy p H) (hK : KilledBy p K) :
    H ≤ K ∨ K ≤ H := by
  let B : Subgroup G :=
    { carrier := {x | x ∈ S ∧ x ^ p = 1}
      one_mem' := ⟨S.one_mem, one_pow p⟩
      mul_mem' := by
        intro x y hx hy
        have hc : Commute x y := setLike_mul_comm hx.1 hy.1
        exact ⟨S.mul_mem hx.1 hy.1, by rw [hc.mul_pow, hx.2, hy.2, one_mul]⟩
      inv_mem' := by
        intro x hx
        exact ⟨S.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hBS : B ≤ S := fun _ hx ↦ hx.1
  have hHB : H ≤ B := fun x hx ↦ ⟨hHS hx, hH x hx⟩
  have hKB : K ≤ B := fun x hx ↦ ⟨hKS hx, hK x hx⟩
  have hcyc : IsCyclic B := Subgroup.isCyclic_of_le hBS
  obtain ⟨b, hb⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := B)).mp hcyc
  have hbpow : b ^ p = 1 := Subtype.ext b.property.2
  have hBcard : Nat.card B ∣ p := by
    rw [← hb]
    exact orderOf_dvd_of_pow_eq_one hbpow
  rcases (Nat.dvd_prime hp).mp ((Subgroup.card_dvd_of_le hHB).trans hBcard) with h | h
  · left
    rw [H.eq_bot_of_card_eq h]
    exact bot_le
  · right
    have heq : H = B := Subgroup.eq_of_le_of_card_ge hHB
      ((Nat.le_of_dvd hp.pos hBcard).trans_eq h.symm)
    exact hKB.trans heq.ge

end MannOdd.Transport

namespace MannOdd.RelativeCocycles
section Integration
variable {G Q W : Type*} [Group G] [Group Q] [CommGroup W]

def cocycles (ρ : Q →* MulAut W) : Subgroup (Q → W) where
  carrier := {d | ∀ a b, d (a * b) = d a * ρ a (d b)}
  one_mem' := by
    intro a b
    change (1 : W) = 1 * ρ a 1
    rw [map_one, mul_one]
  mul_mem' := by
    intro d e hd he a b
    change d (a * b) * e (a * b) = d a * e a * ρ a (d b * e b)
    rw [hd a b, he a b, map_mul]
    ac_rfl
  inv_mem' := by
    intro d hd a b
    change (d (a * b))⁻¹ = (d a)⁻¹ * ρ a ((d b)⁻¹)
    rw [hd a b, map_inv, mul_inv]

variable (ρ : Q →* MulAut W)

theorem cocycle_mul (d : cocycles ρ) (a b : Q) :
    d.1 (a * b) = d.1 a * ρ a (d.1 b) := d.2 a b

@[simp] theorem cocycle_one (d : cocycles ρ) : d.1 1 = 1 := by
  have h := cocycle_mul ρ d 1 1
  rw [one_mul, map_one, MulAut.one_apply] at h
  exact (mul_left_cancel ((mul_one (d.1 1)).trans h)).symm

variable (χ : G →* Q) (j : W →* G)
variable (hχj : ∀ w, χ (j w) = 1)
variable (hconj : ∀ g w, j (ρ (χ g) w) = g * j w * g⁻¹)

def integrate (d : cocycles ρ) : MulAut G where
  toFun g := j (d.1 (χ g)) * g
  invFun g := (j (d.1 (χ g)))⁻¹ * g
  left_inv g := by
    change (j (d.1 (χ (j (d.1 (χ g)) * g))))⁻¹ * (j (d.1 (χ g)) * g) = g
    simp [hχj]
  right_inv g := by
    change j (d.1 (χ ((j (d.1 (χ g)))⁻¹ * g))) * ((j (d.1 (χ g)))⁻¹ * g) = g
    simp [hχj]
  map_mul' g h := by
    simp only [map_mul χ, cocycle_mul, map_mul j, hconj]
    simp only [mul_assoc, inv_mul_cancel_left]

@[simp] theorem integrate_apply (d : cocycles ρ) (g : G) :
    integrate ρ χ j hχj hconj d g = j (d.1 (χ g)) * g := rfl

theorem integrate_fixes_kernel (d : cocycles ρ) (g : G) (hg : χ g = 1) :
    integrate ρ χ j hχj hconj d g = g := by
  rw [integrate_apply, hg, cocycle_one, map_one, one_mul]

def integrateHom : cocycles ρ →* MulAut G where
  toFun := integrate ρ χ j hχj hconj
  map_one' := by
    ext g
    change j 1 * g = g
    rw [map_one, one_mul]
  map_mul' d e := by
    ext g
    change j (d.1 (χ g) * e.1 (χ g)) * g =
      j (d.1 (χ (j (e.1 (χ g)) * g))) * (j (e.1 (χ g)) * g)
    simp only [map_mul, hχj, one_mul, mul_assoc]

theorem integrateHom_injective (hχ : Function.Surjective χ) (hj : Function.Injective j) :
    Function.Injective (integrateHom ρ χ j hχj hconj) := by
  intro d e he
  apply Subtype.ext
  funext q
  obtain ⟨g, rfl⟩ := hχ q
  have h := DFunLike.congr_fun he g
  exact hj (mul_right_cancel h)

theorem integrate_pow_eq_one (d : cocycles ρ) (p : ℕ) (hW : ∀ w : W, w ^ p = 1) :
    integrate ρ χ j hχj hconj d ^ p = 1 := by
  have hd : d ^ p = 1 := by
    apply Subtype.ext
    funext q
    exact hW (d.1 q)
  change (integrateHom ρ χ j hχj hconj d) ^ p = 1
  rw [← map_pow, hd, map_one]

theorem mem_range_integrateHom_iff (hχ : Function.Surjective χ) (hj : Function.Injective j)
    (α : MulAut G) :
    α ∈ (integrateHom ρ χ j hχj hconj).range ↔
      (∀ g : G, χ g = 1 → α g = g) ∧
      (∀ g : G, ∃ w : W, j w = α g * g⁻¹) := by
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨integrate_fixes_kernel ρ χ j hχj hconj d, fun g => ⟨d.1 (χ g), ?_⟩⟩
    change j (d.1 (χ g)) = (j (d.1 (χ g)) * g) * g⁻¹
    simp [mul_assoc]
  · rintro ⟨hfix, hdisp⟩
    classical
    let s : Q → G := fun q => (hχ q).choose
    have hs (q : Q) : χ (s q) = q := (hχ q).choose_spec
    let d : Q → W := fun q => (hdisp (s q)).choose
    have hd (g : G) : j (d (χ g)) = α g * g⁻¹ := by
      have hh : χ ((s (χ g))⁻¹ * g) = 1 := by rw [map_mul, map_inv, hs, inv_mul_cancel]
      have he := hfix _ hh
      have ha : α g = α (s (χ g)) * ((s (χ g))⁻¹ * g) := by
        rw [← he, ← map_mul, mul_inv_cancel_left]
      rw [show j (d (χ g)) = α (s (χ g)) * (s (χ g))⁻¹ from (hdisp _).choose_spec, ha]
      simp [mul_assoc]
    have hcross : ∀ a b, d (a * b) = d a * ρ a (d b) := by
      intro a b
      obtain ⟨g, rfl⟩ := hχ a
      obtain ⟨h, rfl⟩ := hχ b
      apply hj
      rw [← map_mul χ, hd, map_mul j, hconj, hd, hd, map_mul α, mul_inv_rev]
      simp [mul_assoc]
    refine ⟨⟨d, hcross⟩, ?_⟩
    ext g
    change j (d (χ g)) * g = α g
    rw [hd, inv_mul_cancel_right]

end Integration
section ElementaryCenter
variable {P : Type*} [Group P]

def elementaryCenter (X : Subgroup P) (p : ℕ) : Subgroup P where
  carrier := { b | b ∈ X ∧ (∀ x ∈ X, Commute b x) ∧ b ^ p = 1 }
  one_mem' := ⟨X.one_mem, fun x _ => Commute.one_left x, one_pow p⟩
  mul_mem' := by
    rintro a b ⟨ha, hca, hpa⟩ ⟨hb, hcb, hpb⟩
    refine ⟨X.mul_mem ha hb, fun x hx => (hca x hx).mul_left (hcb x hx), ?_⟩
    rw [(hca b hb).mul_pow, hpa, hpb, one_mul]
  inv_mem' := by
    rintro a ⟨ha, hca, hpa⟩
    exact ⟨X.inv_mem ha, fun x hx => (hca x hx).inv_left,
      by rw [inv_pow, hpa, inv_one]⟩

theorem elementaryCenter_le (X : Subgroup P) (p : ℕ) : elementaryCenter X p ≤ X :=
  fun _ hb => hb.1

instance (X : Subgroup P) (p : ℕ) : IsMulCommutative (elementaryCenter X p) :=
  ⟨⟨fun a b => Subtype.ext ((a.property.2.1 b.val b.property.1).eq)⟩⟩

instance (X : Subgroup P) [hX : X.Normal] (p : ℕ) : (elementaryCenter X p).Normal where
  conj_mem b hb g := by
    refine ⟨hX.conj_mem b hb.1 g, ?_, ?_⟩
    · intro x hx
      have h := (hb.2.1 (g⁻¹ * x * g) (hX.conj_mem' x hx g)).map (MulAut.conj g)
      simpa [MulAut.conj_apply, mul_assoc] using! h
    · change (MulAut.conj g b) ^ p = 1
      rw [← map_pow, hb.2.2, map_one]

def quotientAction (X : Subgroup P) [X.Normal] (p : ℕ) :
    P ⧸ X →* MulAut (elementaryCenter X p) :=
  QuotientGroup.lift X (MulAut.conjNormal (H := elementaryCenter X p)) (by
    intro x hx
    change MulAut.conjNormal (H := elementaryCenter X p) x = 1
    apply DFunLike.ext
    intro b
    apply Subtype.ext
    change x * b.val * x⁻¹ = b.val
    rw [← (b.property.2.1 x hx).eq]
    simp [mul_assoc])

private theorem quotient_kills_elementaryCenter (X : Subgroup P) [X.Normal] (p : ℕ)
    (b : elementaryCenter X p) : QuotientGroup.mk' X b.val = 1 :=
  (QuotientGroup.eq_one_iff b.val).2 b.property.1

private theorem quotient_conj_on_elementaryCenter (X : Subgroup P) [X.Normal] (p : ℕ)
    (g : P) (b : elementaryCenter X p) :
    ((quotientAction X p (QuotientGroup.mk' X g) b : elementaryCenter X p) : P) =
      g * b.val * g⁻¹ := rfl

def relativeHom (X : Subgroup P) [X.Normal] (p : ℕ) :
    cocycles (quotientAction X p) →* MulAut P :=
  integrateHom (quotientAction X p) (QuotientGroup.mk' X) (elementaryCenter X p).subtype
    (quotient_kills_elementaryCenter X p) (quotient_conj_on_elementaryCenter X p)

theorem relativeHom_injective (X : Subgroup P) [X.Normal] (p : ℕ) :
    Function.Injective (relativeHom X p) :=
  integrateHom_injective _ _ _ _ _ (QuotientGroup.mk'_surjective X) Subtype.val_injective

def relativeGroup (X : Subgroup P) [X.Normal] (p : ℕ) : Subgroup (MulAut P) :=
  (relativeHom X p).range

theorem mem_relativeGroup_iff (X : Subgroup P) [X.Normal] (p : ℕ) (a : MulAut P) :
    a ∈ relativeGroup X p ↔
      (∀ x ∈ X, a x = x) ∧ ∀ g : P, a g * g⁻¹ ∈ elementaryCenter X p := by
  unfold relativeGroup relativeHom
  erw [mem_range_integrateHom_iff (quotientAction X p) _ (elementaryCenter X p).subtype _ _ (QuotientGroup.mk'_surjective X)
    Subtype.val_injective]
  constructor
  · rintro ⟨hf, hd⟩
    refine ⟨fun x hx => hf x ((QuotientGroup.eq_one_iff x).2 hx), ?_⟩
    intro g
    obtain ⟨b, he⟩ := hd g
    exact he ▸ b.property
  · rintro ⟨hf, hd⟩
    exact ⟨fun x hx => hf x ((QuotientGroup.eq_one_iff x).1 hx),
      fun g => ⟨⟨a g * g⁻¹, hd g⟩, rfl⟩⟩

theorem relativeGroup_pow_eq_one (X : Subgroup P) [X.Normal] (p : ℕ)
    {a : MulAut P} (ha : a ∈ relativeGroup X p) : a ^ p = 1 := by
  obtain ⟨d, rfl⟩ := ha
  apply integrate_pow_eq_one (quotientAction X p) (QuotientGroup.mk' X)
    (elementaryCenter X p).subtype (quotient_kills_elementaryCenter X p)
    (quotient_conj_on_elementaryCenter X p)
  intro w
  apply Subtype.ext
  exact w.property.2.2

theorem relativeGroup_commute (X : Subgroup P) [X.Normal] (p : ℕ)
    {a b : MulAut P} (ha : a ∈ relativeGroup X p) (hb : b ∈ relativeGroup X p) :
    Commute a b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact (Commute.all u v).map (relativeHom X p)

theorem commute_inner_of_fixed {a : MulAut P} {x : P} (h : a x = x) :
    Commute a (MulAut.conj x) := by
  change a * MulAut.conj x = MulAut.conj x * a
  apply DFunLike.ext
  intro g
  simp [h]

theorem relativeGroup_commute_inner (X : Subgroup P) [X.Normal] (p : ℕ)
    {a : MulAut P} (ha : a ∈ relativeGroup X p) {x : P} (hx : x ∈ X) :
    Commute a (MulAut.conj x) :=
  commute_inner_of_fixed (((mem_relativeGroup_iff X p a).1 ha).1 x hx)

theorem relativeGroup_inf_innerImage (X E : Subgroup P) [X.Normal] (p : ℕ)
    (hEX : E ≤ X) (hBE : elementaryCenter X p ≤ E)
    (hEp : ∀ x ∈ E, x ^ p = 1) :
    relativeGroup X p ⊓ E.map (MulAut.conj : P →* MulAut P) =
      (elementaryCenter X p).map (MulAut.conj : P →* MulAut P) := by
  apply le_antisymm
  · intro a ha
    obtain ⟨x, hx, hxa⟩ := ha.2
    subst a
    have hfix := ((mem_relativeGroup_iff X p (MulAut.conj x)).mp ha.1).1
    refine ⟨x, ⟨hEX hx, ?_, hEp x hx⟩, rfl⟩
    intro y hy
    have he := congrArg (fun z : P => z * x) (hfix y hy)
    simpa [MulAut.conj_apply, mul_assoc, Commute, SemiconjBy] using! he
  · rintro a ⟨x, hx, rfl⟩
    refine ⟨(mem_relativeGroup_iff X p _).mpr ⟨?_, ?_⟩, ⟨x, hBE hx, rfl⟩⟩
    · intro y hy
      change x * y * x⁻¹ = y
      rw [(hx.2.1 y hy).eq]
      simp [mul_assoc]
    · intro g
      have hm := (inferInstance : (elementaryCenter X p).Normal).conj_mem
        x⁻¹ ((elementaryCenter X p).inv_mem hx) g
      simpa [MulAut.conj_apply, mul_assoc] using! (elementaryCenter X p).mul_mem hx hm

end ElementaryCenter
section Counting
variable {Q W : Type*} [Group Q] [CommGroup W]

def principalHom (ρ : Q →* MulAut W) : W →* cocycles ρ where
  toFun w := ⟨fun q => w * (ρ q w)⁻¹, fun a b => by
    simp [map_mul, MulAut.mul_apply, mul_assoc]⟩
  map_one' := by
    apply Subtype.ext
    funext q
    change 1 * (ρ q 1)⁻¹ = 1
    simp
  map_mul' v w := by
    apply Subtype.ext
    funext q
    change (v * w) * (ρ q (v * w))⁻¹ = (v * (ρ q v)⁻¹) * (w * (ρ q w)⁻¹)
    rw [map_mul, mul_inv_rev]
    ac_rfl

abbrev crossedH1 (ρ : Q →* MulAut W) := (cocycles ρ) ⧸ (principalHom ρ).range

variable {P : Type*} [Group P]

@[simp] theorem relativeHom_principal (X : Subgroup P) [X.Normal] (p : ℕ)
    (b : elementaryCenter X p) :
    relativeHom X p (principalHom (quotientAction X p) b) = MulAut.conj b.val := by
  apply DFunLike.ext
  intro g
  change (b.val * (g * b.val * g⁻¹)⁻¹) * g = b.val * g * b.val⁻¹
  simp [mul_assoc]

theorem principal_map_relativeHom (X : Subgroup P) [X.Normal] (p : ℕ) :
    (principalHom (quotientAction X p)).range.map (relativeHom X p) =
      (elementaryCenter X p).map (MulAut.conj : P →* MulAut P) := by
  apply le_antisymm
  · rintro a ⟨d, ⟨b, rfl⟩, rfl⟩
    exact ⟨b.val, b.property, (relativeHom_principal X p b).symm⟩
  · rintro a ⟨b, hb, rfl⟩
    let c : elementaryCenter X p := ⟨b, hb⟩
    exact ⟨principalHom (quotientAction X p) c, ⟨c, rfl⟩, relativeHom_principal X p c⟩

theorem le_normalizer_of_commuting {H N : Subgroup P}
    (hc : ∀ x ∈ H, ∀ z ∈ N, Commute x z) : H ≤ (Subgroup.normalizer N) := by
  have hf (x : P) (hx : x ∈ H) (z : P) (hz : z ∈ N) : x * z * x⁻¹ ∈ N := by
    rw [(hc x hx z hz).eq]
    simpa [mul_assoc] using! hz
  intro x hx z
  refine ⟨hf x hx z, fun hz => ?_⟩
  simpa [mul_assoc] using! hf x⁻¹ (H.inv_mem hx) _ hz

theorem card_sup_mul_card_inf (H N : Subgroup P) (h : H ≤ (Subgroup.normalizer N)) :
    Nat.card ↥(H ⊔ N) * Nat.card ↥(H ⊓ N) = Nat.card H * Nat.card N := by
  letI := Subgroup.normal_subgroupOf_of_le_normalizer h
  letI := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
  have hInf : Nat.card (N.subgroupOf H) = Nat.card ↥(H ⊓ N) := by
    rw [← Subgroup.inf_subgroupOf_left N H]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  have hN : Nat.card (N.subgroupOf (H ⊔ N)) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  have hc := Nat.card_congr
    (QuotientGroup.quotientInfEquivProdNormalizerQuotient H N h).toEquiv
  have hH := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf H)
  have hHN := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (H ⊔ N))
  rw [hInf] at hH
  rw [hN, ← hc] at hHN
  rw [hHN, hH]
  ac_rfl

theorem card_innerImage_times_kernel (E : Subgroup P) :
    Nat.card (E.map (MulAut.conj : P →* MulAut P)) *
      Nat.card ((Subgroup.center P).subgroupOf E) = Nat.card E := by
  let f : E →* MulAut P := MulAut.conj.comp E.subtype
  have hker : f.ker = (Subgroup.center P).subgroupOf E := by
    ext x
    change (MulAut.conj x.val = 1) ↔ x.val ∈ Subgroup.center P
    simp only [DFunLike.ext_iff, MulAut.conj_apply, MulAut.one_apply,
      mul_inv_eq_iff_eq_mul, Subgroup.mem_center_iff]
    exact forall_congr' fun _ => eq_comm
  have hrange : f.range = E.map (MulAut.conj : P →* MulAut P) := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hrange, hker] at h
  exact h.symm

theorem card_relative_sup_innerImage [Finite P] (X E : Subgroup P) [X.Normal] (p : ℕ)
    (hEX : E ≤ X) (hBE : elementaryCenter X p ≤ E)
    (hEp : ∀ x ∈ E, x ^ p = 1) :
    Nat.card ↥(relativeGroup X p ⊔ E.map (MulAut.conj : P →* MulAut P)) *
      Nat.card ((Subgroup.center P).subgroupOf E) =
        Nat.card E * Nat.card (crossedH1 (quotientAction X p)) := by
  let F := relativeGroup X p
  let I := E.map (MulAut.conj : P →* MulAut P)
  let B := elementaryCenter X p
  let L := B.map (MulAut.conj : P →* MulAut P)
  let C := (Subgroup.center P).subgroupOf E
  let ρ := quotientAction X p
  have hnorm : F ≤ (Subgroup.normalizer I) := by
    apply le_normalizer_of_commuting
    rintro a ha _ ⟨x, hx, rfl⟩
    exact relativeGroup_commute_inner X p ha (hEX hx)
  have hsup : Nat.card ↥(F ⊔ I) * Nat.card L = Nat.card F * Nat.card I := by
    simpa only [F, I, L, B, relativeGroup_inf_innerImage X E p hEX hBE hEp] using
      card_sup_mul_card_inf F I hnorm
  have hinner : Nat.card I * Nat.card C = Nat.card E := card_innerImage_times_kernel E
  have hF : Nat.card F = Nat.card (cocycles ρ) := by
    exact (Nat.card_congr (Equiv.ofInjective (relativeHom X p) (relativeHom_injective X p))).symm
  have hL : Nat.card L = Nat.card (principalHom ρ).range := by
    change Nat.card ((elementaryCenter X p).map (MulAut.conj : P →* MulAut P)) = _
    rw [← principal_map_relativeHom X p]
    exact Subgroup.card_map_of_injective (relativeHom_injective X p)
  have hcohom : Nat.card F = Nat.card (crossedH1 ρ) * Nat.card L := by
    rw [hF, hL]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup (principalHom ρ).range
  change Nat.card ↥(F ⊔ I) * Nat.card C = Nat.card E * Nat.card (crossedH1 ρ)
  apply Nat.mul_right_cancel (m := Nat.card L) Nat.card_pos
  calc
    Nat.card ↥(F ⊔ I) * Nat.card C * Nat.card L =
        (Nat.card ↥(F ⊔ I) * Nat.card L) * Nat.card C := by ac_rfl
    _ = (Nat.card (crossedH1 ρ) * Nat.card L) * Nat.card I * Nat.card C := by
      rw [hsup, hcohom]
    _ = (Nat.card I * Nat.card C) * Nat.card (crossedH1 ρ) * Nat.card L := by ac_rfl
    _ = Nat.card E * Nat.card (crossedH1 ρ) * Nat.card L := by rw [hinner]

end Counting
section NativeFirstCohomology
variable {Q W : Type} [Group Q] [CommGroup W] (ρ : Q →* MulAut W)
  (p : ℕ) [Module (ZMod p) (Additive W)]

noncomputable def modRepresentation : Rep (ZMod p) Q :=
  Rep.of (X := Additive W) {
    toFun := fun g => ((ρ g).toAdditive.toAddMonoidHom).toZModLinearMap p
    map_one' := by
      ext x
      change ρ 1 x.toMul = x.toMul
      rw [map_one, MulAut.one_apply]
    map_mul' := by
      intro g h
      ext x
      change ρ (g * h) x.toMul = ρ g (ρ h x.toMul)
      rw [map_mul, MulAut.mul_apply] }

def nativeCocycle (d : cocycles ρ) :
    groupCohomology.cocycles₁ (modRepresentation ρ p) :=
  ⟨fun g => Additive.ofMul (d.val g),
    (groupCohomology.mem_cocycles₁_iff _).2 (fun g h => by
      change d.val (g * h) = ρ g (d.val h) * d.val g
      rw [d.property, mul_comm])⟩

private theorem nativeCocycle_surjective :
    Function.Surjective (nativeCocycle ρ p) := by
  intro z
  let f : Q → W := fun g => Additive.toMul (z.val g)
  refine ⟨⟨f, ?_⟩, rfl⟩
  intro g h
  have e := (groupCohomology.mem_cocycles₁_iff _).1 z.property g h
  change f (g * h) = ρ g (f h) * f g at e
  change f (g * h) = f g * ρ g (f h)
  rw [e, mul_comm]

private noncomputable def nativeClassHom :
    cocycles ρ →* Multiplicative (groupCohomology.H1 (modRepresentation ρ p)) where
  toFun d := Multiplicative.ofAdd (groupCohomology.H1π (modRepresentation ρ p)
    (nativeCocycle ρ p d))
  map_one' := by
    change groupCohomology.H1π (modRepresentation ρ p) 0 = 0
    exact map_zero _
  map_mul' d e := by
    change groupCohomology.H1π (modRepresentation ρ p) (nativeCocycle ρ p d + nativeCocycle ρ p e) =
      groupCohomology.H1π (modRepresentation ρ p) _ + groupCohomology.H1π (modRepresentation ρ p) _
    exact map_add _ _ _

private theorem nativeClassHom_surjective : Function.Surjective (nativeClassHom ρ p) := by
  intro h
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective
    (groupCohomology.H1π (modRepresentation ρ p))).1 inferInstance h.toAdd
  obtain ⟨d, rfl⟩ := nativeCocycle_surjective ρ p z
  exact ⟨d, hz⟩

private theorem nativeClassHom_ker :
    (nativeClassHom ρ p).ker = (principalHom ρ).range := by
  ext d
  change (groupCohomology.H1π (modRepresentation ρ p) (nativeCocycle ρ p d) = 0) ↔ _
  rw [groupCohomology.H1π_eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    let x : W := Additive.toMul w
    refine ⟨x⁻¹, Subtype.ext (funext fun g => ?_)⟩
    change x⁻¹ * (ρ g x⁻¹)⁻¹ = d.val g
    have hh : ρ g x / x = d.val g := congrFun hw g
    simpa [map_inv, div_eq_mul_inv, mul_comm] using! hh
  · rintro ⟨w, rfl⟩
    refine ⟨Additive.ofMul (w⁻¹ : W), funext fun g => ?_⟩
    change ρ g w⁻¹ / w⁻¹ = w * (ρ g w)⁻¹
    simp [div_eq_mul_inv, mul_comm]

noncomputable def crossedH1EquivH1 :
    crossedH1 ρ ≃* Multiplicative (groupCohomology.H1 (modRepresentation ρ p)) :=
  (QuotientGroup.quotientMulEquivOfEq (nativeClassHom_ker ρ p).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (nativeClassHom ρ p) (nativeClassHom_surjective ρ p))

theorem card_crossedH1_eq_card_H1 :
    Nat.card (crossedH1 ρ) = Nat.card (groupCohomology.H1 (modRepresentation ρ p)) :=
  Nat.card_congr (crossedH1EquivH1 ρ p).toEquiv

end NativeFirstCohomology
section IntrinsicRepresentation
variable {P : Type} [Group P]

noncomputable instance elementaryCenterModule (X : Subgroup P) (p : ℕ) :
    Module (ZMod p) (Additive (elementaryCenter X p)) :=
  AddCommGroup.zmodModule (fun b =>
    show b.toMul ^ p = 1 from Subtype.ext b.toMul.property.2.2)

noncomputable def relativeRepresentation (X : Subgroup P) [X.Normal] (p : ℕ) :
    Rep (ZMod p) (P ⧸ X) := modRepresentation (quotientAction X p) p

instance (X : Subgroup P) [X.Normal] (p : ℕ) [Finite P] : Finite (relativeRepresentation X p) :=
  inferInstanceAs (Finite (Additive (elementaryCenter X p)))

theorem card_crossedH1_eq_card_relativeH1 (X : Subgroup P) [X.Normal] (p : ℕ) :
    Nat.card (crossedH1 (quotientAction X p)) =
      Nat.card (groupCohomology.H1 (relativeRepresentation X p)) :=
  card_crossedH1_eq_card_H1 (quotientAction X p) p

instance (X : Subgroup P) [X.Normal] (p : ℕ) [Finite P] :
    Finite (groupCohomology.H1 (relativeRepresentation X p)) :=
  Finite.of_equiv (crossedH1 (quotientAction X p))
    (crossedH1EquivH1 (quotientAction X p) p).toEquiv

def relativeInvariantsEquiv (X : Subgroup P) [X.Normal] (p : ℕ)
    (hU : elementaryCenter (⊤ : Subgroup P) p ≤ X) :
    (relativeRepresentation X p).ρ.invariants ≃ elementaryCenter (⊤ : Subgroup P) p where
  toFun v := by
    let b : elementaryCenter X p := Additive.toMul v.val
    refine ⟨b.val, Subgroup.mem_top _, fun g _ => ?_, b.property.2.2⟩
    have hv := v.property (QuotientGroup.mk' X g)
    change quotientAction X p (QuotientGroup.mk' X g) b = b at hv
    have he : g * b.val * g⁻¹ = b.val := congrArg Subtype.val hv
    exact ((mul_inv_eq_iff_eq_mul).1 he).symm
  invFun v := by
    let b : elementaryCenter X p :=
      ⟨v.val, hU v.property, fun g _ => v.property.2.1 g (Subgroup.mem_top g), v.property.2.2⟩
    refine ⟨Additive.ofMul b, fun q => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective X q
    change quotientAction X p (QuotientGroup.mk' X g) b = b
    apply Subtype.ext
    change g * v.val * g⁻¹ = v.val
    rw [(v.property.2.1 g (Subgroup.mem_top g)).symm.eq]
    simp [mul_assoc]
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_relative_invariants_eq_card_elementaryCenter (X : Subgroup P) [X.Normal] (p : ℕ)
    (hU : elementaryCenter (⊤ : Subgroup P) p ≤ X) :
    Nat.card (relativeRepresentation X p).ρ.invariants =
      Nat.card (elementaryCenter (⊤ : Subgroup P) p) :=
  Nat.card_congr (relativeInvariantsEquiv X p hU)

def restrictedRelativeInvariantsEquiv (X Y : Subgroup P) [X.Normal] (p : ℕ) [Fact p.Prime]
    (hXY : X ≤ Y) (hYX : elementaryCenter Y p ≤ X) :
    (MannOdd.Restriction.restrictRep (k := ZMod p) (Y.map (QuotientGroup.mk' X)).subtype
      (relativeRepresentation X p)).ρ.invariants ≃ elementaryCenter Y p where
  toFun v := by
    let b : elementaryCenter X p := Additive.toMul v.val
    refine ⟨b.val, hXY b.property.1, fun g hg => ?_, b.property.2.2⟩
    let q : Y.map (QuotientGroup.mk' X) := ⟨QuotientGroup.mk' X g, ⟨g, hg, rfl⟩⟩
    have hv := v.property q
    change quotientAction X p (QuotientGroup.mk' X g) b = b at hv
    have he : g * b.val * g⁻¹ = b.val := congrArg Subtype.val hv
    exact ((mul_inv_eq_iff_eq_mul).1 he).symm
  invFun v := by
    let b : elementaryCenter X p :=
      ⟨v.val, hYX v.property, fun g hg => v.property.2.1 g (hXY hg), v.property.2.2⟩
    refine ⟨Additive.ofMul b, fun q => ?_⟩
    change quotientAction X p q.val b = b
    obtain ⟨g, hg, he⟩ := q.property
    rw [← he]
    apply Subtype.ext
    change g * v.val * g⁻¹ = v.val
    rw [(v.property.2.1 g hg).symm.eq]
    simp [mul_assoc]
  left_inv _ := rfl
  right_inv _ := rfl

end IntrinsicRepresentation
section FixedCharacters
universe u
variable {k G V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V]

def fixedHomToCocycles (A : Rep k G) (χ : G →* Multiplicative V) :
    (V →ₗ[k] A.ρ.invariants) →ₗ[k] groupCohomology.cocycles₁ A where
  toFun f := ⟨fun g => (f (χ g).toAdd).val,
    (groupCohomology.mem_cocycles₁_iff _).2 (fun g h => by
      have hh := (f (χ h).toAdd).property g
      rw [hh, map_mul]
      change (f ((χ g).toAdd + (χ h).toAdd)).val = (f (χ h).toAdd).val + (f (χ g).toAdd).val
      rw [map_add, Submodule.coe_add, add_comm])⟩
  map_add' _ _ := by ext g; rfl
  map_smul' _ _ := by ext g; rfl

theorem fixedHomToCocycles_injective (A : Rep k G) (χ : G →* Multiplicative V)
    (hχ : Function.Surjective χ) : Function.Injective (fixedHomToCocycles A χ) := by
  intro f h he
  apply LinearMap.ext
  intro v
  obtain ⟨g, hg⟩ := hχ (Multiplicative.ofAdd v)
  apply Subtype.ext
  have hv := congrArg (fun z : groupCohomology.cocycles₁ A => z.val g) he
  change (f (χ g).toAdd).val = (h (χ g).toAdd).val at hv
  simpa only [hg] using! hv

theorem elementaryQuotient_cohomology_lower_bound (A : Rep k G) [Finite G]
    [FiniteDimensional k A] [FiniteDimensional k V]
    (χ : G →* Multiplicative V) (hχ : Function.Surjective χ) :
    Module.finrank k V * Module.finrank k A.ρ.invariants + Module.finrank k A.ρ.invariants ≤
      Module.finrank k A + Module.finrank k (groupCohomology.H1 A) := by
  letI := Fintype.ofFinite G
  have h := LinearMap.finrank_le_finrank_of_injective
    (fixedHomToCocycles_injective A χ hχ)
  rw [Module.finrank_linearMap] at h
  rw [← MannOdd.Restriction.cocycleDimension A]
  exact Nat.add_le_add_right h _

end FixedCharacters
end MannOdd.RelativeCocycles

namespace PeriodicAutomorphismSequences.Elementary
section Linear
variable (p : ℕ) [Fact p.Prime]
variable (V : Type*) [AddCommGroup V] [Module (ZMod p) V]

theorem finrank_le_one_of_isAddCyclic [IsAddCyclic V] :
    Module.finrank (ZMod p) V ≤ 1 := by
  obtain ⟨v,hv⟩ := IsAddCyclic.exists_generator (α := V)
  apply finrank_le_one v
  intro w
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hv w)
  exact ⟨(n : ZMod p), by simpa only [Int.cast_smul_eq_zsmul] using! hn⟩

theorem finrank_le_one_of_isCyclic_multiplicative [IsCyclic (Multiplicative V)] :
    Module.finrank (ZMod p) V ≤ 1 := by
  letI : IsAddCyclic V := isCyclic_multiplicative_iff.mp inferInstance
  exact finrank_le_one_of_isAddCyclic p V
end Linear
end PeriodicAutomorphismSequences.Elementary

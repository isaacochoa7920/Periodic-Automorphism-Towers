import FiniteAutomorphismCycles.Transport

/-! Central shears, elementary quotients and displacement operators. -/

open scoped IsMulCommutative

namespace MannOdd.CentralCharacters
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

theorem shear_fixes_image (f : Q →* D) (d : D) :
    shear j χ hj hχj f (j d) = j d := by
  simp [hχj]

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

theorem shear_pow_eq_one (n : ℕ) (hD : ∀ d : D, d ^ n = 1) (f : Q →* D) :
    (shear j χ hj hχj f) ^ n = 1 := by
  have hf : f ^ n = 1 := by ext q; simp [hD]
  calc
    (shear j χ hj hχj f) ^ n = (shearHom j χ hj hχj) (f ^ n) :=
      ((shearHom j χ hj hχj).map_pow f n).symm
    _ = 1 := by rw [hf, map_one]

theorem shear_injective (hj_inj : Function.Injective j)
    (hχ_surj : Function.Surjective χ) : Function.Injective (shear j χ hj hχj) := by
  intro f g h
  apply MonoidHom.ext
  intro q
  obtain ⟨x, rfl⟩ := hχ_surj q
  have hx := congrArg (fun a : MulAut P => a x) h
  exact hj_inj (mul_right_cancel hx)

end MannOdd.CentralCharacters

namespace MannOdd
open Subgroup
variable {G : Type*} [Group G]

theorem commutes_conj_of_central_displacement (a : MulAut G)
    (ha : ∀ x, a x * x⁻¹ ∈ center G) (y : G) : Commute a (MulAut.conj y) := by
  change a * MulAut.conj y = MulAut.conj y * a
  ext x
  have hz := Subgroup.mem_center_iff.mp (ha y) (y * a x * y⁻¹)
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, map_inv,
    MulAut.conj_apply]
  calc
    a y * a x * (a y)⁻¹ =
      (a y * y⁻¹) * (y * a x * y⁻¹) * (a y * y⁻¹)⁻¹ := by group
    _ = y * a x * y⁻¹ := by rw [← hz]; group

end MannOdd

namespace MannOdd.StrictTransport
open MannOdd.Transport
open scoped Pointwise
variable {G : Type*} [Group G]

theorem elementary_closure {p : ℕ} (s : Set G) (hp : ∀ x ∈ s, x ^ p = 1)
    (hc : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) : IsElementaryAt p (Subgroup.closure s) := by
  have comm : ∀ x ∈ Subgroup.closure s, ∀ y ∈ Subgroup.closure s, x * y = y * x :=
    fun x hx y hy ↦ Set.centralizer_centralizer_comm_of_comm (S := s) (fun x hx y hy _ => hc x hx y hy) x
      (Subgroup.closure_le_centralizer_centralizer s hx) y
      (Subgroup.closure_le_centralizer_centralizer s hy)
  refine ⟨?_, comm⟩
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hp x hx
  | one => exact one_pow p
  | mul x y hx hy hx' hy' =>
      have hxy : Commute x y := comm x hx y hy
      rw [hxy.mul_pow, hx', hy', one_mul]
  | inv x _ hx => rw [inv_pow, hx, inv_one]

theorem mem_maximum_of_commuting [Finite G] {p : ℕ} {H : Subgroup G}
    (hH : H ∈ MaximumElementaryAt p G) {x : G} (hx : x ^ p = 1)
    (hc : ∀ y ∈ H, Commute x y) : x ∈ H := by
  let s : Set G := insert x (H : Set G)
  have he : IsElementaryAt p (Subgroup.closure s) := by
    apply elementary_closure
    · rintro y (rfl | hy)
      · exact hx
      · exact hH.1.1 y hy
    · rintro a (rfl | ha) b (rfl | hb)
      · rfl
      · exact (hc b hb).eq
      · exact (hc a ha).symm.eq
      · exact hH.1.2 a ha b hb
  have hle : H ≤ Subgroup.closure s :=
    fun _ hy ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ hy)
  have hEq := Subgroup.eq_of_le_of_card_ge hle (hH.2 _ he)
  exact hEq.ge (Subgroup.subset_closure (Set.mem_insert x _))

theorem elementaryCenter_le_maximum [Finite G] {p : ℕ} {E X : Subgroup G}
    (hE : E ∈ MaximumElementaryAt p G) (hEX : E ≤ X) :
    RelativeCocycles.elementaryCenter X p ≤ E := by
  intro x hx
  exact mem_maximum_of_commuting hE hx.2.2 (fun y hy ↦ hx.2.1 y (hEX hy))

def centerPartEquiv [Finite G] {p : ℕ} (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G) :
    ((Subgroup.center G).subgroupOf E) ≃ RelativeCocycles.elementaryCenter (⊤ : Subgroup G) p where
  toFun x := ⟨x.1.1, Subgroup.mem_top _, fun y _ ↦ (Subgroup.mem_center_iff.mp x.2 y).symm,
    hE.1.1 _ x.1.2⟩
  invFun x := ⟨⟨x.1, elementaryCenter_le_maximum hE le_top x.2⟩,
    Subgroup.mem_center_iff.mpr (fun y ↦ (x.2.2.1 y (Subgroup.mem_top _)).symm.eq)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem coe_sup_of_commuting (D C : Subgroup G)
    (hc : ∀ d ∈ D, ∀ c ∈ C, Commute d c) :
    ((D ⊔ C : Subgroup G) : Set G) = (D : Set G) * (C : Set G) := by
  apply Subgroup.coe_mul_of_left_le_normalizer_right
  intro d hd
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · intro hx
    rwa [(hc d hd x hx).eq, mul_assoc, mul_inv_cancel, mul_one]
  · intro hx
    have hk := (hc d⁻¹ (D.inv_mem hd) (d * x * d⁻¹) hx).eq
    have he := congrArg (fun v : G ↦ v * d) hk
    have : x = d * x * d⁻¹ := by simpa [mul_assoc] using! he
    exact this.symm ▸ hx

theorem elementary_sup_of_commuting {p : ℕ} {D C : Subgroup G}
    (hD : IsElementaryAt p D) (hC : IsElementaryAt p C)
    (hc : ∀ d ∈ D, ∀ c ∈ C, Commute d c) : IsElementaryAt p (D ⊔ C) := by
  have h : D ⊔ C = Subgroup.closure ((D : Set G) ∪ (C : Set G)) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
  rw [h]
  apply elementary_closure
  · rintro x (hx | hx)
    · exact hD.1 x hx
    · exact hC.1 x hx
  · rintro x (hx | hx) y (hy | hy)
    · exact hD.2 x hx y hy
    · exact (hc x hx y hy).eq
    · exact (hc y hy x hx).symm.eq
    · exact hC.2 x hx y hy

def fixesPointwise (D : Subgroup (MulAut G)) (X : Subgroup G) : Prop :=
  ∀ a ∈ D, ∀ x ∈ X, a x = x

private theorem commutesWithInner {D : Subgroup (MulAut G)} {E X : Subgroup G}
    (hd : fixesPointwise D X) (hE : E ≤ X) :
    ∀ a ∈ D, ∀ b ∈ E.map MulAut.conj, Commute a b := by
  rintro a ha _ ⟨x, hx, rfl⟩
  exact RelativeCocycles.commute_inner_of_fixed (hd a ha x (hE hx))

theorem elementary_actorProduct {p : ℕ} {D : Subgroup (MulAut G)} {E X : Subgroup G}
    (hD : IsElementaryAt p D) (hE : IsElementaryAt p E)
    (hd : fixesPointwise D X) (hEX : E ≤ X) :
    IsElementaryAt p (D ⊔ E.map MulAut.conj) :=
  elementary_sup_of_commuting hD (elementary_map _ hE) (commutesWithInner hd hEX)

theorem actorProduct_reflects_le [Finite G] {p : ℕ} {D : Subgroup (MulAut G)}
    {E K X : Subgroup G} (hE : IsElementaryAt p E) (hK : K ∈ MaximumElementaryAt p G)
    (hKX : K ≤ X) (hd : fixesPointwise D X)
    (hle : D ⊔ E.map MulAut.conj ≤ D ⊔ K.map MulAut.conj) : E ≤ K := by
  intro x hx
  have hmem : MulAut.conj x ∈ D ⊔ K.map MulAut.conj :=
    hle (Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ hx))
  change MulAut.conj x ∈ ((D ⊔ K.map MulAut.conj : Subgroup (MulAut G)) : Set _) at hmem
  rw [coe_sup_of_commuting _ _ (commutesWithInner hd hKX)] at hmem
  obtain ⟨a, ha, _, ⟨y, hy, rfl⟩, he⟩ := hmem
  let z := x * y⁻¹
  have hzD : MulAut.conj z ∈ D := by
    have h : MulAut.conj z = a := by
      change MulAut.conj (x * y⁻¹) = a
      rw [map_mul, map_inv, ← he, mul_assoc, mul_inv_cancel, mul_one]
    exact h ▸ ha
  have hcomm (w : G) (hw : w ∈ X) : Commute z w := by
    have h := hd (MulAut.conj z) hzD w hw
    exact mul_inv_eq_iff_eq_mul.mp h
  have hzy : z * y = x := by simp [z, mul_assoc]
  have hzpow : z ^ p = 1 := by
    have h := ((hcomm y (hKX hy)).mul_pow p).symm
    simpa only [hzy, hE.1 x hx, hK.1.1 y hy, mul_one] using! h
  have hzK : z ∈ K := mem_maximum_of_commuting hK hzpow (fun w hw ↦ hcomm w (hKX hw))
  exact hzy ▸ K.mul_mem hzK hy

end MannOdd.StrictTransport

namespace MannOdd.Thompson
open Transport RelativeCocycles
variable (p : ℕ) (G : Type*) [Group G]

def thompson : Subgroup G := sSup (MaximumElementaryAt p G)

def intersection : Subgroup G := sInf (MaximumElementaryAt p G)

variable {p G}

theorem maximum_le {E : Subgroup G} (hE : E ∈ MaximumElementaryAt p G) :
    E ≤ thompson p G := le_sSup hE

instance characteristic : (thompson p G).Characteristic :=
  Subgroup.characteristic_iff_le_comap.mpr fun e => by
    apply sSup_le
    intro E hE
    apply Subgroup.map_le_iff_le_comap.mp
    exact maximum_le (maximum_map e hE)

theorem maximum_nonempty [Finite G] (p : ℕ) : (MaximumElementaryAt p G).Nonempty := by
  classical
  let s := {E : Subgroup G | IsElementaryAt p E}
  have hbot : (⊥ : Subgroup G) ∈ s := by
    refine ⟨?_, ?_⟩
    · rintro x (rfl : x = 1)
      exact one_pow p
    · rintro x (rfl : x = 1) y (rfl : y = 1)
      rfl
  obtain ⟨E, he, hmax⟩ := Set.exists_max_image s (fun E => Nat.card E)
    (Set.toFinite s) ⟨⊥, hbot⟩
  exact ⟨E, he, hmax⟩

theorem intersection_eq_elementaryCenter [Finite G] :
    intersection p G = elementaryCenter (thompson p G) p := by
  apply le_antisymm
  · intro x hx
    have ha : ∀ E ∈ MaximumElementaryAt p G, x ∈ E := Subgroup.mem_sInf.mp hx
    obtain ⟨E, hE⟩ := maximum_nonempty (G := G) p
    refine ⟨maximum_le hE (ha E hE), ?_, hE.1.1 x (ha E hE)⟩
    have hle : thompson p G ≤ Subgroup.centralizer ({x} : Set G) := by
      apply sSup_le
      intro K hK y hy
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      exact hK.1.2 y hy x (ha K hK)
    exact fun y hy => (Subgroup.mem_centralizer_singleton_iff.mp (hle hy)).symm
  · apply le_sInf
    intro E hE
    exact StrictTransport.elementaryCenter_le_maximum hE (maximum_le hE)

end MannOdd.Thompson

namespace MannOdd
variable {p : ℕ} [hp : Fact p.Prime] {G : Type*}

theorem eq_one_of_sq_eq_one [Group G] (hp2 : p ≠ 2) (hG : IsPGroup p G)
    {g : G} (hg : g ^ 2 = 1) : g = 1 := by
  apply (hG.powEquiv ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2)).injective
  simpa only [IsPGroup.powEquiv_apply, one_pow] using! hg

theorem abelian_subsingleton_of_odd_actor [CommGroup G] (hp2 : p ≠ 2)
    (hG : IsPGroup p G) (hA : IsPGroup p (MulAut G)) : Subsingleton G := by
  have hI : MulEquiv.inv G ^ 2 = (1 : MulAut G) := by
    ext x
    change (x⁻¹)⁻¹ = x
    exact inv_inv x
  have hinv := eq_one_of_sq_eq_one hp2 hA hI
  apply subsingleton_of_forall_eq 1
  intro x
  have hx : x⁻¹ = x := DFunLike.congr_fun hinv x
  apply eq_one_of_sq_eq_one hp2 hG
  calc
    x ^ 2 = x⁻¹ * x := (pow_two x).trans (congrArg (· * x) hx.symm)
    _ = 1 := inv_mul_cancel x

end MannOdd

namespace MannOdd
open Subgroup
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]

theorem subsingleton_abelian_factor {C H : Type*} [CommGroup C] [Group H]
    (hp2 : p ≠ 2) (hG : IsPGroup p G) (hA : IsPGroup p (MulAut G))
    (d : C × H ≃* G) : Subsingleton C := by
  let a : MulAut (C × H) := (MulEquiv.inv C).prodCongr (MulEquiv.refl H)
  have ha : a ^ 2 = 1 := by
    apply MulEquiv.ext
    rintro ⟨c,h⟩
    change ((c⁻¹)⁻¹, h) = (c, h)
    rw [inv_inv]
  have h1 := eq_one_of_sq_eq_one hp2 (hA.of_equiv (MulAut.congr d.symm)) ha
  have hC := (hG.of_equiv d.symm).of_injective
    (MonoidHom.inl C H) (fun a b h => congrArg Prod.fst h)
  apply subsingleton_of_forall_eq 1
  intro c
  have hc : c⁻¹ = c := congrArg Prod.fst (DFunLike.congr_fun h1 (c, 1))
  exact eq_one_of_sq_eq_one hp2 hC ((pow_two c).trans
    ((congrArg (· * c) hc.symm).trans (inv_mul_cancel c)))

noncomputable def split_off_central_prime {z : G} (hz : z ∈ center G)
    (ho : orderOf z = p) (M : Subgroup G) (hM : IsCoatom M) (hm : z ∉ M) :
    zpowers z × M ≃* G := by
  let C := zpowers z
  have hc : Nat.card C = p := (Nat.card_zpowers z).trans ho
  letI : Fact (Nat.card C).Prime := ⟨hc.symm ▸ hp.out⟩
  have hd : Disjoint C M := by
    have hm' : M.subgroupOf C ≠ ⊤ := by
      intro ht
      apply hm
      have : (⟨z, mem_zpowers z⟩ : C) ∈ M.subgroupOf C := ht ▸ mem_top _
      exact this
    have hh := ((M.subgroupOf C).eq_bot_or_eq_top_of_prime_card).resolve_right hm'
    apply disjoint_iff_inf_le.mpr
    rintro x ⟨hx, hxM⟩
    have h : (⟨x, hx⟩ : C) ∈ M.subgroupOf C := hxM
    rw [hh] at h
    exact congrArg Subtype.val (show (⟨x, hx⟩ : C) = 1 from h)
  have hsup : C ⊔ M = ⊤ := by
    apply hM.lt_iff.mp
    apply lt_of_le_of_ne le_sup_right
    intro h
    exact hm (h.symm ▸ (mem_sup_left (mem_zpowers z) : z ∈ C ⊔ M))
  have hcz : C ≤ center G := zpowers_le.mpr hz
  have comm (c : C) (m : M) : Commute (C.subtype c) (M.subtype m) :=
    (mem_center_iff.mp (hcz c.property) m).symm
  let f := C.subtype.noncommCoprod M.subtype comm
  apply MulEquiv.ofBijective f
  constructor
  · apply (MonoidHom.noncommCoprod_injective _ _ _).mpr
    exact ⟨Subtype.val_injective, Subtype.val_injective, by simpa using! hd⟩
  · apply MonoidHom.range_eq_top.mp
    simpa only [f, MonoidHom.noncommCoprod_range, range_subtype] using! hsup

theorem elementaryCenter_le_frattini (hp2 : p ≠ 2) (hG : IsPGroup p G)
    (hA : IsPGroup p (MulAut G)) :
    RelativeCocycles.elementaryCenter (⊤ : Subgroup G) p ≤ frattini G := by
  intro z hz
  simp only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq]
  intro M hM
  by_contra hm
  have hne : z ≠ 1 := fun h => hm (h ▸ M.one_mem)
  have horder := (Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hz.2.2)
  have ho : orderOf z = p := horder.resolve_left (fun h => hne (orderOf_eq_one_iff.mp h))
  have hc : z ∈ center G := mem_center_iff.mpr (fun x => (hz.2.1 x (mem_top _)).eq.symm)
  let d := split_off_central_prime hc ho M hM hm
  haveI := subsingleton_abelian_factor hp2 hG hA d
  exact hne (congrArg Subtype.val (Subsingleton.elim (⟨z, mem_zpowers z⟩ : zpowers z) 1))

end MannOdd

namespace MannOdd
open Subgroup PeriodicAutomorphismSequences.Elementary
variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]

theorem elementary_frattini_eq_bot (V : Type*) [CommGroup V] [Finite V]
    [Module (ZMod p) (Additive V)] : frattini V = ⊥ := by
  let f := Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule p (M := Additive V))
  obtain ⟨L, hL⟩ := (f (frattini V)).exists_isCompl
  have hc : IsCompl (frattini V) (f.symm L) := f.isCompl_iff.mpr (by simpa using! hL)
  have ht := frattini_nongenerating hc.symm.sup_eq_top
  simpa only [ht, inf_top_eq] using! hc.inf_eq_bot

theorem frattini_le_modP_ker [Finite G] : frattini G ≤ (modPProjection p G).ker := by
  have h := frattini_le_comap_frattini_of_surjective (modPProjection_surjective p G)
  rwa [elementary_frattini_eq_bot (p := p), MonoidHom.comap_bot] at h

theorem card_quotient_coatom [Finite G] (hG : IsPGroup p G) (M : Subgroup G)
    [M.Normal] (hM : IsCoatom M) : Nat.card (G ⧸ M) = p := by
  let q := QuotientGroup.mk' M
  have hqs := QuotientGroup.mk'_surjective M
  letI : Nontrivial (G ⧸ M) := by
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hM.1)
    exact ⟨⟨q x, 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  obtain ⟨n, hn⟩ := (hG.to_quotient M).exists_card_eq
  have hn0 : n ≠ 0 := by
    intro hh
    rw [hh, pow_zero] at hn
    exact (Finite.one_lt_card (α := G ⧸ M)).ne' hn
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p
    (hn.symm ▸ dvd_pow_self p hn0)
  have hx1 : x ≠ 1 := fun h => hp.out.ne_one (hx.symm.trans (by rw [h, orderOf_one]))
  have hT : (⊥ : Subgroup (G ⧸ M)) < zpowers x :=
    bot_lt_iff_ne_bot.mpr (mt zpowers_eq_bot.mp hx1)
  have hMbot : (⊥ : Subgroup (G ⧸ M)).comap q = M := by
    ext y
    exact QuotientGroup.eq_one_iff y
  have hMlt := (comap_lt_comap_of_surjective hqs).2 hT
  rw [hMbot] at hMlt
  have htop : zpowers x = ⊤ := by
    apply comap_injective hqs
    rw [comap_top]
    exact hM.lt_iff.mp hMlt
  have hc := (Nat.card_zpowers x).trans hx
  rwa [htop, Nat.card_congr (Subgroup.topEquiv :
    (⊤ : Subgroup (G ⧸ M)) ≃* (G ⧸ M)).toEquiv] at hc

theorem frattini_eq_modP_ker [Finite G] (hG : IsPGroup p G) :
    frattini G = (modPProjection p G).ker := by
  apply le_antisymm frattini_le_modP_ker
  intro x hx
  simp only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq]
  intro M hM
  have hnormal : ∀ K : Subgroup G, IsCoatom K → K.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 3).mp hG.isNilpotent
  letI : M.Normal := hnormal M hM
  let C := Multiplicative (ZMod p)
  let j : (G ⧸ M) ≃* C := mulEquivOfPrimeCardEq (card_quotient_coatom hG M hM) (Nat.card_zmod p)
  let χ := j.toMonoidHom.comp (QuotientGroup.mk' M)
  have hpow (c : C) : c ^ p = 1 := by
    change p • c.toAdd = 0
    exact ZModModule.char_nsmul_eq_zero p _
  let k := χ.codRestrict (pTorsion p C) (fun y => hpow (χ y))
  have h : elementaryLift p k (modPProjection p G x) = 1 := by
    rw [show modPProjection p G x = 1 from hx, map_one]
  have hh : j (QuotientGroup.mk' M x) = 1 := congrArg Subtype.val h
  apply (QuotientGroup.eq_one_iff x).mp
  exact j.injective (hh.trans j.map_one.symm)

noncomputable def frattiniQuotientEquiv [Finite G] (hG : IsPGroup p G) :
    (G ⧸ frattini G) ≃* modPAbelianization p G :=
  (QuotientGroup.quotientMulEquivOfEq (frattini_eq_modP_ker hG)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (modPProjection p G) (modPProjection_surjective p G))

end MannOdd

namespace MannOdd.ElementaryQuotients
open CategoryTheory Module MannOdd.Restriction
variable {p : Nat} [Fact p.Prime] {P : Type} [Group P]

theorem exists_nonzero_invariant (hp : IsPGroup p P) (A : Rep (ZMod p) P)
    [FiniteDimensional (ZMod p) A] (ha : 0 < finrank (ZMod p) A) :
    ∃ v : A.ρ.invariants, (v : A) ≠ 0 := by
  by_contra! hn
  have hi : Function.Injective (0 : A ⟶ A).hom :=
    injective_of_trivial_fixed_kernel hp (0 : A ⟶ A) (fun a _ => hn a)
  haveI : Nontrivial A := Module.finrank_pos_iff.mp ha
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  exact hx (hi (show (0 : A ⟶ A).hom x = (0 : A ⟶ A).hom 0 from rfl))

theorem exists_equivariant_quotient (hp : IsPGroup p P) (A : Rep.{0} (ZMod p) P)
    [FiniteDimensional (ZMod p) A] (m : Nat) (hm : m ≤ finrank (ZMod p) A) :
    ∃ (B : Rep.{0} (ZMod p) P) (f : A ⟶ B), Function.Surjective f.hom ∧
      FiniteDimensional (ZMod p) B ∧ finrank (ZMod p) B = m := by
  let k := ZMod p
  generalize hr : finrank k A = r at *
  induction r using Nat.strongRecOn generalizing A with
  | ind r ih =>
    have hmr : m ≤ r := hm
    by_cases same : m = r
    · exact ⟨A, 𝟙 A, Function.surjective_id, inferInstance, hr.trans same.symm⟩
    obtain ⟨v, hv⟩ := exists_nonzero_invariant hp A (by
      change 0 < finrank k A
      omega)
    let t : Rep.trivial k P k ⟶ A := {
      hom'.toLinearMap := (LinearMap.toSpanSingleton k A v.1)
      hom'.isIntertwining' := fun g => by

        apply LinearMap.ext
        intro x
        change x • v.1 = A.ρ g (x • v.1)
        rw [map_smul, v.2 g] }
    let C := quotientRange t
    letI : FiniteDimensional k C := by
      change FiniteDimensional k (A ⧸ LinearMap.range t.hom.toLinearMap)
      infer_instance
    have hinj : Function.Injective t.hom.toLinearMap :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton k hv)
    have hC : finrank k C + 1 = r := by
      have dim := (LinearMap.range t.hom.toLinearMap).finrank_quotient_add_finrank
      rw [LinearMap.finrank_range_of_inj hinj] at dim
      change finrank k C + finrank k k = finrank k A at dim
      simpa only [Module.finrank_self, hr] using! dim
    obtain ⟨B, f, hf, hfin, hdim⟩ :=
      ih (finrank k C) (by omega) C rfl (by omega)
    exact ⟨B, quotientRangeMap t ≫ f, hf.comp (quotientRangeMap_surjective t), hfin, hdim⟩

theorem exists_basis_from_maxima {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V]
    (π : MannOdd.Thompson.thompson p P →* Multiplicative V) (hπ : Function.Surjective π) :
    ∃ b : Basis (Fin (finrank (ZMod p) V)) (ZMod p) V, ∀ i,
      ∃ (x : MannOdd.Thompson.thompson p P) (E : Subgroup P),
        E ∈ MannOdd.Transport.MaximumElementaryAt p P ∧ (x : P) ∈ E ∧ (π x).toAdd = b i := by
  classical
  let k := ZMod p
  let J := MannOdd.Thompson.thompson p P
  let s : Set V := {v | ∃ (x : J) (E : Subgroup P),
    E ∈ MannOdd.Transport.MaximumElementaryAt p P ∧ (x : P) ∈ E ∧ (π x).toAdd = v}
  let S := Submodule.span k s
  let H : Subgroup J := {
    carrier := {x | (π x).toAdd ∈ S}
    one_mem' := by change (π 1).toAdd ∈ S; rw [map_one]; exact S.zero_mem
    mul_mem' := fun {x y} hx hy => by
      change (π (x * y)).toAdd ∈ S
      rw [map_mul]
      exact S.add_mem hx hy
    inv_mem' := fun {x} hx => by
      change (π x⁻¹).toAdd ∈ S
      rw [map_inv]
      exact S.neg_mem hx }
  have hJ : J ≤ H.map J.subtype := by
    apply sSup_le
    intro E hE x hx
    let j : J := ⟨x, MannOdd.Thompson.maximum_le hE hx⟩
    refine ⟨j, ?_, rfl⟩
    exact Submodule.subset_span ⟨j, E, hE, hx, rfl⟩
  have hspan : S = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨x, hx⟩ := hπ (Multiplicative.ofAdd v)
    obtain ⟨y, hy, hyx⟩ := hJ x.2
    have hyx' : y = x := Subtype.ext hyx
    rw [← hyx'] at hx
    rw [← show (π y).toAdd = v from congrArg Multiplicative.toAdd hx]
    exact hy
  obtain ⟨t, ht, hts, hli⟩ := exists_linearIndependent k s
  have htop : ⊤ ≤ Submodule.span k (Set.range ((↑) : t → V)) := by
    rw [Subtype.range_coe, hts]
    exact hspan.ge
  let b := Basis.mk hli htop
  letI : Finite V := Module.finite_of_finite k
  letI : Fintype t := Fintype.ofFinite t
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  refine ⟨b.reindex e, fun i => ?_⟩
  rw [Basis.reindex_apply, show b (e.symm i) = (e.symm i : V) from Basis.mk_apply _ _ _]
  exact ht (e.symm i).property

open PeriodicAutomorphismSequences.Elementary

def generatorMap {G H : Type} [Group G] [Group H] (p : Nat) (f : G →* H) :
    modPAbelianization p G →* modPAbelianization p H :=
  QuotientGroup.map _ _ (Group.Abelianization.map f) (by
    rintro _ ⟨a, rfl⟩
    refine ⟨Group.Abelianization.map f a, ?_⟩
    exact (map_pow (Group.Abelianization.map f) a p).symm)

@[simp] theorem generatorMap_projection {G H : Type} [Group G] [Group H]
    (p : Nat) (f : G →* H) (a : G) :
    generatorMap p f (modPProjection p G a) = modPProjection p H (f a) := by
  change QuotientGroup.mk' _ (Group.Abelianization.map f (Group.Abelianization.of a)) =
    QuotientGroup.mk' _ (Group.Abelianization.of (f a))
  rw [Group.Abelianization.map_of]

noncomputable def generatorRepresentation {G : Type} [Group G] (p : Nat)
    (α : P →* MulAut G) : Rep (ZMod p) P :=
  Rep.of (X := Additive (modPAbelianization p G)) {
    toFun := fun g => (generatorMap p (α g).toMonoidHom).toAdditive.toZModLinearMap p
    map_one' := by
      apply LinearMap.ext
      intro x
      obtain ⟨a, ha⟩ := modPProjection_surjective p G x.toMul
      change generatorMap p (α 1).toMonoidHom x.toMul = x.toMul
      rw [← ha, generatorMap_projection, map_one]
      rfl
    map_mul' := fun g h => by
      apply LinearMap.ext
      intro x
      obtain ⟨a, ha⟩ := modPProjection_surjective p G x.toMul
      change generatorMap p (α (g * h)).toMonoidHom x.toMul =
        generatorMap p (α g).toMonoidHom (generatorMap p (α h).toMonoidHom x.toMul)
      rw [← ha, generatorMap_projection, generatorMap_projection,
        generatorMap_projection, map_mul]
      rfl }

noncomputable def relativeGenerators (p : Nat) (J T : Subgroup P) [J.Normal] [T.Normal] :
    Rep (ZMod p) P :=
  let q := QuotientGroup.mk' T
  letI := (inferInstance : J.Normal).map q (QuotientGroup.mk'_surjective T)
  generatorRepresentation p ((MulAut.conjNormal (H := J.map q)).comp q)

noncomputable def generatorProjection (p : Nat) (J T : Subgroup P) [J.Normal] [T.Normal] :
    J →* Multiplicative (relativeGenerators p J T) :=
  let q := QuotientGroup.mk' T
  (modPProjection p (J.map q)).comp (q.subgroupMap J)

theorem generatorProjection_surjective (p : Nat) (J T : Subgroup P) [J.Normal] [T.Normal] :
    Function.Surjective (generatorProjection p J T) :=
  (modPProjection_surjective p _).comp ((QuotientGroup.mk' T).subgroupMap_surjective J)

theorem generatorProjection_conj (p : Nat) (J T : Subgroup P) [J.Normal] [T.Normal]
    (g : P) (j : J) :
    (generatorProjection p J T (MulAut.conjNormal g j)).toAdd =
      (relativeGenerators p J T).ρ g (generatorProjection p J T j).toAdd := by
  let q := QuotientGroup.mk' T
  letI := (inferInstance : J.Normal).map q (QuotientGroup.mk'_surjective T)
  change modPProjection p (J.map q) (q.subgroupMap J (MulAut.conjNormal g j)) =
    generatorMap p (MulAut.conjNormal (q g)).toMonoidHom
      (modPProjection p (J.map q) (q.subgroupMap J j))
  rw [generatorMap_projection]
  apply congrArg (modPProjection p (J.map q))
  apply Subtype.ext
  change q (g * (j : P) * g⁻¹) = q g * q j * (q g)⁻¹
  rw [map_mul, map_mul, map_inv]

noncomputable def projectToQuotient (J T : Subgroup P) [J.Normal] [T.Normal]
    {W : Rep (ZMod p) P} (f : relativeGenerators p J T ⟶ W) : J →* Multiplicative W :=
  (f.hom.toLinearMap.toAddMonoidHom.toMultiplicative).comp (generatorProjection p J T)

theorem projectToQuotient_surjective (J T : Subgroup P) [J.Normal] [T.Normal]
    {W : Rep (ZMod p) P} (f : relativeGenerators p J T ⟶ W)
    (hf : Function.Surjective f.hom) : Function.Surjective (projectToQuotient J T f) := by
  intro w
  obtain ⟨v, hv⟩ := hf w.toAdd
  obtain ⟨j, hj⟩ := generatorProjection_surjective p J T (Multiplicative.ofAdd v)
  refine ⟨j, ?_⟩
  change f.hom (generatorProjection p J T j).toAdd = w.toAdd
  rw [hj]
  exact hv

theorem quotientKernel_normal (J T : Subgroup P) [J.Normal] [T.Normal]
    {W : Rep (ZMod p) P} (f : relativeGenerators p J T ⟶ W) :
    ((projectToQuotient J T f).ker.map J.subtype).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ g
  refine ⟨MulAut.conjNormal g x, ?_, rfl⟩
  change f.hom (generatorProjection p J T (MulAut.conjNormal g x)).toAdd = 0
  change f.hom (generatorProjection p J T x).toAdd = 0 at hx
  rw [generatorProjection_conj, Rep.hom_comm_apply, hx, map_zero]

theorem le_quotientKernel (J T : Subgroup P) [J.Normal] [T.Normal] (hTJ : T ≤ J)
    {W : Rep (ZMod p) P} (f : relativeGenerators p J T ⟶ W) :
    T ≤ (projectToQuotient J T f).ker.map J.subtype := by
  intro t ht
  let j : J := ⟨t, hTJ ht⟩
  refine ⟨j, ?_, rfl⟩
  have hq : (QuotientGroup.mk' T).subgroupMap J j = 1 :=
    Subtype.ext ((QuotientGroup.eq_one_iff t).mpr ht)
  have hp : generatorProjection p J T j = 1 := by
    change modPProjection p _ ((QuotientGroup.mk' T).subgroupMap J j) = 1
    rw [hq, map_one]
  change f.hom (generatorProjection p J T j).toAdd = 0
  rw [hp]
  exact f.hom.toLinearMap.map_zero

theorem exists_normal_elementary_quotient [Finite P] (hp : IsPGroup p P)
    (J T : Subgroup P) [J.Normal] [T.Normal] (hTJ : T ≤ J)
    (m : Nat) (hm : m ≤ finrank (ZMod p) (relativeGenerators p J T)) :
    ∃ (W : Rep (ZMod p) P) (f : relativeGenerators p J T ⟶ W), Function.Surjective f.hom ∧
      FiniteDimensional (ZMod p) W ∧ finrank (ZMod p) W = m ∧
      Function.Surjective (projectToQuotient J T f) ∧
      ((projectToQuotient J T f).ker.map J.subtype).Normal ∧
      T ≤ (projectToQuotient J T f).ker.map J.subtype ∧
      (projectToQuotient J T f).ker.map J.subtype ≤ J := by
  letI : FiniteDimensional (ZMod p) (relativeGenerators p J T) := by
    change FiniteDimensional (ZMod p)
      (Additive (modPAbelianization p (J.map (QuotientGroup.mk' T))))
    infer_instance
  obtain ⟨W, f, hf, hW, dim⟩ := exists_equivariant_quotient hp (relativeGenerators p J T) m hm
  exact ⟨W, f, hf, hW, dim, projectToQuotient_surjective J T f hf, quotientKernel_normal J T f,
    le_quotientKernel J T hTJ f, fun x ⟨j, _, hj⟩ => hj ▸ j.2⟩

theorem generatorProjection_proper [Finite P] (hp : IsPGroup p P)
    (J T : Subgroup P) [J.Normal] [T.Normal] (E : Subgroup P) (hTE : T ≤ E) (hE : E < J) :
    (E.subgroupOf J).map (generatorProjection p J T) ≠ ⊤ := by
  let q := QuotientGroup.mk' T
  let H := J.map q
  let u := q.subgroupMap J
  let K := (E.subgroupOf J).map u
  have hH : IsPGroup p H := (hp.to_quotient T).to_subgroup H
  intro ht
  have hm : K.map (modPProjection p H) = ⊤ := by
    change ((E.subgroupOf J).map u).map (modPProjection p H) = ⊤
    rwa [Subgroup.map_map]
  have hK : K = ⊤ := by
    apply frattini_nongenerating
    rw [MannOdd.frattini_eq_modP_ker hH, ← Subgroup.comap_map_eq, hm, Subgroup.comap_top]
  have hker : u.ker ≤ E.subgroupOf J := by
    intro x hx
    exact hTE ((QuotientGroup.eq_one_iff (x : P)).mp
      (congrArg Subtype.val (show u x = 1 from hx)))
  have hfull := congrArg (Subgroup.comap u) hK
  change ((E.subgroupOf J).map u).comap u = (⊤ : Subgroup H).comap u at hfull
  rw [Subgroup.comap_map_eq_self hker, Subgroup.comap_top] at hfull
  exact (not_le_of_gt hE) fun x hx => show (⟨x, hx⟩ : J) ∈ E.subgroupOf J from hfull.ge trivial

theorem projectToQuotient_proper_of_full_rank [Finite P] (hp : IsPGroup p P)
    (J T : Subgroup P) [J.Normal] [T.Normal] (E : Subgroup P) (hTE : T ≤ E) (hE : E < J)
    {W : Rep (ZMod p) P} [FiniteDimensional (ZMod p) W]
    (f : relativeGenerators p J T ⟶ W) (hf : Function.Surjective f.hom)
    (hd : finrank (ZMod p) W = finrank (ZMod p) (relativeGenerators p J T)) :
    (E.subgroupOf J).map (projectToQuotient J T f) ≠ ⊤ := by
  letI : FiniteDimensional (ZMod p) (relativeGenerators p J T) := by
    change FiniteDimensional (ZMod p)
      (Additive (modPAbelianization p (J.map (QuotientGroup.mk' T))))
    infer_instance
  let L := f.hom.toLinearMap.toAddMonoidHom.toMultiplicative
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.hom.toLinearMap) hd.symm).mpr hf
  intro ht
  have hmap : ((E.subgroupOf J).map (generatorProjection p J T)).map L = ⊤ := by
    rwa [Subgroup.map_map]
  have hc := congrArg (Subgroup.comap L) hmap
  rw [Subgroup.comap_map_eq_self_of_injective hi, Subgroup.comap_top] at hc
  exact generatorProjection_proper hp J T E hTE hE hc

open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Thompson

omit [Fact p.Prime] in

theorem maximum_lt_thompson [Finite P] (hmany : ¬ Subsingleton (MaximumElementaryAt p P))
    {E : Subgroup P} (hE : E ∈ MaximumElementaryAt p P) : E < thompson p P := by
  refine lt_of_le_of_ne (maximum_le hE) ?_
  intro h
  apply hmany
  have same (F : MaximumElementaryAt p P) : (F : Subgroup P) = E :=
    Subgroup.eq_of_le_of_card_ge ((maximum_le F.property).trans_eq h.symm) (F.property.2 E hE.1)
  exact ⟨fun F K => Subtype.ext ((same F).trans (same K).symm)⟩

theorem two_le_thompson_generator_rank [Finite P] (hp : IsPGroup p P)
    (hmany : ¬ Subsingleton (MaximumElementaryAt p P)) :
    2 ≤ finrank (ZMod p) (relativeGenerators p (thompson p P)
      (elementaryCenter (thompson p P) p)) := by
  let J := thompson p P
  let T := elementaryCenter J p
  let q := QuotientGroup.mk' T
  let H := J.map q
  let u := q.subgroupMap J
  by_contra! small
  change finrank (ZMod p) (Additive (modPAbelianization p H)) < 2 at small
  letI : IsCyclic H := isCyclic_of_modP_finrank_le_one p
    ((hp.to_quotient T).to_subgroup H) (Nat.le_of_lt_succ small)
  have hk : u.ker ≤ Subgroup.center J := by
    intro x hx
    have ht : (x : P) ∈ T := (QuotientGroup.eq_one_iff (x : P)).mp
      (congrArg Subtype.val (show u x = 1 from hx))
    exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext ((ht.2.1 y.1 y.2).symm)
  apply hmany
  have leall (E F : MaximumElementaryAt p P) : E.1 ≤ F.1 := by
    intro x hx
    apply MannOdd.StrictTransport.mem_maximum_of_commuting F.property (E.property.1.1 x hx)
    intro y hy
    let a : J := ⟨x, maximum_le E.property hx⟩
    let b : J := ⟨y, maximum_le F.property hy⟩
    exact congrArg Subtype.val ((u.isMulCommutative_of_isCyclic_of_ker_le_center hk).is_comm.comm a b)
  exact ⟨fun E F => Subtype.ext (le_antisymm (leall E F) (leall F E))⟩

theorem nine_le_card_of_noncyclic [Finite P] (hp : IsPGroup p P) (hodd : p ≠ 2)
    (hnc : ¬ IsCyclic P) : 9 ≤ Nat.card P := by
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  have hn2 : 2 ≤ n := by
    by_contra! hs
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · have hone : Nat.card P = 1 := hn.trans (pow_zero _)
      letI := (Nat.card_eq_one_iff_unique.mp hone).1
      exact hnc inferInstance
    · exact hnc (isCyclic_of_prime_card (hn.trans (pow_one _)))
  have hp' := (Fact.out : p.Prime).two_le
  have hp3 : 3 ≤ p := by omega
  rw [hn]
  exact (Nat.pow_le_pow_left hp3 2).trans (Nat.pow_le_pow_right (by omega) hn2)

section AmbientImage
variable {B : Type} [Group B] {J : Subgroup P} (ψ : J →* B)
  [(ψ.ker.map J.subtype).Normal]

theorem ambientImage_kernel :
    ((QuotientGroup.mk' (ψ.ker.map J.subtype)).subgroupMap J).ker = ψ.ker := by
  ext j
  constructor
  · intro h
    have hx := (QuotientGroup.eq_one_iff (j : P)).mp
      (congrArg Subtype.val (show (QuotientGroup.mk' _).subgroupMap J j = 1 from h))
    obtain ⟨a, ha, he⟩ := hx
    exact (show a = j from Subtype.ext he) ▸ ha
  · intro hj
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff (j : P)).mpr ⟨j, hj, rfl⟩

noncomputable def ambientImageEquiv (hψ : Function.Surjective ψ) :
    J.map (QuotientGroup.mk' (ψ.ker.map J.subtype)) ≃* B :=
  let q := QuotientGroup.mk' (ψ.ker.map J.subtype)
  let a := QuotientGroup.quotientKerEquivOfSurjective (q.subgroupMap J) (q.subgroupMap_surjective J)
  a.symm.trans ((QuotientGroup.quotientMulEquivOfEq (ambientImage_kernel ψ)).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ))

@[simp] theorem ambientImageEquiv_apply (hψ : Function.Surjective ψ) (j : J) :
    ambientImageEquiv ψ hψ ((QuotientGroup.mk' (ψ.ker.map J.subtype)).subgroupMap J j) = ψ j := by
  let q := QuotientGroup.mk' (ψ.ker.map J.subtype)
  let a := QuotientGroup.quotientKerEquivOfSurjective (q.subgroupMap J) (q.subgroupMap_surjective J)
  have h : a.symm (q.subgroupMap J j) = QuotientGroup.mk' _ j :=
    a.symm_apply_apply (QuotientGroup.mk' _ j)
  change QuotientGroup.quotientKerEquivOfSurjective ψ hψ
    (QuotientGroup.quotientMulEquivOfEq (ambientImage_kernel ψ) (a.symm (q.subgroupMap J j))) = _
  rw [h]
  rfl

theorem card_image_lt_of_projection_proper [Finite P] (hψ : Function.Surjective ψ)
    (E : Subgroup P) (hE : E ≤ J) (hproper : (E.subgroupOf J).map ψ ≠ ⊤) :
    Nat.card (E.map (QuotientGroup.mk' (ψ.ker.map J.subtype))) <
      Nat.card (J.map (QuotientGroup.mk' (ψ.ker.map J.subtype))) := by
  let q := QuotientGroup.mk' (ψ.ker.map J.subtype)
  by_contra! small
  have heq : E.map q = J.map q := Subgroup.eq_of_le_of_card_ge (Subgroup.map_mono hE) small
  apply hproper
  apply top_unique
  intro w _
  obtain ⟨j, hj⟩ := hψ w
  have hm : q j ∈ E.map q := heq.symm ▸ ⟨j, j.2, rfl⟩
  obtain ⟨a, ha, haj⟩ := hm
  let a' : J := ⟨a, hE ha⟩
  have same : q.subgroupMap J a' = q.subgroupMap J j := Subtype.ext haj
  have he := congrArg (ambientImageEquiv ψ hψ) same
  change ambientImageEquiv ψ hψ ((QuotientGroup.mk' _).subgroupMap J a') =
    ambientImageEquiv ψ hψ ((QuotientGroup.mk' _).subgroupMap J j) at he
  simp only [ambientImageEquiv_apply] at he
  exact ⟨a', ha, he.trans hj⟩

end AmbientImage
end MannOdd.ElementaryQuotients

namespace MannOdd.OuterQuotient
universe u v w
variable {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]

abbrev innerAut (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

@[simp] theorem congr_conj (e : G ≃* H) (g : G) :
    (MulAut.congr e) (MulAut.conj g) = MulAut.conj (e g) := by
  ext h
  change e (g * e.symm h * g⁻¹) = e g * h * (e g)⁻¹
  simp

instance instInnerAutNormal (G : Type*) [Group G] : (innerAut G).Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ α
    refine ⟨α x, ?_⟩
    ext y
    change α x * y * (α x)⁻¹ = α (x * α.symm y * x⁻¹)
    simp

theorem ker_inner_marking : (MulAut.conj : G →* MulAut G).ker = Subgroup.center G := by
  ext z
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h g
    have hg := DFunLike.congr_fun h g
    change z * g * z⁻¹ = g at hg
    exact (mul_inv_eq_iff_eq_mul.mp hg).symm
  · intro h
    ext g
    change z * g * z⁻¹ = g
    exact mul_inv_eq_iff_eq_mul.mpr (h g).symm

theorem map_innerAut (e : G ≃* H) :
    (innerAut G).map (MulAut.congr e).toMonoidHom = innerAut H := by
  ext f
  constructor
  · rintro ⟨a, ⟨g, rfl⟩, rfl⟩
    exact ⟨e g, (congr_conj e g).symm⟩
  · rintro ⟨h, rfl⟩
    refine ⟨MulAut.conj (e.symm h), ⟨e.symm h, rfl⟩, ?_⟩
    simpa using! congr_conj e (e.symm h)

theorem mem_centralizer_inner_iff (α : MulAut G) :
    α ∈ Subgroup.centralizer (innerAut G : Set (MulAut G)) ↔
      ∀ g : G, α g * g⁻¹ ∈ Subgroup.center G := by
  have natural (g : G) : MulAut.conj (α g) * α = α * MulAut.conj g := by
    ext x
    change α g * α x * (α g)⁻¹ = α (g * x * g⁻¹)
    simp
  have disp (g : G) : α g * g⁻¹ ∈ Subgroup.center G ↔
      MulAut.conj (α g) = MulAut.conj g := by
    rw [← ker_inner_marking, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  constructor
  · intro h g
    apply (disp _).2
    apply mul_right_cancel (b := α)
    exact (natural g).trans ((Subgroup.mem_centralizer_iff.mp h _ ⟨g, rfl⟩).symm)
  · intro h
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨g, rfl⟩
    exact (congrArg (· * α) ((disp g).1 (h g)).symm).trans (natural g)

def centralDisplacement (α : MulAut G)
    (hα : α ∈ Subgroup.centralizer (innerAut G : Set (MulAut G))) : G →* Subgroup.center G where
  toFun g := ⟨α g * g⁻¹, (mem_centralizer_inner_iff α).1 hα g⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by
    apply Subtype.ext
    change α (x * y) * (x * y)⁻¹ = (α x * x⁻¹) * (α y * y⁻¹)
    have hc := Subgroup.mem_center_iff.mp ((mem_centralizer_inner_iff α).1 hα y) x⁻¹
    simp only [map_mul, mul_inv_rev]
    calc
      α x * α y * (y⁻¹ * x⁻¹) = α x * ((α y * y⁻¹) * x⁻¹) := by group
      _ = α x * (x⁻¹ * (α y * y⁻¹)) := by rw [← hc]
      _ = α x * x⁻¹ * (α y * y⁻¹) := by group

section CentralizerAction
variable {A M : Type*} [Group A] [Group M]
end CentralizerAction
section Representatives
variable {A Q M : Type*} [Group A] [Group Q] [CommGroup M]
end Representatives
section FirstCohomology
open MannOdd.RelativeCocycles
variable {A Q M : Type*} [Group A] [Group Q] [CommGroup M]
variable (χ : A →* Q) (hχ : Function.Surjective χ)
    (j : M →* A) (hj : Function.Injective j)
    (ρ : Q →* MulAut M) (hact : ∀ a m, j (ρ (χ a) m) = a * j m * a⁻¹)
    (hcentral : Subgroup.centralizer (χ.ker : Set A) = j.range)
    (S : cocycles ρ → MulAut A) (hS : ∀ d a, S d a = j (d.1 (χ a)) * a)
end FirstCohomology
end MannOdd.OuterQuotient

section
open Polynomial Module
namespace MannOdd.CyclicOuterNorm
variable (p : ℕ) [Fact p.Prime]

private theorem frobenius_identity (n : ℕ) :
    (X - 1 : Polynomial (ZMod p)) ^ p ^ n = X ^ p ^ n - 1 := by
  rw [sub_pow_expChar_pow, one_pow]

theorem cyclic_geom_polynomial (n : ℕ) :
    ∑ i ∈ Finset.range (p ^ n), (X : Polynomial (ZMod p)) ^ i =
      (X - 1) ^ (p ^ n - 1) := by
  have hx : (X - 1 : Polynomial (ZMod p)) ≠ 0 := by
    simpa using! X_sub_C_ne_zero (1 : ZMod p)
  apply mul_right_cancel₀ hx
  rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos),
    frobenius_identity]

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

theorem displacement_nilpotent (T : Module.End (ZMod p) V) (n : ℕ) (hT : T ^ p ^ n = 1) :
    (T - 1) ^ p ^ n = 0 := by
  have h := congrArg (Polynomial.aeval T) (frobenius_identity p n)
  simpa only [map_pow, map_sub, map_one, Polynomial.aeval_X, hT, sub_self] using! h

section Representation
open MannOdd.Restriction groupCohomology
variable {G : Type} [Group G]
end Representation
section OuterCounting
open MannOdd.OuterQuotient MannOdd.RelativeCocycles
variable {A Q M : Type} [Group A] [Group Q] [CommGroup M] (ρ : Q →* MulAut M)
    [Module (ZMod p) (Additive M)]
end OuterCounting
end MannOdd.CyclicOuterNorm
end

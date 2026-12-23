import FiniteAutomorphismCycles.PrimeActions

/-! Split the complete quotient off at every phase of a returning sequence. -/

open scoped IsMulCommutative

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates

def InnerHypercentralAction (G : Type*) [Group G] : Prop :=
  ∀ x : G, ∃ h : hypercenter G,
    ∃ d : centralizer (hypercenter G : Set G), x = (h : G) * (d : G)

namespace CompleteSplitting
variable (G : Type*) [Group G]

def complement : Subgroup (MulAut G) :=
  (centralizer (hypercenter G : Set G)).map MulAut.conj

instance complement_normal : (complement G).Normal where
  conj_mem := by
    rintro _ ⟨d, hd, rfl⟩ a
    refine ⟨a d, (characteristic_iff_le_comap.mp inferInstance a) hd, ?_⟩
    exact (fullActor G).natural a d

theorem central_intersection (hi : InnerHypercentralAction G)
    {x : G} (hx : x ∈ hypercenter G) (hd : x ∈ centralizer (hypercenter G : Set G)) :
    x ∈ center G := by
  apply mem_center_iff.mpr
  intro y
  obtain ⟨h, d, rfl⟩ := hi y
  calc
    (h : G) * (d : G) * x = (h : G) * ((d : G) * x) := mul_assoc _ _ _
    _ = (h : G) * (x * (d : G)) := by rw [← d.property x hx]
    _ = ((h : G) * x) * (d : G) := (mul_assoc _ _ _).symm
    _ = (x * (h : G)) * (d : G) := by rw [hd h h.property]
    _ = x * ((h : G) * (d : G)) := mul_assoc _ _ _

variable [Finite G]

theorem complement_disjoint (hi : InnerHypercentralAction G)
    (hq : q G = q (MulAut G)) : Disjoint (hypercenter (MulAut G)) (complement G) := by
  apply disjoint_iff_inf_le.mpr
  rintro a ⟨ha, d, hd, rfl⟩
  have hdH : d ∈ hypercenter G := by
    change d ∈ (hypercenter (MulAut G)).comap (fullActor G).conj at ha
    rwa [(fullActor G).preimage_hypercenter hq] at ha
  have hz := central_intersection G hi hdH hd
  rw [← conj_ker_eq_center] at hz
  exact hz

theorem complement_factorization (hi : InnerHypercentralAction G)
    (hq : q G = q (MulAut G)) (a : MulAut G) :
    ∃ b : hypercenter (MulAut G), ∃ e : complement G, a = (b : MulAut G) * (e : MulAut G) := by
  obtain ⟨x, b, ha⟩ := (fullActor G).factorization hq a
  obtain ⟨h, d, hx⟩ := hi x
  have hch : MulAut.conj (h : G) ∈ hypercenter (MulAut G) := by
    change (h : G) ∈ (hypercenter (MulAut G)).comap (fullActor G).conj
    rw [(fullActor G).preimage_hypercenter hq]
    exact h.property
  have hcd : MulAut.conj (d : G) ∈ complement G := ⟨d, d.property, rfl⟩
  have hc := Subgroup.commute_of_normal_of_disjoint (hypercenter (MulAut G))
    (complement G) inferInstance inferInstance (complement_disjoint G hi hq)
    b (MulAut.conj (d : G)) b.property hcd
  refine ⟨⟨MulAut.conj (h : G) * b, (hypercenter (MulAut G)).mul_mem hch b.property⟩,
    ⟨MulAut.conj (d : G), hcd⟩, ?_⟩
  change a = (MulAut.conj (h : G) * b) * MulAut.conj (d : G)
  rw [ha, hx]
  change MulAut.conj ((h : G) * (d : G)) * b = _
  rw [map_mul, mul_assoc, hc.eq.symm, ← mul_assoc]

noncomputable def productEquiv (hi : InnerHypercentralAction G)
    (hq : q G = q (MulAut G)) :
    hypercenter (MulAut G) × complement G ≃* MulAut G := by
  let f := (hypercenter (MulAut G)).subtype.noncommCoprod (complement G).subtype
    (fun b e => Subgroup.commute_of_normal_of_disjoint _ _ inferInstance inferInstance
      (complement_disjoint G hi hq) b e b.property e.property)
  apply MulEquiv.ofBijective f
  constructor
  · apply (MonoidHom.noncommCoprod_injective _ _ _).mpr
    refine ⟨Subtype.val_injective, Subtype.val_injective, ?_⟩
    simpa only [Subgroup.range_subtype] using! complement_disjoint G hi hq
  · intro a
    obtain ⟨b, e, he⟩ := complement_factorization G hi hq a
    exact ⟨(b, e), he.symm⟩

@[simp] theorem productEquiv_apply (hi : InnerHypercentralAction G)
    (hq : q G = q (MulAut G)) (x : hypercenter (MulAut G) × complement G) :
    productEquiv G hi hq x = (x.1 : MulAut G) * (x.2 : MulAut G) := rfl

def toQuotient : complement G →* (MulAut G ⧸ hypercenter (MulAut G)) :=
  (QuotientGroup.mk' (hypercenter (MulAut G))).comp (complement G).subtype

theorem toQuotient_bijective (hi : InnerHypercentralAction G)
    (hq : q G = q (MulAut G)) : Function.Bijective (toQuotient G) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro e he
    apply Subtype.ext
    have heB : (e : MulAut G) ∈ hypercenter (MulAut G) :=
      (QuotientGroup.eq_one_iff _).mp he
    exact (disjoint_iff_inf_le.mp (complement_disjoint G hi hq)) ⟨heB, e.property⟩
  · intro z
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (hypercenter (MulAut G)) z
    obtain ⟨b, e, rfl⟩ := complement_factorization G hi hq a
    refine ⟨e, ?_⟩
    have hb : QuotientGroup.mk' (hypercenter (MulAut G)) (b : MulAut G) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr b.property
    change QuotientGroup.mk' _ (e : MulAut G) = QuotientGroup.mk' _ ((b : MulAut G) * e)
    rw [map_mul, hb, one_mul]

noncomputable def quotientEquiv (hi : InnerHypercentralAction G)
    (hq : q G = q (MulAut G)) : complement G ≃* (MulAut G ⧸ hypercenter (MulAut G)) :=
  MulEquiv.ofBijective (toQuotient G) (toQuotient_bijective G hi hq)

theorem complement_centerless (hi : InnerHypercentralAction G)
    (hq : q G = q (MulAut G)) : center (complement G) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  let e := quotientEquiv G hi hq
  have he : e x ∈ center (MulAut G ⧸ hypercenter (MulAut G)) := by
    apply mem_center_iff.mpr
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, mem_center_iff.mp hx z]
  rw [hypercenter_quotient_centerless] at he
  exact e.injective (he.trans (map_one e).symm)

theorem complement_complete (hi : InnerHypercentralAction G)
    (hq : q G = q (MulAut G)) (hqq : q (MulAut G) = q (MulAut (MulAut G))) :
    Function.Bijective (MulAut.conj : complement G →* MulAut (complement G)) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have hz : x ∈ center (complement G) := by
      rw [← conj_ker_eq_center]
      exact hx
    rwa [complement_centerless G hi hq] at hz
  · intro τ
    let d := productEquiv G hi hq
    let t : MulAut (MulAut G) :=
      (d.symm.trans (MulEquiv.prodCongr (MulEquiv.refl _) τ)).trans d
    obtain ⟨a, ha⟩ := (fullActor (MulAut G)).inner_on_quotient hqq t
    obtain ⟨b, e, rfl⟩ := complement_factorization G hi hq a
    refine ⟨e, ?_⟩
    apply MulEquiv.ext
    intro x
    apply (quotientEquiv G hi hq).injective
    have ht : t (x : MulAut G) = (τ x : MulAut G) := by
      have hdx : d.symm (x : MulAut G) = (1, x) := by
        apply d.injective
        simp only [MulEquiv.apply_symm_apply, d, productEquiv_apply, Subgroup.coe_one, one_mul]
      change d (MulEquiv.prodCongr (MulEquiv.refl _) τ (d.symm (x : MulAut G))) = _
      rw [hdx]
      change d (1, τ x) = _
      simp only [d, productEquiv_apply, Subgroup.coe_one, one_mul]
    have hx := ha (x : MulAut G)
    change QuotientGroup.mk' (hypercenter (MulAut G)) (t (x : MulAut G)) = _ at hx
    rw [ht] at hx
    have hb : QuotientGroup.mk' (hypercenter (MulAut G)) (b : MulAut G) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr b.property
    change QuotientGroup.mk' (hypercenter (MulAut G))
      ((e : MulAut G) * (x : MulAut G) * (e : MulAut G)⁻¹) =
        QuotientGroup.mk' (hypercenter (MulAut G)) (τ x : MulAut G)
    simpa only [map_mul, map_inv, hb, one_mul] using! hx.symm

theorem aut_splits_with_complete_complement (hi : InnerHypercentralAction G)
    (hq : q G = q (MulAut G)) (hqq : q (MulAut G) = q (MulAut (MulAut G))) :
    Nonempty (MulAut G ≃* hypercenter (MulAut G) × complement G) ∧
    Nonempty (complement G ≃* (G ⧸ hypercenter G)) ∧
    Function.Bijective (MulAut.conj : complement G →* MulAut (complement G)) := by
  exact ⟨⟨(productEquiv G hi hq).symm⟩,
    ⟨(quotientEquiv G hi hq).trans
      (hypercentralQuotientEquiv MulAut.conj (by rw [conj_ker_eq_center]) hq).symm⟩,
    complement_complete G hi hq hqq⟩

end CompleteSplitting
end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates HypercentralSylow

private theorem centralizes_of_same_conjugation {G : Type*} [Group G] (a g x : G)
    (h : g * x * g⁻¹ = a * x * a⁻¹) : x * (a⁻¹ * g) = (a⁻¹ * g) * x := by
  have he := mul_inv_eq_iff_eq_mul.mp h
  calc
    x * (a⁻¹ * g) = a⁻¹ * (a * x * a⁻¹ * g) := by group
    _ = a⁻¹ * (g * x) := by rw [he]
    _ = (a⁻¹ * g) * x := by group

variable {I : Type*} [Fintype I] (s : Equiv.Perm I)
    (X : I → Type*) [∀ i, Group (X i)] [∀ i, Finite (X i)]
    (α : ∀ i, X (s i) ≃* MulAut (X i))

theorem exists_prime_dvd_hypercenter_coordinate (p : ℕ) [hp : Fact p.Prime]
    (hc : p ∣ Nat.card (hypercenter (∀ i, X i))) :
    ∃ j, p ∣ Nat.card (hypercenter (X j)) := by
  classical
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hc
  have hzp : z ^ p = 1 := hz ▸ pow_orderOf_eq_one z
  have hzne : z ≠ 1 := by
    intro he
    rw [he, orderOf_one] at hz
    exact hp.out.ne_one hz.symm
  have hex : ∃ j, (z : ∀ i, X i) j ≠ 1 := by
    by_contra h
    push Not at h
    exact hzne (Subtype.ext (funext h))
  obtain ⟨j, hj⟩ := hex
  let w : hypercenter (X j) := ⟨z.val j, (mem_hypercenter_pi X z).mp z.property j⟩
  have hw : w ^ p = 1 := by
    apply Subtype.ext
    exact congrArg (fun t : hypercenter (∀ i, X i) => t.val j) hzp
  have hwne : w ≠ 1 := fun he => hj (congrArg Subtype.val he)
  have ho : orderOf w = p := orderOf_eq_prime_iff.mpr ⟨hw, hwne⟩
  exact ⟨j, ho ▸ orderOf_dvd_natCard w⟩

include α

theorem folded_inner_hypercentral_action
    (htrans : ∀ i j, ∃ n : ℕ, s^[n] i = j) : InnerHypercentralAction (∀ i, X i) := by
  classical
  let G := ∀ i, X i
  let H := hypercenter G
  let D := coordinateActor X
  let e := foldEquiv X s α
  intro g
  let φ : MulAut H := MulAut.conjNormal g
  have hlocal (p : ℕ) (hp : Fact p.Prime) (P : Sylow p H) :
      ∃ a : P, ∀ x : P, φ (x : H) = (a : H) * (x : H) * (a : H)⁻¹ := by
    by_cases hc : p ∣ Nat.card H
    · obtain ⟨j, hj⟩ := exists_prime_dvd_hypercenter_coordinate X p hc
      have hQ := cycle_common_p_elements_central X s α htrans p j hj
      obtain ⟨a, ha⟩ := PrimeAction.actsInner_of_common_quotient_p_elements_central
        D e (coordinateActor_admitsResidualGluing s X α) P hQ g
      obtain ⟨aH, haP, he⟩ := a.property
      change (aH : G) = (a : G) at he
      refine ⟨⟨aH, haP⟩, ?_⟩
      intro x
      apply Subtype.ext
      have hx := ha ⟨((x : H) : G), ⟨x.val, x.property, rfl⟩⟩
      change g * ((x : H) : G) * g⁻¹ =
        (aH : G) * ((x : H) : G) * (aH : G)⁻¹
      simpa only [he] using! hx
    · have hcard : Nat.card P = 1 := P.isPGroup.card_eq_or_dvd.resolve_right
        (fun hd => hc (hd.trans (P : Subgroup H).card_subgroup_dvd_card))
      letI : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hcard).1
      refine ⟨1, ?_⟩
      intro x
      rw [Subsingleton.elim x 1]
      simp
  obtain ⟨a, ha⟩ := SylowAssembly.inner_of_inner_on_sylows H φ hlocal
  have hpoint (x : H) : g * (x : G) * g⁻¹ = (a : G) * (x : G) * (a : G)⁻¹ :=
    congrArg Subtype.val (DFunLike.congr_fun ha x)
  have hd : (a : G)⁻¹ * g ∈ centralizer (H : Set G) := by
    intro x hx
    exact centralizes_of_same_conjugation (a : G) g x (hpoint ⟨x, hx⟩)
  refine ⟨a, ⟨(a : G)⁻¹ * g, hd⟩, ?_⟩
  simp only [mul_inv_cancel_left]

theorem cycle_inner_hypercentral_action
    (htrans : ∀ i j, ∃ n : ℕ, s^[n] i = j) (i : I) : InnerHypercentralAction (X i) := by
  classical
  intro g
  obtain ⟨h, d, he⟩ := folded_inner_hypercentral_action s X α htrans (Pi.mulSingle i g)
  have hh := (mem_hypercenter_pi X h).mp h.property i
  have hd : (d : ∀ j, X j) i ∈ centralizer (hypercenter (X i) : Set (X i)) := by
    intro x hx
    have hxH : Pi.mulSingle i x ∈ hypercenter (∀ j, X j) := by
      apply (mem_hypercenter_pi X _).mpr
      intro j
      by_cases hji : j = i
      · subst j; simpa only [Pi.mulSingle_eq_same] using! hx
      · simpa only [Pi.mulSingle_eq_of_ne hji] using! (hypercenter (X j)).one_mem
    have hd' := congrArg (fun y : ∀ j, X j => y i) (d.property _ hxH)
    simpa only [Pi.mul_apply, Pi.mulSingle_eq_same] using! hd'
  refine ⟨⟨h.val i, hh⟩, ⟨d.val i, hd⟩, ?_⟩
  have he' := congrArg (fun y : ∀ j, X j => y i) he
  simpa only [Pi.mul_apply, Pi.mulSingle_eq_same] using! he'

end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates

def hypercenterCongr {G K : Type*} [Group G] [Group K] (e : G ≃* K) :
    hypercenter G ≃* hypercenter K where
  toFun x := ⟨e x, (equiv_mem_hypercenter e x).mpr x.property⟩
  invFun x := ⟨e.symm x, (equiv_mem_hypercenter e.symm x).mpr x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_mul' x y := Subtype.ext (e.map_mul x y)

theorem autCongr_conj {G K : Type*} [Group G] [Group K] (e : G ≃* K) (g : G) :
    MulAut.congr e (MulAut.conj g) = MulAut.conj (e g) := by
  apply MulEquiv.ext
  intro x
  change e (g * e.symm x * g⁻¹) = e g * x * (e g)⁻¹
  rw [map_mul, map_mul, map_inv, e.apply_symm_apply]

theorem complete_of_equiv {G K : Type*} [Group G] [Group K] (e : G ≃* K)
    (hc : Function.Bijective (MulAut.conj : G →* MulAut G)) :
    Function.Bijective (MulAut.conj : K →* MulAut K) := by
  constructor
  · intro x y hxy
    apply e.symm.injective
    apply hc.1
    apply (MulAut.congr e).injective
    simpa only [autCongr_conj, e.apply_symm_apply] using! hxy
  · intro τ
    obtain ⟨g, hg⟩ := hc.2 ((MulAut.congr e).symm τ)
    refine ⟨e g, ?_⟩
    rw [← autCongr_conj, hg, MulEquiv.apply_symm_apply]

variable {I : Type*} [Fintype I] (s : Equiv.Perm I)
    (X : I → Type*) [∀ i, Group (X i)] [∀ i, Finite (X i)]
    (α : ∀ i, X (s i) ≃* MulAut (X i))
include α

theorem cycle_aut_quotient_equalities (i : I) :
    q (X i) = q (MulAut (X i)) ∧
    q (MulAut (X i)) = q (MulAut (MulAut (X i))) := by
  have h (j : I) := ((cycle_quotients s X α j).1).trans (q_congr (α j))
  refine ⟨h i, ?_⟩
  exact (q_congr (α i)).symm.trans ((h (s i)).trans (q_congr (MulAut.congr (α i))))

theorem cycle_complete_splitting
    (htrans : ∀ i j, ∃ n : ℕ, s^[n] i = j) (i₀ : I) :
    Function.Bijective (MulAut.conj :
      (X i₀ ⧸ hypercenter (X i₀)) →* MulAut (X i₀ ⧸ hypercenter (X i₀))) ∧
    ∀ i, Nonempty (X i ≃* hypercenter (X i) × (X i₀ ⧸ hypercenter (X i₀))) := by
  have hlocal (i : I) := CompleteSplitting.aut_splits_with_complete_complement (X i)
    (cycle_inner_hypercentral_action s X α htrans i)
    (cycle_aut_quotient_equalities s X α i).1
    (cycle_aut_quotient_equalities s X α i).2
  refine ⟨complete_of_equiv (hlocal i₀).2.1.some (hlocal i₀).2.2, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := s.surjective i
  obtain ⟨d⟩ := (hlocal j).1
  let k := (hlocal j).2.1.some
  let qj := (cycle_common_quotients s X α htrans j i₀).some
  exact ⟨((α j).trans d).trans
    (MulEquiv.prodCongr (hypercenterCongr (α j).symm) (k.trans qj))⟩

end PeriodicAutomorphismSequences

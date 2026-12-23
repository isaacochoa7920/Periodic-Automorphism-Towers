import FiniteAutomorphismCycles.Imports

open scoped commutatorElement

namespace HypercenterCertificates
open Subgroup
variable {G : Type*} [Group G]

def hypercenter (G : Type*) [Group G] : Subgroup G :=
  ⨆ n : ℕ, upperCentralSeries G n

lemma mem_hypercenter {x : G} :
    x ∈ hypercenter G ↔ ∃ n : ℕ, x ∈ upperCentralSeries G n := by
  exact Subgroup.mem_iSup_of_directed (upperCentralSeries_mono G).directed_le

lemma upper_le_hypercenter (n : ℕ) : upperCentralSeries G n ≤ hypercenter G :=
  le_iSup (upperCentralSeries G) n

lemma center_le_hypercenter : center G ≤ hypercenter G := by
  simpa only [upperCentralSeries_one] using! (upper_le_hypercenter (G := G) 1)

lemma equiv_mem_hypercenter {K : Type*} [Group K] (e : G ≃* K) (x : G) :
    e x ∈ hypercenter K ↔ x ∈ hypercenter G := by
  simp only [mem_hypercenter]
  apply exists_congr
  intro n
  exact (congrArg (fun S : Subgroup G => x ∈ S) (comap_upperCentralSeries e n)).to_iff

instance hypercenter_characteristic : (hypercenter G).Characteristic := by
  apply Subgroup.characteristic_iff_comap_eq.mpr
  intro e
  ext x
  exact equiv_mem_hypercenter e x

lemma conj_ker_eq_center : (MulAut.conj : G →* MulAut G).ker = center G := by
  ext x
  simp only [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h y
    have h' := DFunLike.congr_fun h y
    change x * y * x⁻¹ = y at h'
    exact (mul_inv_eq_iff_eq_mul.mp h').symm
  · intro h
    ext y
    change x * y * x⁻¹ = y
    rw [← h y]
    simp

lemma preimage_upper_of_central_kernel {K : Type*} [Group K]
    (f : G →* K) (hf : f.ker ≤ center G) (n : ℕ) :
    (upperCentralSeries K n).comap f ≤ upperCentralSeries G (n + 1) := by
  induction n with
  | zero => simpa [upperCentralSeries_one] using! hf
  | succ n ih =>
    intro x hx
    apply mem_upperCentralSeries_succ_iff.mpr
    intro y
    apply ih
    change f (x * y * x⁻¹ * y⁻¹) ∈ upperCentralSeries K n
    simpa only [map_mul, map_inv] using!
      (mem_upperCentralSeries_succ_iff.mp hx) (f y)

lemma preimage_hypercenter_of_central_kernel {K : Type*} [Group K]
    (f : G →* K) (hf : f.ker ≤ center G) :
    (hypercenter K).comap f ≤ hypercenter G := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_hypercenter.mp hx
  exact upper_le_hypercenter (n + 1) (preimage_upper_of_central_kernel f hf n hn)

lemma hypercenter_eq_upper [Finite G] :
    ∃ n : ℕ, hypercenter G = upperCentralSeries G n := by
  classical
  let t : hypercenter G → ℕ := fun x => (mem_hypercenter.mp x.property).choose
  have ht (x : hypercenter G) : (x : G) ∈ upperCentralSeries G (t x) :=
    (mem_hypercenter.mp x.property).choose_spec
  obtain ⟨n, hn⟩ := Finite.exists_le t
  refine ⟨n, le_antisymm ?_ (upper_le_hypercenter n)⟩
  intro x hx
  exact upperCentralSeries_mono G (hn ⟨x, hx⟩) (ht ⟨x, hx⟩)

lemma ambient_upper_mem_subgroup (P : Subgroup G) (n : ℕ) (x : P)
    (hx : (x : G) ∈ upperCentralSeries G n) : x ∈ upperCentralSeries P n := by
  induction n generalizing x with
  | zero => simpa using! hx
  | succ n ih =>
    apply mem_upperCentralSeries_succ_iff.mpr
    intro y
    exact ih _ (mem_upperCentralSeries_succ_iff.mp hx (y : G))

instance hypercenter_nilpotent [Finite G] : Group.IsNilpotent (hypercenter G) := by
  obtain ⟨n, hn⟩ := hypercenter_eq_upper (G := G)
  constructor
  refine ⟨n, top_unique ?_⟩
  intro x _
  exact ambient_upper_mem_subgroup _ n x (hn ▸ x.property)

theorem hypercenter_quotient_centerless [Finite G] :
    center (G ⧸ hypercenter G) = ⊥ := by
  obtain ⟨n, hn⟩ := hypercenter_eq_upper (G := G)
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (hypercenter G) x
  change (QuotientGroup.mk' (hypercenter G)) g = 1
  apply (QuotientGroup.eq_one_iff g).mpr
  apply upper_le_hypercenter (n + 1)
  apply mem_upperCentralSeries_succ_iff.mpr
  intro y
  rw [← hn]
  apply (QuotientGroup.eq_one_iff (g * y * g⁻¹ * y⁻¹)).mp
  have hc := Subgroup.mem_center_iff.mp hx ((QuotientGroup.mk' (hypercenter G)) y)
  change (QuotientGroup.mk' (hypercenter G)) (g * y * g⁻¹ * y⁻¹) = 1
  simp only [map_mul, map_inv]
  rw [← hc]
  group

end HypercenterCertificates

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates

noncomputable def q (G : Type*) [Group G] : ℕ := Nat.card (G ⧸ hypercenter G)

variable {G A : Type*} [Group G] [Group A] [Finite G] [Finite A]

omit [Finite G] in

theorem q_le_of_central_kernel (c : G →* A) (hc : c.ker ≤ center G) : q G ≤ q A := by
  let f := (QuotientGroup.mk' (hypercenter A)).comp c
  have hk : f.ker = (hypercenter A).comap c := by
    ext x
    exact QuotientGroup.eq_one_iff (c x)
  have hlo : (hypercenter G).index ≤ f.ker.index :=
    index_antitone (hk ▸ preimage_hypercenter_of_central_kernel c hc)
  have hhi : f.ker.index ≤ q A := by
    rw [index_ker]
    exact Nat.card_le_card_of_injective f.range.subtype Subtype.val_injective
  exact hlo.trans hhi

omit [Finite G] in

theorem central_kernel_equality (c : G →* A) (hc : c.ker ≤ center G) (he : q G = q A) :
    (hypercenter A).comap c = hypercenter G ∧
      Function.Surjective ((QuotientGroup.mk' (hypercenter A)).comp c) := by
  let f := (QuotientGroup.mk' (hypercenter A)).comp c
  have hk : f.ker = (hypercenter A).comap c := by
    ext x
    exact QuotientGroup.eq_one_iff (c x)
  have hle : f.ker ≤ hypercenter G := hk ▸ preimage_hypercenter_of_central_kernel c hc
  have hlo : (hypercenter G).index ≤ f.ker.index := index_antitone hle
  have hhi : f.ker.index ≤ q A := by
    rw [index_ker]
    exact Nat.card_le_card_of_injective f.range.subtype Subtype.val_injective
  have hi : f.ker.index = (hypercenter G).index := le_antisymm (hhi.trans_eq he.symm) hlo
  have hker : f.ker = hypercenter G := by
    by_contra hn
    have hlt := index_strictAnti (lt_of_le_of_ne hle hn)
    exact (ne_of_lt hlt) hi.symm
  refine ⟨hk ▸ hker, ?_⟩
  have hs : Function.Surjective (QuotientGroup.kerLift f) :=
    ((QuotientGroup.kerLift_injective f).bijective_of_nat_card_le (by
      change q A ≤ f.ker.index
      rw [hi]
      exact he.ge)).2
  intro y
  obtain ⟨z, hz⟩ := hs y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective f.ker z
  exact ⟨x, hz⟩

noncomputable def hypercentralQuotientEquiv (c : G →* A)
    (hc : c.ker ≤ center G) (he : q G = q A) :
    (G ⧸ hypercenter G) ≃* (A ⧸ hypercenter A) :=
  let f := (QuotientGroup.mk' (hypercenter A)).comp c
  let h := central_kernel_equality c hc he
  let hk : f.ker = hypercenter G := by
    have hk' : f.ker = (hypercenter A).comap c := by
      ext x
      exact QuotientGroup.eq_one_iff (c x)
    exact hk'.trans h.1
  (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f h.2)

theorem q_le_aut : q G ≤ q (MulAut G) :=
  q_le_of_central_kernel MulAut.conj (by rw [conj_ker_eq_center])

noncomputable def quotientCongr (e : G ≃* A) :
    (G ⧸ hypercenter G) ≃* (A ⧸ hypercenter A) :=
  QuotientGroup.congr _ _ e (by
    ext a
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (equiv_mem_hypercenter e g).mpr hg
    · intro ha
      exact ⟨e.symm a, (equiv_mem_hypercenter e.symm a).mpr ha, e.apply_symm_apply a⟩)

omit [Finite G] [Finite A] in
theorem q_congr (e : G ≃* A) : q G = q A := Nat.card_congr (quotientCongr e).toEquiv

theorem stationary_of_le_successor {I : Type*} [Fintype I]
    (s : Equiv.Perm I) (a : I → ℕ) (h : ∀ i, a i ≤ a (s i)) : ∀ i, a i = a (s i) := by
  classical
  have he : ∑ i, a i = ∑ i, a (s i) := (Equiv.sum_comp s a).symm
  exact fun i => (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp he i (Finset.mem_univ i)

theorem cycle_quotients {I : Type*} [Fintype I]
    (s : Equiv.Perm I) (X : I → Type*) [∀ i, Group (X i)] [∀ i, Finite (X i)]
    (α : ∀ i, X (s i) ≃* MulAut (X i)) :
    ∀ i, q (X i) = q (X (s i)) ∧
      Nonempty ((X i ⧸ hypercenter (X i)) ≃*
        (X (s i) ⧸ hypercenter (X (s i)))) := by
  have hle (i) : q (X i) ≤ q (X (s i)) :=
    (q_le_aut (G := X i)).trans_eq (q_congr (α i)).symm
  have he := stationary_of_le_successor s (fun i => q (X i)) hle
  intro i
  refine ⟨he i, ⟨?_⟩⟩
  exact (hypercentralQuotientEquiv MulAut.conj (by rw [conj_ker_eq_center])
    ((he i).trans (q_congr (α i)))).trans (quotientCongr (α i)).symm

end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates

structure Actor (G A : Type*) [Group G] [Group A] where
  act : A →* MulAut G
  faithful : Function.Injective act
  conj : G →* A
  act_conj : ∀ x, act (conj x) = MulAut.conj x

namespace Actor
variable {G A : Type*} [Group G] [Group A] (D : Actor G A)

theorem ker_conj : D.conj.ker = center G := by
  ext x
  rw [← HypercenterCertificates.conj_ker_eq_center]
  change D.conj x = 1 ↔ MulAut.conj x = 1
  rw [← D.act_conj]
  exact ⟨fun h => by rw [h, map_one], fun h => D.faithful (h.trans (map_one D.act).symm)⟩

theorem natural (a : A) (x : G) :
    D.conj (D.act a x) = a * D.conj x * a⁻¹ := by
  apply D.faithful
  simp only [map_mul, map_inv, D.act_conj]
  ext y
  simp [MulAut.conj_apply, MulAut.mul_apply, map_mul, map_inv]

variable [Finite A]

theorem preimage_hypercenter (he : q G = q A) :
    (hypercenter A).comap D.conj = hypercenter G :=
  (central_kernel_equality D.conj (by rw [D.ker_conj]) he).1

theorem factorization (he : q G = q A) (a : A) :
    ∃ x : G, ∃ b : hypercenter A, a = D.conj x * (b : A) := by
  obtain ⟨x, hx⟩ := (central_kernel_equality D.conj (by rw [D.ker_conj]) he).2
    (QuotientGroup.mk' (hypercenter A) a)
  have hb : (D.conj x)⁻¹ * a ∈ hypercenter A := by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' (hypercenter A) (D.conj x))⁻¹ *
      QuotientGroup.mk' (hypercenter A) a = 1
    change QuotientGroup.mk' (hypercenter A) (D.conj x) =
      QuotientGroup.mk' (hypercenter A) a at hx
    rw [hx, inv_mul_cancel]
  exact ⟨x, ⟨_, hb⟩, by simp⟩

theorem displacement (he : q G = q A) (a : A) (ha : a ∈ hypercenter A) (x : G) :
    D.act a x / x ∈ hypercenter G := by
  rw [← D.preimage_hypercenter he]
  change D.conj (D.act a x / x) ∈ hypercenter A
  rw [map_div, D.natural]
  have hn := (inferInstance : (hypercenter A).Normal).conj_mem
    _ ((hypercenter A).inv_mem ha) (D.conj x)
  have hm := (hypercenter A).mul_mem ha hn
  simpa only [div_eq_mul_inv, mul_assoc] using! hm

theorem kernel_on_quotient [Finite G] (he : q G = q A) (a : A) :
    a ∈ hypercenter A ↔ ∀ x : G,
      QuotientGroup.mk' (hypercenter G) (D.act a x) = QuotientGroup.mk' (hypercenter G) x := by
  constructor
  · intro ha x
    exact QuotientGroup.eq_iff_div_mem.mpr (D.displacement he a ha x)
  · intro ha
    obtain ⟨g, b, rfl⟩ := D.factorization he a
    have hb (x : G) : QuotientGroup.mk' (hypercenter G) (D.act b x) =
        QuotientGroup.mk' (hypercenter G) x :=
      QuotientGroup.eq_iff_div_mem.mpr (D.displacement he b b.property x)
    have hg : QuotientGroup.mk' (hypercenter G) g ∈ center (G ⧸ hypercenter G) := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (hypercenter G) y
      have h := ha x
      simp only [map_mul, MulAut.mul_apply, D.act_conj, MulAut.conj_apply,
        map_inv, hb] at h
      exact (mul_inv_eq_iff_eq_mul.mp h).symm
    rw [hypercenter_quotient_centerless] at hg
    have hg' : g ∈ hypercenter G := (QuotientGroup.eq_one_iff g).mp hg
    have hcg : D.conj g ∈ hypercenter A := by
      change g ∈ (hypercenter A).comap D.conj
      rw [D.preimage_hypercenter he]
      exact hg'
    exact (hypercenter A).mul_mem hcg b.property

theorem inner_on_quotient [Finite G] (he : q G = q A) (a : A) :
    ∃ g : G, ∀ x : G,
      QuotientGroup.mk' (hypercenter G) (D.act a x) =
        QuotientGroup.mk' (hypercenter G) (g * x * g⁻¹) := by
  obtain ⟨g, b, rfl⟩ := D.factorization he a
  refine ⟨g, ?_⟩
  intro x
  have hb := (D.kernel_on_quotient he b).mp b.property x
  simp only [map_mul, MulAut.mul_apply, D.act_conj, MulAut.conj_apply, map_inv, hb]

theorem relative_stable_preimage (e : G ≃* A) :
    (hypercenter G).comap (e.symm.toMonoidHom.comp D.conj) = hypercenter G := by
  ext x
  change e.symm (D.conj x) ∈ hypercenter G ↔ x ∈ hypercenter G
  rw [equiv_mem_hypercenter]
  change x ∈ (hypercenter A).comap D.conj ↔ _
  rw [D.preimage_hypercenter (q_congr e)]

end Actor

def fullActor (G : Type*) [Group G] : Actor G (MulAut G) where
  act := MonoidHom.id _
  faithful := Function.injective_id
  conj := MulAut.conj
  act_conj _ := rfl

end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates
variable {I : Type*} (X : I → Type*) [∀ i, Group (X i)]

def coordinatewiseAut : (∀ i, MulAut (X i)) →* MulAut (∀ i, X i) where
  toFun := MulEquiv.piCongrRight
  map_one' := rfl
  map_mul' _ _ := rfl

theorem coordinatewiseAut_injective : Function.Injective (coordinatewiseAut X) := by
  classical
  intro a b hab
  funext i
  apply MulEquiv.ext
  intro x
  have he := congrArg (fun β : MulAut (∀ i, X i) => β (Pi.mulSingle i x) i) hab
  change a i (Pi.mulSingle i x i) = b i (Pi.mulSingle i x i) at he
  simpa using! he

def coordinateActor : Actor (∀ i, X i) (∀ i, MulAut (X i)) where
  act := coordinatewiseAut X
  faithful := coordinatewiseAut_injective X
  conj :=
    { toFun := fun x i => MulAut.conj (x i)
      map_one' := by funext i; exact map_one MulAut.conj
      map_mul' x y := by funext i; exact map_mul MulAut.conj (x i) (y i) }
  act_conj x := by ext y i; rfl

def foldEquiv (s : Equiv.Perm I) (α : ∀ i, X (s i) ≃* MulAut (X i)) :
    (∀ i, X i) ≃* (∀ i, MulAut (X i)) :=
  ({ Equiv.piCongrLeft' X s.symm with map_mul' := fun _ _ => rfl } :
    (∀ i, X i) ≃* (∀ i, X (s i))).trans (MulEquiv.piCongrRight α)

def foldedEnd (s : Equiv.Perm I) (α : ∀ i, X (s i) ≃* MulAut (X i)) :
    Monoid.End (∀ i, X i) :=
  (foldEquiv X s α).symm.toMonoidHom.comp (coordinateActor X).conj

end PeriodicAutomorphismSequences
namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates
variable {I : Type*} (X : I → Type*) [∀ i, Group (X i)]
end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates
namespace Residual
variable {G : Type*} [Group G]

lemma map_lower_top_le {K : Type*} [Group K] (f : G →* K) (n : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries n).map f ≤ (⊤ : Subgroup K).lowerCentralSeries n := by
  rw [map_lowerCentralSeries]
  exact lowerCentralSeries_mono n le_top

theorem lower_upper_commute (n : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries n, upperCentralSeries G (n + 1)⁆ = ⊥ := by
  induction n generalizing G with
  | zero =>
    rw [lowerCentralSeries_zero, upperCentralSeries_one]
    apply eq_bot_iff.mpr
    apply Subgroup.commutator_le.mpr
    intro x _ y hy
    apply commutatorElement_eq_one_iff_mul_comm.mpr
    exact Subgroup.mem_center_iff.mp hy x
  | succ n ih =>
    have hstep : ⁅(⊤ : Subgroup G), upperCentralSeries G (n + 2)⁆ ≤
        upperCentralSeries G (n + 1) := by
      rw [Subgroup.commutator_comm]
      apply Subgroup.commutator_le.mpr
      intro x hx y _
      exact mem_upperCentralSeries_succ_iff.mp hx y
    have h1 : ⁅⁅(⊤ : Subgroup G), upperCentralSeries G (n + 2)⁆,
        (⊤ : Subgroup G).lowerCentralSeries n⁆ = ⊥ := by
      apply eq_bot_iff.mpr
      calc
        _ ≤ ⁅upperCentralSeries G (n + 1), (⊤ : Subgroup G).lowerCentralSeries n⁆ :=
          Subgroup.commutator_mono hstep le_rfl
        _ = ⊥ := by rw [Subgroup.commutator_comm, ih]
    have hc : ⁅upperCentralSeries G (n + 2), (⊤ : Subgroup G).lowerCentralSeries n⁆ ≤ center G := by
      apply Subgroup.commutator_le.mpr
      intro x hx y hy
      let q := QuotientGroup.mk' (center G)
      have hxq : q x ∈ upperCentralSeries (G ⧸ center G) (n + 1) := by
        change x ∈ (upperCentralSeries (G ⧸ center G) (n + 1)).comap q
        simpa only [q, comap_upperCentralSeries_quotient_center] using! hx
      have hyq : q y ∈ (⊤ : Subgroup (G ⧸ center G)).lowerCentralSeries n :=
        map_lower_top_le q n (Subgroup.mem_map_of_mem q hy)
      have hcomm : ⁅upperCentralSeries (G ⧸ center G) (n + 1),
          (⊤ : Subgroup (G ⧸ center G)).lowerCentralSeries n⁆ = ⊥ := by
        rw [Subgroup.commutator_comm, ih]
      have hm := Subgroup.commutator_mem_commutator hxq hyq
      rw [hcomm] at hm
      apply (QuotientGroup.eq_one_iff _).mp
      change q ⁅x, y⁆ = 1
      simpa only [map_commutatorElement] using! hm
    have h2 : ⁅⁅upperCentralSeries G (n + 2), (⊤ : Subgroup G).lowerCentralSeries n⁆,
        (⊤ : Subgroup G)⁆ = ⊥ := by
      apply Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
      intro x hx
      exact Subgroup.mem_centralizer_iff.mpr fun y _ =>
        Subgroup.mem_center_iff.mp (hc hx) y
    exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

lemma lowerCentralSeries_map_eq {K : Type*} [Group K] (f : G →* K)
    (hf : Function.Surjective f) (n : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries n).map f = (⊤ : Subgroup K).lowerCentralSeries n := by
  rw [map_lowerCentralSeries, map_top_of_surjective _ hf]

theorem normal_hypercentral_eq_bot_of_disjoint_center
    (N : Subgroup G) [N.Normal] (hN : N ≤ hypercenter G)
    (hZ : N ⊓ center G = ⊥) : N = ⊥ := by
  have h : ∀ n : ℕ, ∀ x : G, x ∈ N → x ∈ upperCentralSeries G n → x = 1 := by
    intro n
    induction n with
    | zero => intro x _ hx; simpa using! hx
    | succ n ih =>
      intro x hx hxz
      have hxc : x ∈ center G := by
        apply Subgroup.mem_center_iff.mpr
        intro y
        have hcN : ⁅x,y⁆ ∈ N :=
          Subgroup.commutator_le_left N ⊤
            (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y))
        have hcz : ⁅x,y⁆ ∈ upperCentralSeries G n :=
          mem_upperCentralSeries_succ_iff.mp hxz y
        exact (commutatorElement_eq_one_iff_mul_comm.mp (ih _ hcN hcz)).symm
      have hx' : x ∈ N ⊓ center G := ⟨hx,hxc⟩
      rw [hZ] at hx'
      exact hx'
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨n, hn⟩ := mem_hypercenter.mp (hN hx)
  exact h n x hx hn

theorem invariant_normal_hypercentral_eq_bot [Finite G]
    (f : G →* G) (hf : f.ker = center G)
    (N : Subgroup G) [N.Normal] (hN : N ≤ hypercenter G)
    (hmap : N.map f = N) : N = ⊥ := by
  let F : N →* N :=
    { toFun := fun x => ⟨f x, by
        exact hmap.le (Subgroup.mem_map_of_mem f x.property)⟩
      map_one' := by apply Subtype.ext; exact f.map_one
      map_mul' := by intro x y; apply Subtype.ext; exact f.map_mul x y }
  have hs : Function.Surjective F := by
    intro x
    have hx : (x : G) ∈ N.map f := by rw [hmap]; exact x.property
    obtain ⟨y,hy,heq⟩ := hx
    exact ⟨⟨y,hy⟩,Subtype.ext heq⟩
  have hi : Function.Injective F := (Finite.injective_iff_surjective).mpr hs
  apply normal_hypercentral_eq_bot_of_disjoint_center N hN
  apply eq_bot_iff.mpr
  intro x hx
  have hk : f x = 1 := by
    change x ∈ f.ker
    rw [hf]
    exact hx.2
  have hF : F ⟨x,hx.1⟩ = F 1 := by
    apply Subtype.ext
    simpa only [F, Subgroup.coe_one, map_one] using! hk
  have heq := congrArg (fun y : N => (y : G)) (hi hF)
  exact heq

def nilpotentResidual (G : Type*) [Group G] : Subgroup G :=
  ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n

lemma nilpotentResidual_map_le {K : Type*} [Group K] (f : G →* K) :
    (nilpotentResidual G).map f ≤ nilpotentResidual K := by
  apply le_iInf
  intro n
  exact (Subgroup.map_mono (iInf_le _ n)).trans (map_lower_top_le f n)

instance nilpotentResidual_characteristic : (nilpotentResidual G).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr (fun a => nilpotentResidual_map_le a.toMonoidHom)

lemma exists_stable_lower [Finite G] :
    ∃ n : ℕ, ⁅(⊤ : Subgroup G).lowerCentralSeries n, (⊤ : Subgroup G)⁆ = (⊤ : Subgroup G).lowerCentralSeries n := by
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite ((⊤ : Subgroup G).lowerCentralSeries)
  have h : ∃ a b : ℕ, a < b ∧ (⊤ : Subgroup G).lowerCentralSeries a = (⊤ : Subgroup G).lowerCentralSeries b := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i,j,hlt,heq⟩
    · exact ⟨j,i,hgt,heq.symm⟩
  obtain ⟨a,b,hab,he⟩ := h
  refine ⟨a,le_antisymm (lowerCentralSeries_antitone ⊤ (Nat.le_succ a)) ?_⟩
  change (⊤ : Subgroup G).lowerCentralSeries a ≤ (⊤ : Subgroup G).lowerCentralSeries (a+1)
  rw [he]
  exact lowerCentralSeries_antitone ⊤ (Nat.succ_le_of_lt hab)

lemma stable_lower_le (n : ℕ)
    (hn : ⁅(⊤ : Subgroup G).lowerCentralSeries n, (⊤ : Subgroup G)⁆ = (⊤ : Subgroup G).lowerCentralSeries n)
    (k : ℕ) : (⊤ : Subgroup G).lowerCentralSeries n ≤ (⊤ : Subgroup G).lowerCentralSeries k := by
  induction k with
  | zero => exact le_top
  | succ k ih =>
    change (⊤ : Subgroup G).lowerCentralSeries n ≤ ⁅(⊤ : Subgroup G).lowerCentralSeries k, (⊤ : Subgroup G)⁆
    rw [← hn]
    exact Subgroup.commutator_mono ih le_rfl

lemma nilpotentResidual_eq_stable_lower (n : ℕ)
    (hn : ⁅(⊤ : Subgroup G).lowerCentralSeries n, (⊤ : Subgroup G)⁆ = (⊤ : Subgroup G).lowerCentralSeries n) :
    nilpotentResidual G = (⊤ : Subgroup G).lowerCentralSeries n := by
  exact le_antisymm (iInf_le _ n) (le_iInf (stable_lower_le n hn))

theorem stable_lower_centralizes_hypercenter (n : ℕ)
    (hn : ⁅(⊤ : Subgroup G).lowerCentralSeries n, (⊤ : Subgroup G)⁆ = (⊤ : Subgroup G).lowerCentralSeries n) :
    (⊤ : Subgroup G).lowerCentralSeries n ≤ Subgroup.centralizer (hypercenter G : Set G) := by
  intro x hx
  apply Subgroup.mem_centralizer_iff.mpr
  intro h hh
  obtain ⟨k,hk⟩ := mem_hypercenter.mp hh
  have hxk := stable_lower_le n hn k hx
  have hc := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    (lower_upper_commute (G:=G) k)) hxk
  exact Subgroup.mem_centralizer_iff.mp hc h
    (upperCentralSeries_mono G (Nat.le_succ k) hk)

lemma commutator_mul_of_commute (x y h : G) (hc : Commute h x) :
    ⁅x,y*h⁆ = ⁅x,y⁆ := by
  rw [commutatorElement_def,commutatorElement_def]
  calc
    x * (y*h) * x⁻¹ * (y*h)⁻¹ = x*y*(h*x⁻¹*h⁻¹)*y⁻¹ := by group
    _ = x*y*x⁻¹*y⁻¹ := by rw [hc.inv_right.eq]; simp only [mul_assoc,mul_inv_cancel,mul_one]

lemma stable_lower_commutator_range [Finite G] (f : Monoid.End G) [f.range.Normal]
    (hfac : ∀ x : G, ∃ y : G, ∃ h : hypercenter G, x = f y * (h : G)) (n : ℕ)
    (hn : ⁅(⊤ : Subgroup G).lowerCentralSeries n, (⊤ : Subgroup G)⁆ = (⊤ : Subgroup G).lowerCentralSeries n) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries n,f.range⁆ = (⊤ : Subgroup G).lowerCentralSeries n := by
  apply le_antisymm
  · calc
      ⁅(⊤ : Subgroup G).lowerCentralSeries n,f.range⁆ ≤
          ⁅(⊤ : Subgroup G).lowerCentralSeries n,(⊤ : Subgroup G)⁆ := Subgroup.commutator_mono le_rfl le_top
      _ = (⊤ : Subgroup G).lowerCentralSeries n := hn
  · conv_lhs => rw [← hn]
    apply Subgroup.commutator_le.mpr
    intro x hx y _
    obtain ⟨a,h,rfl⟩ := hfac y
    have hc : Commute (h : G) x :=
      Subgroup.mem_centralizer_iff.mp (stable_lower_centralizes_hypercenter n hn hx) h h.property
    rw [commutator_mul_of_commute x (f a) h hc]
    exact Subgroup.commutator_mem_commutator hx ⟨a,rfl⟩

theorem stable_lower_invariant [Finite G] (f : Monoid.End G) [f.range.Normal]
    (hfac : ∀ x : G, ∃ y : G, ∃ h : hypercenter G, x = f y * (h : G)) (n : ℕ)
    (hn : ⁅(⊤ : Subgroup G).lowerCentralSeries n, (⊤ : Subgroup G)⁆ = (⊤ : Subgroup G).lowerCentralSeries n) :
    ((⊤ : Subgroup G).lowerCentralSeries n).map f = (⊤ : Subgroup G).lowerCentralSeries n := by
  have hcomm := stable_lower_commutator_range f hfac n hn
  have hrange : (⊤ : Subgroup G).lowerCentralSeries n ≤ f.range := by
    rw [← hcomm]
    exact Subgroup.commutator_le_right _ _
  apply le_antisymm (map_lower_top_le f n)
  have hm : ∀ k : ℕ, (⊤ : Subgroup G).lowerCentralSeries n ≤
      ((⊤ : Subgroup G).lowerCentralSeries k).map f := by
    intro k
    induction k with
    | zero => rw [lowerCentralSeries_zero]; exact le_trans hrange (MonoidHom.range_eq_map f).le
    | succ k ih =>
      change (⊤ : Subgroup G).lowerCentralSeries n ≤
        (⁅(⊤ : Subgroup G).lowerCentralSeries k,(⊤ : Subgroup G)⁆).map f
      erw [Subgroup.map_commutator,← MonoidHom.range_eq_map,← hcomm]
      exact Subgroup.commutator_mono ih le_rfl
  exact hm n

theorem stable_lower_disjoint_hypercenter [Finite G] (f : Monoid.End G) [f.range.Normal]
    (hk : f.ker = center G)
    (hpre : (hypercenter G).comap f = hypercenter G)
    (hfac : ∀ x : G, ∃ y : G, ∃ h : hypercenter G, x = f y * (h : G)) (n : ℕ)
    (hn : ⁅(⊤ : Subgroup G).lowerCentralSeries n, (⊤ : Subgroup G)⁆ = (⊤ : Subgroup G).lowerCentralSeries n) :
    (⊤ : Subgroup G).lowerCentralSeries n ⊓ hypercenter G = ⊥ := by
  let D := (⊤ : Subgroup G).lowerCentralSeries n
  have hD : D.map f=D := stable_lower_invariant f hfac n hn
  have hm : (D ⊓ hypercenter G).map f=D ⊓ hypercenter G := by
    apply le_antisymm
    · rintro x ⟨y,hy,rfl⟩
      refine ⟨hD.le (Subgroup.mem_map_of_mem _ hy.1),?_⟩
      have hypre : y ∈ (hypercenter G).comap f := by
        rw [show (hypercenter G).comap f=hypercenter G from
          hpre]
        exact hy.2
      exact hypre
    · intro x hx
      have hxmap : x ∈ D.map f := hD.symm ▸ hx.1
      obtain ⟨y,hy,he⟩ := hxmap
      have hyH : y ∈ hypercenter G := by
        have hypre : y ∈ (hypercenter G).comap f := by
          change f y ∈ hypercenter G
          erw [he]
          exact hx.2
        rw [show (hypercenter G).comap f=hypercenter G from
          hpre] at hypre
        exact hypre
      exact ⟨y,⟨hy,hyH⟩,he⟩
  exact invariant_normal_hypercentral_eq_bot f hk
    (D ⊓ hypercenter G) inf_le_right hm

theorem nilpotentResidual_invariant [Finite G] (f : Monoid.End G) [f.range.Normal]
    (hfac : ∀ x : G, ∃ y : G, ∃ h : hypercenter G, x = f y * (h : G)) :
    (nilpotentResidual G).map f=nilpotentResidual G := by
  obtain ⟨n,hn⟩ := exists_stable_lower (G:=G)
  rw [nilpotentResidual_eq_stable_lower n hn]
  exact stable_lower_invariant f hfac n hn

theorem nilpotentResidual_disjoint_hypercenter [Finite G] (f : Monoid.End G) [f.range.Normal]
    (hk : f.ker = center G)
    (hpre : (hypercenter G).comap f = hypercenter G)
    (hfac : ∀ x : G, ∃ y : G, ∃ h : hypercenter G, x = f y * (h : G)) :
    nilpotentResidual G ⊓ hypercenter G=⊥ := by
  obtain ⟨n,hn⟩ := exists_stable_lower (G:=G)
  rw [nilpotentResidual_eq_stable_lower n hn]
  exact stable_lower_disjoint_hypercenter f hk hpre hfac n hn

theorem nilpotentResidual_centralizes_hypercenter [Finite G] :
    nilpotentResidual G ≤ Subgroup.centralizer (hypercenter G : Set G) := by
  obtain ⟨n,hn⟩ := exists_stable_lower (G:=G)
  rw [nilpotentResidual_eq_stable_lower n hn]
  exact stable_lower_centralizes_hypercenter n hn

instance nilpotentResidual_normal : (nilpotentResidual G).Normal := by
  refine ⟨?_⟩
  intro x hx g
  rw [nilpotentResidual, Subgroup.mem_iInf] at hx ⊢
  intro n
  exact (inferInstance : ((⊤ : Subgroup G).lowerCentralSeries n).Normal).conj_mem x (hx n) g

theorem quotient_nilpotentResidual_nilpotent [Finite G] :
    Group.IsNilpotent (G ⧸ nilpotentResidual G) := by
  obtain ⟨n,hn⟩ := exists_stable_lower (G:=G)
  apply nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨n,?_⟩
  rw [← lowerCentralSeries_map_eq (QuotientGroup.mk' (nilpotentResidual G))
    (QuotientGroup.mk'_surjective _)]
  apply (Subgroup.map_eq_bot_iff _).mpr
  simpa only [QuotientGroup.ker_mk',nilpotentResidual_eq_stable_lower n hn] using
    (le_rfl : (⊤ : Subgroup G).lowerCentralSeries n ≤ (⊤ : Subgroup G).lowerCentralSeries n)

end Residual
namespace Actor
variable {G A : Type*} [Group G] [Group A]

def stableEnd (D : Actor G A) (e : G ≃* A) : Monoid.End G := e.symm.toMonoidHom.comp D.conj

@[simp] theorem equiv_stableEnd (D : Actor G A) (e : G ≃* A) (x : G) :
    e (D.stableEnd e x) = D.conj x := e.apply_symm_apply _

theorem stableEnd_ker (D : Actor G A) (e : G ≃* A) : (D.stableEnd e).ker = center G := by
  rw [← D.ker_conj]
  ext x
  change e.symm (D.conj x) = 1 ↔ D.conj x = 1
  exact e.symm.map_eq_one_iff

instance stableEnd_range_normal (D : Actor G A) (e : G ≃* A) : (D.stableEnd e).range.Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ g
    refine ⟨D.act (e g) x, ?_⟩
    apply e.injective
    change e (D.stableEnd e (D.act (e g) x)) = e (g * D.stableEnd e x * g⁻¹)
    simp only [equiv_stableEnd, map_mul, map_inv, D.natural]

variable [Finite G] [Finite A]

omit [Finite G] in
theorem stableEnd_factorization (D : Actor G A) (e : G ≃* A) (x : G) :
    ∃ y : G, ∃ h : hypercenter G, x = D.stableEnd e y * (h : G) := by
  obtain ⟨y, b, hb⟩ := D.factorization (q_congr e) (e x)
  refine ⟨y, ⟨e.symm b, (equiv_mem_hypercenter e.symm b).mpr b.property⟩, ?_⟩
  have he := congrArg e.symm hb
  simpa only [MulEquiv.symm_apply_apply, map_mul] using! he

theorem residual_separation (D : Actor G A) (e : G ≃* A) :
    (Residual.nilpotentResidual G).map (D.stableEnd e) = Residual.nilpotentResidual G ∧
    Residual.nilpotentResidual G ⊓ hypercenter G = ⊥ ∧
    Residual.nilpotentResidual G ≤ centralizer (hypercenter G : Set G) ∧
    Group.IsNilpotent (G ⧸ Residual.nilpotentResidual G) := by
  exact ⟨Residual.nilpotentResidual_invariant _ (D.stableEnd_factorization e),
    Residual.nilpotentResidual_disjoint_hypercenter _ (D.stableEnd_ker e)
      (D.relative_stable_preimage e) (D.stableEnd_factorization e),
    Residual.nilpotentResidual_centralizes_hypercenter, Residual.quotient_nilpotentResidual_nilpotent⟩

end Actor

theorem folded_residual_separation {I : Type*} [Finite I]
    (X : I → Type*) [∀ i, Group (X i)] [∀ i, Finite (X i)]
    (s : Equiv.Perm I) (α : ∀ i, X (s i) ≃* MulAut (X i)) :
    (Residual.nilpotentResidual (∀ i, X i)).map (foldedEnd X s α) = Residual.nilpotentResidual (∀ i, X i) ∧
    Residual.nilpotentResidual (∀ i, X i) ⊓ hypercenter (∀ i, X i) = ⊥ ∧
    Residual.nilpotentResidual (∀ i, X i) ≤ centralizer (hypercenter (∀ i, X i) : Set (∀ i, X i)) ∧
    Group.IsNilpotent ((∀ i, X i) ⧸ Residual.nilpotentResidual (∀ i, X i)) :=
  (coordinateActor X).residual_separation (foldEquiv X s α)

end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences.Gluing
open Subgroup HypercenterCertificates
open scoped Pointwise
variable {G : Type*} [Group G]

theorem commute_of_disjoint_supports (N H : Subgroup G)
    (a b : MulAut G)
    (ha : ∀ x : G, x⁻¹ * a x ∈ N)
    (hb : ∀ x : G, x⁻¹ * b x ∈ H)
    (haH : ∀ x ∈ H, a x=x)
    (hbN : ∀ x ∈ N, b x=x)
    (hcomm : ∀ n ∈ N, ∀ h ∈ H, n*h=h*n) : a*b=b*a := by
  ext x
  let n := x⁻¹*a x
  let h := x⁻¹*b x
  have hn : n∈N := ha x
  have hh : h∈H := hb x
  have hax : a x=x*n := by dsimp [n]; group
  have hbx : b x=x*h := by dsimp [h]; group
  change a (b x)=b (a x)
  calc
    a (b x) = a (x*h) := congrArg a hbx
    _ = a x * a h := a.map_mul x h
    _ = (x*n)*h := by rw [haH h hh,hax]
    _ = x*(n*h) := mul_assoc x n h
    _ = x*(h*n) := congrArg (fun y : G => x*y) (hcomm n hn h hh)
    _ = (x*h)*n := (mul_assoc x h n).symm
    _ = b x * b n := by rw [hbx,hbN n hn]
    _ = b (x*n) := (b.map_mul x n).symm
    _ = b (a x) := congrArg b hax.symm

lemma quotient_pair_injective (N H : Subgroup G) [N.Normal] [H.Normal]
    (hd : N ⊓ H=⊥) {x y : G}
    (hN : (QuotientGroup.mk' N) x=(QuotientGroup.mk' N) y)
    (hH : (QuotientGroup.mk' H) x=(QuotientGroup.mk' H) y) : x=y := by
  have hxy : x/y∈N⊓H :=
    ⟨QuotientGroup.eq_iff_div_mem.mp hN,QuotientGroup.eq_iff_div_mem.mp hH⟩
  rw [hd] at hxy
  exact div_eq_one.mp hxy

lemma exists_quotient_pair (N H : Subgroup G) [N.Normal] [H.Normal]
    (a b : G) (hab : a/b∈N⊔H) :
    ∃ y:G, (QuotientGroup.mk' N) y=(QuotientGroup.mk' N) a ∧
      (QuotientGroup.mk' H) y=(QuotientGroup.mk' H) b := by
  have hab' : a/b∈(N:Set G)*(H:Set G) := by
    rw [← Subgroup.mul_normal N H]
    exact hab
  obtain ⟨n,hn,h,hh,he⟩ := hab'
  have hna : a=n*(h*b) := by
    calc
      a=(a/b)*b := by simp [div_eq_mul_inv,mul_assoc]
      _=(n*h)*b := congrArg (fun z:G => z*b) he.symm
      _=n*(h*b) := mul_assoc n h b
  have hnq : (QuotientGroup.mk' N) n=1 := (QuotientGroup.eq_one_iff n).mpr hn
  have hhq : (QuotientGroup.mk' H) h=1 := (QuotientGroup.eq_one_iff h).mpr hh
  refine ⟨h*b,?_,?_⟩
  · rw [hna]
    simp only [map_mul,hnq,one_mul]
  · simp only [map_mul,hhq,one_mul]

theorem exists_partial_conjugation [Finite G]
    (N H : Subgroup G) [N.Normal] [H.Normal]
    (hd : N⊓H=⊥) (g:G)
    (hq : ∀x:G, (MulAut.conj g) x/x∈N⊔H) :
    ∃ b:MulAut G, ∀x:G,
      (QuotientGroup.mk' N) (b x)=(QuotientGroup.mk' N) ((MulAut.conj g) x) ∧
      (QuotientGroup.mk' H) (b x)=(QuotientGroup.mk' H) x := by
  classical
  have hex : ∀x:G, ∃y:G,
      (QuotientGroup.mk' N) y=(QuotientGroup.mk' N) ((MulAut.conj g) x) ∧
      (QuotientGroup.mk' H) y=(QuotientGroup.mk' H) x :=
    fun x => exists_quotient_pair N H _ _ (hq x)
  let f:G→G := fun x => Classical.choose (hex x)
  have hf : ∀x:G,
      (QuotientGroup.mk' N) (f x)=(QuotientGroup.mk' N) ((MulAut.conj g) x) ∧
      (QuotientGroup.mk' H) (f x)=(QuotientGroup.mk' H) x :=
    fun x => Classical.choose_spec (hex x)
  let F:G→*G := {
    toFun := f
    map_one' := by
      apply quotient_pair_injective N H hd
      · simpa using! (hf 1).1
      · simpa using! (hf 1).2
    map_mul' := by
      intro x y
      apply quotient_pair_injective N H hd
      · simp only [(hf (x*y)).1,map_mul,(hf x).1,(hf y).1]
      · simp only [(hf (x*y)).2,map_mul,(hf x).2,(hf y).2] }
  have hi : Function.Injective F := by
    intro x y hxy
    have hN : (QuotientGroup.mk' N) ((MulAut.conj g) x)=
        (QuotientGroup.mk' N) ((MulAut.conj g) y) := by
      rw [← (hf x).1,← (hf y).1]
      exact congrArg (QuotientGroup.mk' N) hxy
    have hH : (QuotientGroup.mk' H) x=(QuotientGroup.mk' H) y := by
      rw [← (hf x).2,← (hf y).2]
      exact congrArg (QuotientGroup.mk' H) hxy
    apply quotient_pair_injective N H hd _ hH
    simpa only [MulAut.conj_apply,map_mul,map_inv,mul_left_cancel_iff,
      mul_right_cancel_iff] using hN
  let b:MulAut G := MulEquiv.ofBijective F
    ⟨hi,Finite.surjective_of_injective hi⟩
  exact ⟨b,hf⟩

def ActsInner (H : Subgroup G) (g : G) : Prop :=
  ∃ a : H, ∀ x : H, g * (x : G) * g⁻¹ = (a : G) * (x : G) * (a : G)⁻¹

lemma actsInner_mul_mem (H : Subgroup G) {g : G} (hg : ActsInner H g)
    (h : H) : ActsInner H (g * (h : G)) := by
  obtain ⟨a,ha⟩ := hg
  refine ⟨a*h,?_⟩
  intro x
  have ht := ha (h*x*h⁻¹)
  change g * ((h:G)*(x:G)*(h:G)⁻¹) * g⁻¹ =
    (a:G) * ((h:G)*(x:G)*(h:G)⁻¹) * (a:G)⁻¹ at ht
  simpa only [Subgroup.coe_mul,mul_inv_rev,mul_assoc] using! ht

lemma comap_sup_of_map_eq (f : G →* G) (N H : Subgroup G) [H.Normal]
    (hN : N.map f=N) (hH : H.comap f=H) : (N ⊔ H).comap f=N ⊔ H := by
  apply le_antisymm
  · intro x hx
    have hprod : f x ∈ (N:Set G)*(H:Set G) := by
      rw [← Subgroup.mul_normal N H]
      exact hx
    obtain ⟨n,hn,h,hh,he⟩ := hprod
    have hnmap : n ∈ N.map f := hN.symm ▸ hn
    obtain ⟨y,hy,hyf⟩ := hnmap
    have hz : y⁻¹*x ∈ H.comap f := by
      change f (y⁻¹*x) ∈ H
      rw [map_mul,map_inv,hyf,← he]
      simpa only [inv_mul_cancel_left] using! hh
    rw [hH] at hz
    have hm := (N ⊔ H).mul_mem ((le_sup_left : N ≤ N ⊔ H) hy)
      ((le_sup_right : H ≤ N ⊔ H) hz)
    simpa only [mul_inv_cancel_left] using! hm
  · apply sup_le
    · intro x hx
      exact (le_sup_left : N ≤ N ⊔ H) (hN.le (Subgroup.mem_map_of_mem f hx))
    · intro x hx
      have hh : x ∈ H.comap f := hH.symm ▸ hx
      exact (le_sup_right : H ≤ N ⊔ H) hh

end PeriodicAutomorphismSequences.Gluing

namespace PeriodicAutomorphismSequences.Actor
open Subgroup HypercenterCertificates Gluing
variable {G A : Type*} [Group G] [Group A] [Finite G] [Finite A]
    (D : Actor G A) (e : G ≃* A)
include e

omit [Finite G] in
theorem fixes_characteristic_disjoint (N : Subgroup G) [N.Characteristic]
    (hd : N ⊓ hypercenter G = ⊥) (a : A) (ha : a ∈ hypercenter A)
    (x : G) (hx : x ∈ N) : D.act a x = x := by
  have hax : D.act a x ∈ N :=
    (Subgroup.characteristic_iff_le_comap.mp inferInstance (D.act a)) hx
  have hm : D.act a x / x ∈ N ⊓ hypercenter G :=
    ⟨N.div_mem hax hx, D.displacement (q_congr e) a ha x⟩
  rw [hd] at hm
  exact div_eq_one.mp hm

theorem stableEnd_actsInner_of_lift (N : Subgroup G) [N.Characteristic]
    (hd : N ⊓ hypercenter G = ⊥) (g : G) (b : A)
    (hb : ∀ x : G,
      QuotientGroup.mk' N (D.act b x) = QuotientGroup.mk' N (MulAut.conj g x) ∧
      QuotientGroup.mk' (hypercenter G) (D.act b x) =
        QuotientGroup.mk' (hypercenter G) x) :
    ActsInner (hypercenter G) (D.stableEnd e g) := by
  have hbB : b ∈ hypercenter A := (D.kernel_on_quotient (q_congr e) b).mpr
    (fun x => (hb x).2)
  let a : A := b⁻¹ * D.conj g
  have haN (x : G) : QuotientGroup.mk' N (D.act a x) = QuotientGroup.mk' N x := by
    have ht := (hb (D.act a x)).1
    have hba : D.act b (D.act a x) = MulAut.conj g x := by
      rw [← MulAut.mul_apply, ← map_mul]
      simp only [a, mul_inv_cancel_left, D.act_conj]
    rw [hba] at ht
    have ht' : QuotientGroup.mk' N x = QuotientGroup.mk' N (D.act a x) := by
      simpa only [MulAut.conj_apply, map_mul, map_inv, mul_left_cancel_iff,
        mul_right_cancel_iff] using ht
    exact ht'.symm
  have haH (x : G) (hx : x ∈ hypercenter G) : D.act a x = x := by
    have hax : D.act a x ∈ hypercenter G :=
      (Subgroup.characteristic_iff_le_comap.mp inferInstance (D.act a)) hx
    apply quotient_pair_injective N (hypercenter G) hd (haN x)
    exact ((QuotientGroup.eq_one_iff _).mpr hax).trans
      ((QuotientGroup.eq_one_iff _).mpr hx).symm
  have hcomm (z : hypercenter A) : Commute a (z : A) := by
    apply D.faithful
    simp only [map_mul]
    apply commute_of_disjoint_supports N (hypercenter G) (D.act a) (D.act z)
    · intro x
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' N (x⁻¹ * D.act a x) = 1
      rw [map_mul, map_inv, haN, inv_mul_cancel]
    · intro x
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' (hypercenter G) (x⁻¹ * D.act z x) = 1
      rw [map_mul, map_inv, (D.kernel_on_quotient (q_congr e) z).mp z.property,
        inv_mul_cancel]
    · exact haH
    · exact D.fixes_characteristic_disjoint e N hd z z.property
    · intro n hn h hh
      apply commutatorElement_eq_one_iff_mul_comm.mp
      have hm : ⁅n, h⁆ ∈ N ⊓ hypercenter G :=
        Subgroup.commutator_le_inf N (hypercenter G)
          (Subgroup.commutator_mem_commutator hn hh)
      rwa [hd] at hm
  refine ⟨⟨e.symm b, (equiv_mem_hypercenter e.symm b).mpr hbB⟩, ?_⟩
  intro x
  apply e.injective
  simp only [map_mul, map_inv, equiv_stableEnd, MulEquiv.apply_symm_apply]
  have hc := (hcomm ⟨e x, (equiv_mem_hypercenter e x).mpr x.property⟩).eq
  change (b⁻¹ * D.conj g) * e x = e x * (b⁻¹ * D.conj g) at hc
  calc
    D.conj g * e x * (D.conj g)⁻¹ =
      b * ((b⁻¹ * D.conj g) * e x) * (D.conj g)⁻¹ := by group
    _ = b * (e x * (b⁻¹ * D.conj g)) * (D.conj g)⁻¹ := by rw [hc]
    _ = b * e x * b⁻¹ := by group

def AdmitsResidualGluing : Prop :=
  ∀ g : G, (∀ x : G, MulAut.conj g x / x ∈ Residual.nilpotentResidual G ⊔ hypercenter G) →
    ∃ b : A, ∀ x : G,
      QuotientGroup.mk' (Residual.nilpotentResidual G) (D.act b x) =
        QuotientGroup.mk' (Residual.nilpotentResidual G) (MulAut.conj g x) ∧
      QuotientGroup.mk' (hypercenter G) (D.act b x) = QuotientGroup.mk' (hypercenter G) x

theorem actsInner_of_central_mod_residual_hypercenter
    (hlift : D.AdmitsResidualGluing) (x : G)
    (hx : QuotientGroup.mk' (Residual.nilpotentResidual G ⊔ hypercenter G) x ∈
      center (G ⧸ (Residual.nilpotentResidual G ⊔ hypercenter G))) :
    ActsInner (hypercenter G) x := by
  let J := Residual.nilpotentResidual G ⊔ hypercenter G
  let q := QuotientGroup.mk' J
  have hres := D.residual_separation e
  have hpre : J.comap (D.stableEnd e) = J :=
    comap_sup_of_map_eq _ _ _ hres.1 (D.relative_stable_preimage e)
  obtain ⟨g, h, hxg⟩ := D.stableEnd_factorization e x
  have hhq : q (h : G) = 1 := (QuotientGroup.eq_one_iff _).mpr
    ((le_sup_right : hypercenter G ≤ J) h.property)
  have htg : q (D.stableEnd e g) = q x := by rw [hxg, map_mul, hhq, mul_one]
  have hgc : q (D.stableEnd e g) ∈ center (G ⧸ J) := htg.symm ▸ hx
  have hg (y : G) : MulAut.conj g y / y ∈ J := by
    have ht : D.stableEnd e (MulAut.conj g y / y) ∈ J := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (D.stableEnd e (MulAut.conj g y / y)) = 1
      simp only [MulAut.conj_apply, map_div, map_mul, map_inv]
      have hc := mem_center_iff.mp hgc (q (D.stableEnd e y))
      rw [← hc]
      simp only [div_eq_mul_inv]
      group
    have hp : MulAut.conj g y / y ∈ J.comap (D.stableEnd e) := ht
    rwa [hpre] at hp
  obtain ⟨b, hb⟩ := hlift g hg
  rw [hxg]
  exact actsInner_mul_mem _
    (D.stableEnd_actsInner_of_lift e _ hres.2.1 g b hb) h

end PeriodicAutomorphismSequences.Actor

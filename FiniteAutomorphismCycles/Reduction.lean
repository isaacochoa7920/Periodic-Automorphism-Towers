import FiniteAutomorphismCycles.Product
import FiniteAutomorphismCycles.Iteration

/-! Reduce a positive return to a complete quotient and a nilpotent return. -/

open scoped IsMulCommutative

open MannPeriodic
namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates
universe u

theorem periodic_complete_splitting (G : GrpCat.{u}) [Finite G] (m : ℕ) (hm : 0 < m)
    (h : Periodic G m) :
    Group.IsNilpotent (hypercenter G) ∧
    Function.Bijective (MulAut.conj : (G ⧸ hypercenter G) →* MulAut (G ⧸ hypercenter G)) ∧
    Nonempty (G ≃* hypercenter G × (G ⧸ hypercenter G)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨e⟩ := h
  let X : Fin (n + 1) → Type u := fun i => autIter G i.val
  letI : ∀ i, Group (X i) := fun i => (autIter G i.val).str
  letI : ∀ i, Finite (X i) := fun i => finite_iter G i.val
  have hs := cycle_complete_splitting (finRotate (n + 1)) X
    (periodicCycleSuccessor G n e) (rotate_transitive n) 0
  exact ⟨inferInstance, hs.1, hs.2 0⟩

noncomputable def cycleIterateEquiv {I : Type*} (s : Equiv.Perm I)
    (X : I → Type*) [∀ i, Group (X i)] [∀ i, Finite (X i)]
    (α : ∀ i, X (s i) ≃* MulAut (X i)) (i : I) (n : ℕ) :
    autIter (GrpCat.of (X i)) n ≃* X (s^[n] i) := by
  induction n with
  | zero => exact MulEquiv.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (MulAut.congr ih).trans (α (s^[n] i)).symm

theorem cycle_periodic_of_return {I : Type*} (s : Equiv.Perm I)
    (X : I → Type*) [∀ i, Group (X i)] [∀ i, Finite (X i)]
    (α : ∀ i, X (s i) ≃* MulAut (X i)) (i : I) (m : ℕ) (hi : s^[m] i = i) :
    Periodic (GrpCat.of (X i)) m := by
  have e := cycleIterateEquiv s X α i m
  rw [hi] at e
  exact ⟨e⟩

theorem periodic_nilpotent_reduction (G : GrpCat.{u}) [Finite G] (m : ℕ) (hm : 0 < m)
    (h : Periodic G m) :
    let H := hypercenter G
    let A := Group.Abelianization (G ⧸ hypercenter G)
    (Periodic (GrpCat.of H) m ∧ (Nat.card H).Coprime (Nat.card A)) ∨
    (∃ R : GrpCat.{u}, Finite R ∧ Group.IsNilpotent R ∧ Odd (Nat.card R) ∧
      Nonempty (H ≃* C2 × R) ∧ Periodic R m ∧
      (Nat.card R).Coprime (Nat.card A) ∧
      ∀ P : Sylow 2 A, Nontrivial P ∧ IsCyclic P) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨e⟩ := h
  let s := finRotate (n + 1)
  let X : Fin (n + 1) → Type u := fun i => autIter G i.val
  letI : ∀ i, Group (X i) := fun i => (autIter G i.val).str
  letI : ∀ i, Finite (X i) := fun i => finite_iter G i.val
  let α := periodicCycleSuccessor G n e
  have hd := ambient_cycle_dichotomy s X α (rotate_transitive n) 0
  rcases hd with hi | ⟨hA, hi⟩
  · let β := fun i => (hi i).2.2.some
    exact Or.inl ⟨cycle_periodic_of_return s (fun i => hypercenter (X i)) β 0 (n + 1)
      (rotate_returns n 0), (hi 0).2.1.symm⟩
  · let j : Fin (n + 1) := Fin.last n
    let R := MulAut (hypercenter (X j))
    let β := fun i => (hi i).2.2.2.2.2.some
    have hR : Periodic (GrpCat.of R) (n + 1) :=
      cycle_periodic_of_return s (fun i => MulAut (hypercenter (X i))) β j (n + 1)
        (rotate_returns n j)
    have hsplit := (hi j).2.2.2.2.1
    change Nonempty (hypercenter (X (finRotate (n + 1) (Fin.last n))) ≃* C2 × R) at hsplit
    rw [finRotate_last] at hsplit
    exact Or.inr ⟨GrpCat.of R, inferInstanceAs (Finite R), (hi j).2.2.2.1, (hi j).2.1, hsplit, hR,
      (hi j).2.2.1.symm, hA⟩

end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences.ProductSuccessors
open Subgroup

theorem binary_characters_card {A : Type*} [CommGroup A] [Finite A]
    (P : Sylow 2 A) [Nontrivial P] [IsCyclic P] : Nat.card (A →* C2) = 2 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hC : IsPGroup 2 C2 := IsPGroup.of_card (n := 1) (by exact Nat.card_zmod 2)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P)
  have hinj : Function.Injective (fun f : A →* C2 => f (g : A)) := by
    intro f k he
    change f (g : A) = k (g : A) at he
    have hres (x : P) : f x = k x := by
      obtain ⟨n, hn⟩ := hg x
      have hn' := congrArg (fun z : P => (z : A)) hn
      change (g : A) ^ n = (x : A) at hn'
      rw [← hn', map_zpow, map_zpow, he]
    ext x
    apply (hC.powEquiv' P.not_dvd_index).injective
    change (f x) ^ (P : Subgroup A).index = (k x) ^ (P : Subgroup A).index
    rw [← map_pow, ← map_pow]
    exact hres ⟨x ^ (P : Subgroup A).index, (P : Subgroup A).pow_index_mem x⟩
  have hle : Nat.card (A →* C2) ≤ 2 :=
    (Nat.card_le_card_of_injective _ hinj).trans_eq (Nat.card_zmod 2)
  have hd : 2 ∣ Nat.card A :=
    (P.isPGroup.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne').trans
      (P : Subgroup A).card_subgroup_dvd_card
  obtain ⟨χ, hχ⟩ := exists_surjective_character_of_dvd 2 hd
  have hne : χ ≠ 1 := by
    intro he
    obtain ⟨x, hx⟩ := hχ (Multiplicative.ofAdd (1 : ZMod 2))
    rw [he] at hx
    exact (by decide : (0 : ZMod 2) ≠ 1) hx
  letI : Nontrivial (A →* C2) := ⟨⟨χ, 1, hne⟩⟩
  exact le_antisymm hle Finite.one_lt_card

end PeriodicAutomorphismSequences.ProductSuccessors

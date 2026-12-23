import FiniteAutomorphismCycles

universe u

theorem finite_automorphism_cycles (G : Type u) [groupG : Group G] [finiteG : Finite G] :
    let stage := fun (m : ℕ) =>
      Nat.rec (motive := fun _n => GrpCat.{u}) (GrpCat.of G)
        (fun _n H => GrpCat.of (MulAut H)) m
    let periods : Set ℕ := {m : ℕ | 0 < m ∧ Nonempty (stage m ≃* G)}
    let fixed := Nonempty (MulAut G ≃* G)
    let Z := ⨆ n : ℕ, Subgroup.upperCentralSeries G n
    let family := fun (d : ℕ) (K : GrpCat.{u}) =>
      Finite K ∧ Function.Bijective (MulAut.conj : K →* MulAut K) ∧
        ((d = 1 ∧ Nonempty (G ≃* K)) ∨
         (d = 2 ∧ Nonempty (G ≃* Multiplicative (ZMod 2) × K) ∧
           ∀ P : Sylow 2 (Group.Abelianization K), Nontrivial P ∧ IsCyclic P) ∨
         (d = 8 ∧ Nonempty (G ≃* DihedralGroup 4 × K) ∧ Odd (Nat.card (Group.Abelianization K))))
    (periods.Nonempty ↔ fixed) ∧
    (fixed ↔ ∃! d, ∃ K, family d K) ∧
    (periods.Nonempty → IsLeast periods 1) ∧
    ∀ d K, family d K →
      Nonempty (K ≃* G ⧸ Z) ∧
      ((d = 1 ∧ Subsingleton Z) ∨
       (d = 2 ∧ Nonempty (Z ≃* Multiplicative (ZMod 2))) ∨
       (d = 8 ∧ Nonempty (Z ≃* DihedralGroup 4))) := by
  exact FiniteAutomorphismCycles.classify G

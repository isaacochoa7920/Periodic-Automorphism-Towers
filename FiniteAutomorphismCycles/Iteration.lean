import FiniteAutomorphismCycles.Imports

/-! Positive returns of the full automorphism operation, in an arbitrary universe.
The same iteration gives the forward marking for the global argument and the
backward marking for the prime-power arguments. -/

open scoped Fin.NatCast
namespace MannPeriodic
universe u v

def autIter (G : GrpCat.{u}) (n : ℕ) : GrpCat.{u} :=
  Nat.rec G (fun _ H => GrpCat.of (MulAut H)) n

abbrev AutIter (G : Type u) [Group G] (n : ℕ) : Type u := autIter (GrpCat.of G) n

def iterCongr {G : GrpCat.{u}} {H : GrpCat.{v}} (e : G ≃* H) :
    (n : ℕ) → (autIter G n) ≃* (autIter H n)
  | 0 => e
  | n + 1 => MulAut.congr (iterCongr e n)

theorem finite_iter (G : GrpCat.{u}) [Finite G] (n : ℕ) : Finite (autIter G n) := by
  induction n with
  | zero => exact ‹Finite G›
  | succ n ih =>
    letI : Finite (autIter G n) := ih
    exact inferInstanceAs (Finite (MulAut (autIter G n)))

def Periodic (G : GrpCat.{u}) (m : ℕ) : Prop := Nonempty (autIter G m ≃* G)

theorem rotate_iterate (n k : ℕ) (i : Fin (n + 1)) :
    (finRotate (n + 1))^[k] i = i + (k : Fin (n + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', finRotate_apply, ih]
    simp only [Nat.cast_add, Nat.cast_one, add_assoc]

theorem rotate_returns (n : ℕ) (i : Fin (n + 1)) :
    (finRotate (n + 1))^[n + 1] i = i := by
  rw [rotate_iterate]
  simp

theorem rotate_transitive (n : ℕ) (i j : Fin (n + 1)) :
    ∃ k : ℕ, (finRotate (n + 1))^[k] i = j := by
  refine ⟨(j - i).val, ?_⟩
  rw [rotate_iterate, Fin.cast_val_eq_self, add_comm i (j - i), sub_add_cancel]

def periodicCycleSuccessor (G : GrpCat.{u}) (n : ℕ)
    (e : autIter G (n + 1) ≃* G) (i : Fin (n + 1)) :
    autIter G (finRotate (n + 1) i).val ≃* MulAut (autIter G i.val) := by
  by_cases hi : i = Fin.last n
  · subst i
    rw [finRotate_last]
    exact e.symm
  · rw [coe_finRotate_of_ne_last hi]
    exact MulEquiv.refl _

end MannPeriodic

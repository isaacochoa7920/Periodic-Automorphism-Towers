module

public import FiniteAutomorphismCycles.Imports
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! A spanning cocycle in codimension one gives a basis indexed by the nonidentity elements. -/

namespace MannPeriodic.TwoSyzygy
open Module groupCohomology
variable {k Q : Type} [Field k] [Group Q] [Fintype Q]

public theorem cocycle_basis {B : Rep k Q} [FiniteDimensional k B]
    (z : cocycles₁ B) (hz : Submodule.span k (Set.range fun g => z g) = ⊤)
    (hd : finrank k B + 1 = Nat.card Q) :
    ∃ b : Basis {g : Q // g ≠ 1} k B, ∀ g, b g = z g.val := by
  classical
  let v (g : {g : Q // g ≠ 1}) := z g.val
  have hs : ⊤ ≤ Submodule.span k (Set.range v) := by
    rw [← hz,Submodule.span_le]
    rintro _ ⟨g,rfl⟩
    by_cases h1 : g = 1
    · simp [h1]
    · exact Submodule.subset_span ⟨⟨g,h1⟩,rfl⟩
  have hc : Fintype.card {g : Q // g ≠ 1} = finrank k B := by
    letI : Unique {x : Q // x = 1} := ⟨⟨⟨1,rfl⟩⟩,fun x => Subtype.ext x.property⟩
    have hcard : Fintype.card {x : Q // x = 1} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, hcard, ← Nat.card_eq_fintype_card, ← hd]
    omega
  let b := basisOfTopLeSpanOfCardEqFinrank v hs hc
  exact ⟨b,fun g => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank v hs hc) g⟩

end MannPeriodic.TwoSyzygy

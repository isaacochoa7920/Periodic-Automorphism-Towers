import FiniteAutomorphismCycles.Families
import FiniteAutomorphismCycles.Singular

/-! # Classification of finite automorphism cycles

Quotient monotonicity and character bounds give a complete quotient and
a periodic nilpotent remainder. The prime-power argument eliminates the
odd part and leaves only the trivial group or the dihedral group of order
eight. In the interacting case the entire odd remainder therefore vanishes.
-/

namespace FiniteAutomorphismCycles
open HypercenterCertificates PeriodicAutomorphismSequences MannPeriodic
universe u
variable {G : Type u} [Group G] [Finite G]

def periods (G : Type u) [Group G] : Set ℕ :=
  {m : ℕ | 0 < m ∧ Periodic (GrpCat.of G) m}

/-- The complete quotient itself provides a witness in the forward direction. -/
theorem decompose (h : (periods G).Nonempty) :
    ∃ d, Family G d (GrpCat.of (G ⧸ hypercenter G)) := by
  obtain ⟨m, hm, hG⟩ := h
  obtain ⟨hN, hc, ⟨e⟩⟩ := periodic_complete_splitting (GrpCat.of G) m hm hG
  let N := hypercenter G
  let K := G ⧸ hypercenter G
  rcases periodic_nilpotent_reduction (GrpCat.of G) m hm hG with ⟨hp, hcop⟩ | hex
  · rcases (nilpotent_periodic_iff hN hm).mp (hp.map MulEquiv.symm) with ht | hD
    · exact ⟨1, inferInstanceAs (Finite K), hc,
        Or.inl ⟨rfl, ⟨e.trans (dropTrivialLeft N K)⟩⟩⟩
    · obtain ⟨a⟩ := hD
      have h8 : Nat.card N = 8 := (Nat.card_congr a.toEquiv).trans DihedralGroup.nat_card
      have h2 : 2 ∣ Nat.card N := h8.symm ▸ (by decide : 2 ∣ 8)
      exact ⟨8, inferInstanceAs (Finite K), hc, Or.inr (Or.inr
        ⟨rfl, ⟨e.trans (MulEquiv.prodCongr a (.refl K))⟩,
          Nat.coprime_two_left.mp (hcop.of_dvd_left h2)⟩)⟩
  · obtain ⟨R, hf, hn, ho, ⟨a⟩, hp, _, hs⟩ := hex
    rcases (nilpotent_periodic_iff hn hm).mp (hp.map MulEquiv.symm) with ht | hD
    · letI : Unique R := @uniqueOfSubsingleton R ht 1
      exact ⟨2, inferInstanceAs (Finite K), hc, Or.inr (Or.inl
        ⟨rfl, ⟨e.trans (MulEquiv.prodCongr (a.trans MulEquiv.prodUnique) (.refl K))⟩, hs⟩)⟩
    · obtain ⟨b⟩ := hD
      have h8 : Nat.card R = 8 := (Nat.card_congr b.toEquiv).trans DihedralGroup.nat_card
      exact ((by decide : ¬ Odd (8 : ℕ)) (h8 ▸ ho)).elim

theorem classify (G : Type u) [Group G] [Finite G] :
    ((periods G).Nonempty ↔ Nonempty (MulAut G ≃* G)) ∧
    (Nonempty (MulAut G ≃* G) ↔ ∃! d, ∃ K, Family G d K) ∧
    ((periods G).Nonempty → IsLeast (periods G) 1) ∧
    ∀ d K, Family G d K → Nonempty (K ≃* G ⧸ hypercenter G) ∧ CenterType G d := by
  have fixed (h : (periods G).Nonempty) : Nonempty (MulAut G ≃* G) :=
    (decompose h).choose_spec.recognize.1
  have periodic (f : Nonempty (MulAut G ≃* G)) : (periods G).Nonempty :=
    ⟨1, Nat.one_pos, f⟩
  refine ⟨⟨fixed, periodic⟩, ⟨?_, ?_⟩, ?_, fun _ _ h => h.recognize.2⟩
  · intro f
    obtain ⟨d, hd⟩ := decompose (periodic f)
    refine ⟨d, ⟨_, hd⟩, ?_⟩
    rintro i ⟨K, hi⟩
    exact hi.recognize.2.2.card.symm.trans hd.recognize.2.2.card
  · rintro ⟨_, ⟨_, h⟩, _⟩
    exact h.recognize.1
  · exact fun h => ⟨⟨Nat.one_pos, fixed h⟩, fun _ hm => hm.1⟩

end FiniteAutomorphismCycles

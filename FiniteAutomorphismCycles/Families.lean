import FiniteAutomorphismCycles.Reduction
import FiniteAutomorphismCycles.D4

open scoped IsMulCommutative

/-! The converse and the intrinsic decomposition. The integer parameter
distinguishes the families. Its equality with the order of the hypercenter
is a consequence, so disjointness does not need to be assumed. -/

namespace FiniteAutomorphismCycles
open Subgroup HypercenterCertificates PeriodicAutomorphismSequences
universe u
variable {G : Type u} [Group G]

def Family (G : Type u) [Group G] (d : ℕ) (K : GrpCat.{u}) : Prop :=
  Finite K ∧ Function.Bijective (MulAut.conj : K →* MulAut K) ∧
    ((d = 1 ∧ Nonempty (G ≃* K)) ∨
     (d = 2 ∧ Nonempty (G ≃* C2 × K) ∧
       ∀ P : Sylow 2 (Group.Abelianization K), Nontrivial P ∧ IsCyclic P) ∨
     (d = 8 ∧ Nonempty (G ≃* DihedralGroup 4 × K) ∧ Odd (Nat.card (Group.Abelianization K))))

def CenterType (G : Type u) [Group G] (d : ℕ) : Prop :=
  (d = 1 ∧ Subsingleton (hypercenter G)) ∨
  (d = 2 ∧ Nonempty (hypercenter G ≃* C2)) ∨
  (d = 8 ∧ Nonempty (hypercenter G ≃* DihedralGroup 4))

theorem CenterType.card {d : ℕ} (h : CenterType G d) : Nat.card (hypercenter G) = d := by
  rcases h with ⟨rfl, ht⟩ | ⟨rfl, ⟨e⟩⟩ | ⟨rfl, ⟨e⟩⟩
  · exact Nat.card_eq_one_iff_unique.mpr ⟨ht, ⟨1⟩⟩
  · exact (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
  · exact (Nat.card_congr e.toEquiv).trans DihedralGroup.nat_card

private theorem factors {N K : Type*} [Group N] [Group K] [Group.IsNilpotent N]
    (e : G ≃* N × K) (hc : Function.Bijective (MulAut.conj : K →* MulAut K)) :
    Nonempty (K ≃* G ⧸ hypercenter G) ∧ Nonempty (hypercenter G ≃* N) := by
  have hz (x : G) : x ∈ hypercenter G ↔ (e x).2 = 1 :=
    (equiv_mem_hypercenter e x).symm.trans
      (mem_hypercenter_nilpotent_prod_centerless (center_eq_bot_of_conj_injective hc.1) _)
  let f := (MonoidHom.snd N K).comp e.toMonoidHom
  have hk : hypercenter G = f.ker := SetLike.ext fun x => hz x
  have hs : Function.Surjective f := fun y => ⟨e.symm (1,y), congrArg Prod.snd (e.apply_symm_apply _)⟩
  refine ⟨⟨((QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hs)).symm⟩, ?_⟩
  let g := ((MonoidHom.fst N K).comp e.toMonoidHom).comp (hypercenter G).subtype
  refine ⟨MulEquiv.ofBijective g ⟨?_, ?_⟩⟩
  · intro x y h
    exact Subtype.ext (e.injective (Prod.ext h (((hz _).mp x.property).trans
      ((hz _).mp y.property).symm)))
  · intro y
    have h := e.apply_symm_apply (y,1)
    exact ⟨⟨e.symm (y,1), (hz _).mpr (congrArg Prod.snd h)⟩, congrArg Prod.fst h⟩

private theorem fixedProduct {N K : Type*} [Group N] [Finite N] [Group.IsNilpotent N]
    [Group K] [Finite K] (e : G ≃* N × K)
    (hc : Function.Bijective (MulAut.conj : K →* MulAut K))
    (a : ((Group.Abelianization K →* center N) ⋊[postAction] MulAut N) ≃* N) :
    Nonempty (MulAut G ≃* G) :=
  ⟨(MulAut.congr e).trans ((AutCompleteProduct.autEquiv hc).trans
    ((MulEquiv.prodCongr a (.refl K)).trans e.symm))⟩

theorem Family.recognize {d : ℕ} {K : GrpCat.{u}} (h : Family G d K) :
    Nonempty (MulAut G ≃* G) ∧ Nonempty (K ≃* G ⧸ hypercenter G) ∧ CenterType G d := by
  classical
  obtain ⟨hf, hc, cases⟩ := h
  rcases cases with ⟨rfl, ⟨e⟩⟩ | ⟨rfl, ⟨e⟩, h₂⟩ | ⟨rfl, ⟨e⟩, ho⟩
  · have c := complete_of_equiv e.symm hc
    have hz := hypercenter_eq_bot_of_center_eq_bot (center_eq_bot_of_conj_injective c.1)
    have ht : Subsingleton (hypercenter G) := by rw [hz]; infer_instance
    refine ⟨⟨(MulEquiv.ofBijective MulAut.conj c).symm⟩, ?_, Or.inl ⟨rfl, ht⟩⟩
    exact ⟨e.symm.trans ((QuotientGroup.quotientMulEquivOfEq hz).trans
      QuotientGroup.quotientBot).symm⟩
  · obtain ⟨q, z⟩ := factors e hc
    refine ⟨?_, q, Or.inr (Or.inl ⟨rfl, z⟩)⟩
    let P : Sylow 2 (Group.Abelianization K) := Classical.choice inferInstance
    letI := (h₂ P).1
    letI := (h₂ P).2
    have hcard : Nat.card (Group.Abelianization K →* center C2) = 2 := by
      rw [CommGroup.center_eq_top]
      exact (Nat.card_congr (MulEquiv.monoidHomCongrRight
        (Subgroup.topEquiv (G := C2))).toEquiv).trans (ProductSuccessors.binary_characters_card P)
    have hu : ∀ a : MulAut C2, a = 1 := aut_eq_one_of_card_le_two (Nat.card_zmod 2).le
    letI : Unique (MulAut C2) := ⟨⟨1⟩, hu⟩
    apply fixedProduct e hc
    have ht : (postAction : MulAut C2 →* MulAut (Group.Abelianization K →* center C2)) = 1 := by
      apply MonoidHom.ext
      intro a
      rw [hu a, map_one, map_one]
    rw [ht]
    exact SemidirectProduct.mulEquivProd.trans (MulEquiv.prodUnique.trans
      (mulEquivOfPrimeCardEq hcard (Nat.card_zmod 2)))
  · let D := DihedralGroup 4
    have hd : Nat.card D = 8 := DihedralGroup.nat_card
    letI : Group.IsNilpotent D := (IsPGroup.of_card (p := 2) (n := 3) hd).isNilpotent
    obtain ⟨q, z⟩ := factors e hc
    refine ⟨?_, q, Or.inr (Or.inr ⟨rfl, z⟩)⟩
    have hcop : (Nat.card (Group.Abelianization K)).Coprime (Nat.card D) := by
      rw [hd]
      exact (Nat.coprime_two_left.mpr ho).symm.pow_right 3
    letI : Subsingleton (Group.Abelianization K →* center D) := by
      have hχ (χ : Group.Abelianization K →* center D) : χ = 1 := by
        apply MonoidHom.ext
        intro x
        exact Subtype.ext (HypercenterActorProduct.hom_eq_one_of_coprime hcop
          ((center D).subtype.comp χ) x)
      exact ⟨fun χ ψ => (hχ χ).trans (hχ ψ).symm⟩
    apply fixedProduct e hc
    have ht : (postAction : MulAut D →* MulAut (Group.Abelianization K →* center D)) = 1 :=
      MonoidHom.ext fun _ => MulEquiv.ext fun _ => Subsingleton.elim _ _
    rw [ht]
    exact SemidirectProduct.mulEquivProd.trans ((dropTrivialLeft _ _).trans MannTwo.D4.marking.symm)

end FiniteAutomorphismCycles

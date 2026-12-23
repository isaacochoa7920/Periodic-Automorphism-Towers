import FiniteAutomorphismCycles.RankDrop

/-! Bound cohomology dimensions and lift elementary subgroups from the Frattini subgroup. -/

open scoped IsMulCommutative

namespace MannPeriodic.CokernelBounds
open CategoryTheory Module MannOdd.Restriction MannOdd.Copresentation groupCohomology
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]

theorem second_cohomology (hG : IsPGroup p G) (A : Rep (ZMod p) G)
    [FiniteDimensional (ZMod p) A]
    (hd : finrank (ZMod p) (H1 A) < finrank (ZMod p) A.ρ.invariants)
    (ht : finrank (ZMod p) A ≤ Nat.card G + 2) :
    finrank (ZMod p) (H2 A) ≤ 2 ∧
      (finrank (ZMod p) (H1 A) = 0 → finrank (ZMod p) (H2 A) = 0) := by
  classical
  let k := ZMod p
  letI : Fintype G := Fintype.ofFinite G
  let F := cofree k G A.ρ.invariants
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (G → A.ρ.invariants))
  obtain ⟨i,hi⟩ := exists_cofree_embedding hG A
  let C := quotientRange i
  letI : FiniteDimensional k C :=
    inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap))
  let F' := cofree k G C.ρ.invariants
  letI : FiniteDimensional k F' := inferInstanceAs (FiniteDimensional k (G → C.ρ.invariants))
  obtain ⟨j,hj⟩ := exists_cofree_embedding hG C
  let D := quotientRange j
  letI : FiniteDimensional k D :=
    inferInstanceAs (FiniteDimensional k (F' ⧸ LinearMap.range j.hom.toLinearMap))
  have hC : finrank k C.ρ.invariants = finrank k (H1 A) := by
    have he := fixedEuler i (quotientRangeMap i) hi (quotientRangeMap_surjective i)
      (quotientRangeMap_exact i) cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := G) (X := A.ρ.invariants)).finrank_eq] at he
    exact Nat.add_left_cancel (he.symm.trans (Nat.add_comm _ _))
  have hD : finrank k D.ρ.invariants = finrank k (H1 C) := by
    have he := fixedEuler j (quotientRangeMap j) hj (quotientRangeMap_surjective j)
      (quotientRangeMap_exact j) cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := G) (X := C.ρ.invariants)).finrank_eq] at he
    exact Nat.add_left_cancel (he.symm.trans (Nat.add_comm _ _))
  have h2 := SmallDefect.second_le_first i (quotientRangeMap i) hi (quotientRangeMap_surjective i)
    (quotientRangeMap_exact i) MannOdd.DegreeTwoDetection.cofree_two_boundaries
  have hle : finrank k (H2 A) ≤ finrank k D := (h2.trans_eq hD.symm).trans (Submodule.finrank_le _)
  refine ⟨hle.trans (LocalPrincipal.second_cokernel_le_two A i hi j hj hd ht), ?_⟩
  intro hzero
  have hdim : finrank k D ≤ Nat.card G * finrank k (H1 A) := by
    have h := (LinearMap.range j.hom.toLinearMap).finrank_quotient_le
    change finrank k D ≤ finrank k (G → C.ρ.invariants) at h
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.card_eq_fintype_card, hC] using! h
  have hu : finrank k (H1 A) = 0 := hzero
  rw [hu, Nat.mul_zero] at hdim
  exact Nat.eq_zero_of_le_zero (hle.trans hdim)

theorem first_cohomology_lower (hG : IsPGroup p G) (A : Rep (ZMod p) G)
    [FiniteDimensional (ZMod p) A]
    (hd : finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants) :
    Nat.card G * (finrank (ZMod p) A.ρ.invariants - finrank (ZMod p) (H1 A)) +
      finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A := by
  classical
  let k := ZMod p
  letI : Fintype G := Fintype.ofFinite G
  let B := cofree k G A.ρ.invariants
  letI : FiniteDimensional k B := by
    change FiniteDimensional k (G → A.ρ.invariants)
    infer_instance
  obtain ⟨i, hi⟩ := exists_cofree_embedding hG A
  let C := quotientRange i
  letI : FiniteDimensional k C := by
    change FiniteDimensional k (B ⧸ LinearMap.range i.hom.toLinearMap)
    infer_instance
  let q : B ⟶ C := quotientRangeMap i
  have hq : Function.Surjective q.hom := quotientRangeMap_surjective i
  have hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap := quotientRangeMap_exact i
  have hC : Module.finrank k C.ρ.invariants = Module.finrank k (groupCohomology.H1 A) := by
    have e := fixedEuler (B := B) (C := C) i q hi hq hex cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := G) (X := A.ρ.invariants)).finrank_eq] at e
    exact Nat.add_left_cancel (e.symm.trans (Nat.add_comm _ _))
  obtain ⟨j, hj⟩ := exists_cofree_embedding hG C
  let a := cofreeCoordinates (k := k) (Q := G) (X := A.ρ.invariants)
  let b := cofreeCoordinates (k := k) (Q := G) (X := C.ρ.invariants)
  let f := cofreeMatrix (q ≫ j)
  have f_apply (v) : f v = b (j.hom (q.hom (a.symm v))) := rfl
  have mem_ker (v) : v ∈ LinearMap.ker (f.restrictScalars k) ↔
      a.symm v ∈ LinearMap.range i.hom.toLinearMap := by
    rw [hex]
    change f v = 0 ↔ q.hom (a.symm v) = 0
    rw [f_apply, ← b.map_zero, b.injective.eq_iff, ← map_zero j.hom, hj.eq_iff]
  let inc := a.toLinearMap.comp i.hom.toLinearMap
  have hker : LinearMap.ker (f.restrictScalars k) = LinearMap.range inc := by
    ext v
    rw [mem_ker]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, (congrArg a hz).trans (a.apply_symm_apply v)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, (a.symm_apply_apply (i.hom z)).symm⟩
  have hn : ∀ v, f (groupNorm k G • v) = 0 := by
    intro v
    apply (mem_ker _).mpr
    exact cofree_invariants_le_range A i hi (cofreeCoordinates_norm_invariants v)

  let R := MonoidAlgebra k G
  letI : FiniteDimensional k R := by
    exact Module.Finite.of_injective (MonoidAlgebra.coeffLinearEquiv k (S := k) (M := G)).toLinearMap
      (MonoidAlgebra.coeffLinearEquiv k).injective
  have hR : finrank k R = Nat.card G := by
    rw [(MonoidAlgebra.coeffLinearEquiv k (S := k) (M := G)).finrank_eq]
    rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
  have diff := kernel_dimension (k := k) (hC.trans_le hd) f
  have hmin := target_le_cokernel (augmentation k G) f (augmentation_zero_of_norm_kernel f hn)
  change _ = finrank k R * _ + _ at diff
  rw [hR, hker, LinearMap.finrank_range_of_inj (f := inc) (a.injective.comp hi)] at diff
  have hb := Nat.add_le_add_left hmin
    (Nat.card G * (finrank k A.ρ.invariants - finrank k C.ρ.invariants))
  rw [← diff, hC] at hb
  exact hb

end MannPeriodic.CokernelBounds

namespace MannOdd.LineDetection
open Subgroup RelativeCocycles Transport StrictTransport OuterQuotient
variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

theorem detecting_character (hG : IsPGroup p G) (E : Subgroup G) (he : ¬ E ≤ frattini G) :
    ∃ χ : G →* Multiplicative (ZMod p),
      Function.Surjective (χ.comp E.subtype) ∧ frattini G ≤ χ.ker := by
  classical
  have hm : ∃ M : Subgroup G, IsCoatom M ∧ ¬ E ≤ M := by
    by_contra! h
    exact he (by simpa only [frattini, Order.radical, le_iInf_iff, Set.mem_ofPred_eq] using! h)
  obtain ⟨M, hM, hE⟩ := hm
  have hn : ∀ H : Subgroup G, IsCoatom H → H.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 3).mp hG.isNilpotent
  letI := hn M hM
  let C := Multiplicative (ZMod p)
  let j : (G ⧸ M) ≃* C := mulEquivOfPrimeCardEq (card_quotient_coatom hG M hM) (Nat.card_zmod p)
  let χ := j.toMonoidHom.comp (QuotientGroup.mk' M)
  have hk : χ.ker = M := by
    ext x
    change j (QuotientGroup.mk' M x) = 1 ↔ _
    rw [← j.map_one, j.injective.eq_iff]
    exact QuotientGroup.eq_one_iff x
  refine ⟨χ, ?_, hk ▸ frattini_le_coatom hM⟩
  letI : Fact (Nat.card C).Prime := ⟨show (Nat.card (ZMod p)).Prime from (Nat.card_zmod p).symm ▸ hp.out⟩
  apply MonoidHom.range_eq_top.mp
  refine ((χ.comp E.subtype).range.eq_bot_or_eq_top_of_prime_card).resolve_left ?_
  intro hb
  apply hE
  rw [← hk]
  intro x hx
  have h : χ x ∈ (χ.comp E.subtype).range := ⟨⟨x,hx⟩,rfl⟩
  rw [hb] at h
  exact h

omit [Finite G] hp in
theorem detects_inner_intersection (D : Subgroup (MulAut G)) (E : Subgroup G)
    (hE : IsElementaryAt p E) (hfix : ∀ a ∈ D, (∀ x ∈ E, a x = x) → a = 1) :
    D ⊓ E.map MulAut.conj = ⊥ := by
  apply eq_bot_iff.mpr
  rintro a ⟨ha, ⟨x,hx,rfl⟩⟩
  apply hfix _ ha
  intro y hy
  change x * y * x⁻¹ = y
  rw [hE.2 x hx y hy, mul_assoc, mul_inv_cancel, mul_one]

end MannOdd.LineDetection

namespace MannPeriodic.FrattiniCofree
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport PeriodicAutomorphismSequences.Elementary MannOdd.RelativeCocycles MannOdd.Restriction
open MannOdd.ExtensionFactors MannOdd.NonfaithfulConclusion
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [Finite P]

theorem extend_to_cofree {k Q G V : Type} [Field k] [Group Q] [Group G]
    [AddCommGroup V] [Module k V] {A : Rep k Q}
    (S : GroupExtension (Multiplicative A) G Q) (act : CompatibleAction S)
    (i : A ⟶ cofree k Q V) :
    ∃ d : G → cofree k Q V,
      (∀ x y, d (x*y) = d x + (cofree k Q V).ρ (S.rightHom x) (d y)) ∧
      ∀ w : A, d (inlA S w) = i.hom w := by
  let F := cofree k Q V
  let s := normalizedSection S
  let z : cocycles₂ F := ⟨fun gh => i.hom (factor S s gh.1 gh.2),
    (mem_cocycles₂_iff _).mpr fun g h t => by
      have e := congrArg i.hom ((mem_cocycles₂_iff _).mp (factorCocycle S act s).property g h t)
      simpa only [map_add, Rep.hom_comm_apply, factorCocycle_apply] using! e⟩
  obtain ⟨b,hb⟩ := DegreeTwoDetection.cofree_two_boundaries z
  have hclass (g h : Q) : F.ρ g (b h) - b (g*h) + b g = i.hom (factor S s g h) :=
    congrFun hb (g,h)
  have hf0 : factor S s 1 1 = 0 := by
    apply S.inl_injective
    change inlA S (factor S s 1 1) = S.inl 1
    simp only [inl_factor, s, normalizedSection_one, inv_one, mul_one, map_one]
  have hb0 : b 1 = 0 := by
    simpa only [one_mul, map_one, one_apply_eq_self, sub_self, zero_add, hf0, map_zero]
      using hclass 1 1
  let d (x : G) : F := i.hom (coordinate S s x) + b (S.rightHom x)
  refine ⟨d, fun x y => ?_, fun w => ?_⟩
  · dsimp only [d]
    rw [coordinate_mul S act s, map_mul, map_add, map_add, map_add, Rep.hom_comm_apply,
      ← hclass (S.rightHom x) (S.rightHom y)]
    abel
  · change i.hom (coordinate S s (inlA S w)) + b (S.rightHom (inlA S w)) = _
    rw [coordinate_inl S s (normalizedSection_one S), S.rightHom_inl, hb0, add_zero]

theorem cofree_sum_zero (W : Subgroup P) [W.Normal] (hW : IsElementaryAt p W)
    (hΦ : W ≤ frattini P) {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype (P ⧸ W)]
    (i : relativeRepresentation W p ⟶ cofree (ZMod p) (P ⧸ W) V)
    (w : relativeRepresentation W p) : ∑ q, i.hom w q = 0 := by
  classical
  let S := elementaryExtension W p hW
  obtain ⟨d,hd,hw⟩ := extend_to_cofree S (elementaryExtension_compatible W p hW) i
  let f : P →* Multiplicative V := MonoidHom.mk' (fun x => Multiplicative.ofAdd (∑ q, d x q)) (by
    intro x y
    change (∑ q, d (x*y) q) = (∑ q, d x q) + ∑ q, d y q
    rw [hd]
    change ∑ q, (d x q + d y (q * S.rightHom x)) = _
    exact (Finset.sum_add_distrib (s := Finset.univ) (f := fun q => d x q)
      (g := fun q => d y (q * S.rightHom x))).trans (congrArg ((∑ q, d x q) + ·)
        (Function.Bijective.sum_comp (Group.mulRight_bijective (S.rightHom x)) (d y))))
  let f' := f.codRestrict (pTorsion p (Multiplicative V)) (fun x => by
    change p • (f x).toAdd = 0
    exact ZModModule.char_nsmul_eq_zero p _)
  have hq : modPProjection p P (inlA S w) = 1 := frattini_le_modP_ker (hΦ w.toMul.property.1)
  have e : f' (inlA S w) = 1 := by
    change elementaryLift p f' (modPProjection p P (inlA S w)) = 1
    rw [hq, map_one]
  have hv : (∑ q, d (inlA S w) q) = (0:V) :=
    congrArg (fun b : pTorsion p (Multiplicative V) => b.val.toAdd) e
  rwa [hw] at hv

theorem no_cofree_quotient (W : Subgroup P) [W.Normal] (hW : IsElementaryAt p W)
    (hΦ : W ≤ frattini P) {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Nontrivial V]
    (i : relativeRepresentation W p ⟶ cofree (ZMod p) (P ⧸ W) V) :
    ¬ Function.Surjective i.hom := by
  classical
  intro hs
  letI := Fintype.ofFinite (P ⧸ W)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨w,hw⟩ := hs (fun q => if q = 1 then v else 0)
  have e := cofree_sum_zero W hW hΦ i w
  rw [hw] at e
  exact hv (by simpa using! e)

theorem positive_H1 (hP : IsPGroup p P)
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt p W) (hΦ : W ≤ frattini P)
    (hne : W ≠ ⊥) :
    0 < finrank (ZMod p) (H1 (relativeRepresentation W p)) := by
  classical
  let k := ZMod p
  let Q := P ⧸ W
  letI := Fintype.ofFinite Q
  let A := relativeRepresentation W p
  let F := cofree k Q A.ρ.invariants
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (Q → A.ρ.invariants))
  obtain ⟨x,hx,hx1⟩ := exists_mem_notMem_of_lt
    (show (⊥ : Subgroup P) < W from bot_lt_iff_ne_bot.mpr hne)
  let x' : A := Additive.ofMul (⟨x,hx,(fun y hy => hW.2 x hx y hy),hW.1 x hx⟩ : elementaryCenter W p)
  haveI : Nontrivial A := ⟨⟨x',0,fun h => hx1 (congrArg (fun y : A => y.toMul.val) h)⟩⟩
  obtain ⟨v,hv⟩ := ElementaryQuotients.exists_nonzero_invariant (hP.to_quotient W) A
    (Module.finrank_pos_iff.mpr inferInstance)
  letI : Nontrivial A.ρ.invariants := ⟨⟨v,0,fun e => hv (congrArg Subtype.val e)⟩⟩
  obtain ⟨i,hi⟩ := exists_cofree_embedding (hP.to_quotient W) A
  let C := quotientRange i
  letI : FiniteDimensional k C :=
    inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap))
  have hns := no_cofree_quotient W hW hΦ i
  have hR : LinearMap.range i.hom.toLinearMap ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
  letI : Nontrivial C := Submodule.Quotient.nontrivial_iff.mpr hR
  obtain ⟨z,hz⟩ := ElementaryQuotients.exists_nonzero_invariant (hP.to_quotient W) C
    (Module.finrank_pos_iff.mpr inferInstance)
  letI : Nontrivial C.ρ.invariants := ⟨⟨z,0,fun e => hz (congrArg Subtype.val e)⟩⟩
  have pos : 0 < finrank k C.ρ.invariants := Module.finrank_pos_iff.mpr inferInstance
  have h := fixedEuler (B := F) (C := C) i (quotientRangeMap i) hi
    (quotientRangeMap_surjective i) (quotientRangeMap_exact i) cofree_acyclic
  rw [(cofreeFixed (k := k) (Q := Q) (X := A.ρ.invariants)).finrank_eq] at h
  change 0 < finrank k (H1 A)
  omega

end MannPeriodic.FrattiniCofree

namespace MannPeriodic.TwoRankGeometry
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles PeriodicAutomorphismSequences.Elementary
open MannOdd.StrictTransport MannOdd.Restriction
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [Finite P]

def headSocleKernel (p : ℕ) (P : Type) [Group P] : Subgroup (MulAut P) where
  carrier := { a | (∀ z ∈ elementaryCenter (⊤ : Subgroup P) p, a z = z) ∧
    ∀ x, modPProjection p P (a x) = modPProjection p P x }
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨aU,aV⟩ ⟨bU,bV⟩
    exact ⟨fun z hz => (congrArg a (bU z hz)).trans (aU z hz),
      fun x => (aV (b x)).trans (bV x)⟩
  inv_mem' := by
    rintro a ⟨aU,aV⟩
    refine ⟨fun z hz => a.injective ?_, fun x => ?_⟩
    · exact (a.apply_symm_apply z).trans (aU z hz).symm
    · simpa using! (aV (a.symm x)).symm

omit hp [Finite P] in
theorem inners_in_kernel (x : P) : MulAut.conj x ∈ headSocleKernel p P := by
  refine ⟨fun z hz => ?_, fun y => ?_⟩
  · change x*z*x⁻¹=z
    rw [← (hz.2.1 x (mem_top x)).eq, mul_assoc, mul_inv_cancel, mul_one]
  · change modPProjection p P (x*y*x⁻¹) = _
    simp

theorem relative_in_kernel (X : Subgroup P) [X.Normal]
    (hU : elementaryCenter (⊤ : Subgroup P) p ≤ X) (hX : X ≤ frattini P) :
    relativeGroup X p ≤ headSocleKernel p P := by
  intro a ha
  obtain ⟨fix,disp⟩ := (mem_relativeGroup_iff X p a).mp ha
  refine ⟨fun z hz => fix z (hU hz), fun x => ?_⟩
  have h : modPProjection p P (a x * x⁻¹) = 1 :=
    frattini_le_modP_ker (hX (disp x).1)
  exact mul_inv_eq_one.mp (by simpa only [map_mul, map_inv] using! h)

theorem outside_maximum_rank_witness (hP : IsPGroup p P)
    (hU : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P)
    (E : Subgroup P) (hE : E ∈ MaximumElementaryAt p P) (hout : ¬ E ≤ frattini P) :
    ∃ D : Subgroup (MulAut P), D ≤ headSocleKernel p P ∧
      IsElementaryAt p D ∧ Nat.card E ≤ Nat.card D := by
  obtain ⟨χ,hsur,hΦ⟩ := MannOdd.LineDetection.detecting_character hP E hout
  let U := elementaryCenter (⊤ : Subgroup P) p
  let C := Multiplicative (ZMod p)
  have hcen (u : U) : (u : P) ∈ center P :=
    mem_center_iff.mpr fun x => (u.property.2.1 x (mem_top x)).eq.symm
  have hkill (u : U) : χ u.val = 1 := hΦ (hU u.property)
  let sh := CentralCharacters.shearHom U.subtype χ hcen hkill
  let D := sh.range
  let I := E.map (MulAut.conj : P →* MulAut P)
  have hD : D ≤ headSocleKernel p P := by
    rintro _ ⟨f,rfl⟩
    refine ⟨fun z hz => ?_, fun x => ?_⟩
    · change ((f (χ z) : U) : P) * z = z
      rw [hkill ⟨z,hz⟩, map_one]
      exact one_mul _
    · change modPProjection p P ((f (χ x) : P) * x) = _
      rw [map_mul, show modPProjection p P ((f (χ x) : U) : P) = 1 from
        frattini_le_modP_ker (hU (f (χ x)).property), one_mul]
  have hI : I ≤ headSocleKernel p P := by
    rintro _ ⟨x,_,rfl⟩
    exact inners_in_kernel x
  have hDe : IsElementaryAt p D := by
    constructor
    · rintro _ ⟨f,rfl⟩
      exact CentralCharacters.shear_pow_eq_one U.subtype χ hcen hkill p
        (fun z => Subtype.ext z.property.2.2) f
    · rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
      exact ((Commute.all f g).map sh).eq
  have hc : ∀ a ∈ D, ∀ b ∈ I, Commute a b := by
    rintro _ ⟨f,rfl⟩ _ ⟨x,_,rfl⟩
    apply commutes_conj_of_central_displacement
    intro y
    change (f (χ y) : P) * y * y⁻¹ ∈ center P
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using! hcen (f (χ y))
  have hdis : D ⊓ I = ⊥ := by
    apply MannOdd.LineDetection.detects_inner_intersection D E hE.1
    rintro _ ⟨f,rfl⟩ hfix
    have h1 : f = 1 := by
      ext b
      obtain ⟨y,hy⟩ := hsur b
      have e := hfix y y.property
      change (f (χ y.val) : P) * y.val = y.val at e
      change χ y.val = b at hy
      rw [← hy]
      exact mul_right_cancel (e.trans (one_mul y.val).symm)
    rw [h1, map_one]
  have hs : Function.Injective sh := CentralCharacters.shear_injective U.subtype χ hcen
    hkill Subtype.val_injective (fun b => by obtain ⟨y,hy⟩ := hsur b; exact ⟨y,hy⟩)
  have hUD : Nat.card U ≤ Nat.card D := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hs).toEquiv]
    let f (u : U) : C →* U := AddMonoidHom.toMultiplicative
      (LinearMap.toSpanSingleton (ZMod p) (Additive U) (Additive.ofMul u)).toAddMonoidHom
    letI : Finite C := inferInstanceAs (Finite (Multiplicative (ZMod p)))
    letI : Finite (C →* U) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    apply Nat.card_le_card_of_injective f
    intro u v e
    have h := DFunLike.congr_fun e (Multiplicative.ofAdd (1 : ZMod p))
    change (1 : ZMod p) • Additive.ofMul u = (1 : ZMod p) • Additive.ofMul v at h
    simpa only [one_smul] using! h
  have hd := card_sup_mul_card_inf D I (le_normalizer_of_commuting hc)
  rw [hdis, Subgroup.card_bot, Nat.mul_one] at hd
  have he := card_innerImage_times_kernel E
  rw [Nat.card_congr (centerPartEquiv E hE)] at he
  refine ⟨D ⊔ I, sup_le hD hI, elementary_sup_of_commuting hDe (elementary_map _ hE.1) hc, ?_⟩
  rw [hd, ← he, Nat.mul_comm (Nat.card I)]
  exact Nat.mul_le_mul_right _ hUD

open MannPeriodic.RankDropGeometry MannOdd.ElementaryQuotients

def kernelDrop (p : ℕ) (W : Subgroup P) : Prop :=
  ∀ D : Subgroup (MulAut P), D ≤ headSocleKernel p P → IsElementaryAt p D →
    Nat.card D < Nat.card W

private theorem positive_defect_in_kernel (W : Subgroup P) [W.Normal] (hW : IsElementaryAt p W)
    (hU : elementaryCenter (⊤ : Subgroup P) p ≤ W) (hΦ : W ≤ frattini P)
    (hdrop : kernelDrop p W) :
    finrank (ZMod p) (H1 (relativeRepresentation W p)) <
      finrank (ZMod p) (relativeRepresentation W p).ρ.invariants := by
  letI := Fintype.ofFinite (P ⧸ W)
  have h := hdrop _ (relative_in_kernel W hU hΦ) (elementary_relative W)
  rw [card_cocycles_actor, card_coefficient W hW] at h
  have lt := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp h
  have he := cocycleDimension (relativeRepresentation W p)
  omega

private theorem index_ge_four {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q)
    (hnc : ¬ IsCyclic Q) : 4 ≤ Nat.card Q := by
  obtain ⟨n,hn⟩ := hQ.exists_card_eq
  have hn2 : 2 ≤ n := by
    by_contra! hn'
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · letI := (Nat.card_eq_one_iff_unique.mp (hn.trans (pow_zero _))).1
      exact hnc inferInstance
    · exact hnc (isCyclic_of_prime_card (hn.trans (pow_one _)))
  rw [hn]
  exact (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 2).trans
    (Nat.pow_le_pow_right hp.out.pos hn2)

omit [Finite P] in

private theorem quotient_killing_fixed (hP : IsPGroup p P) (A : Rep.{0} (ZMod p) P)
    [FiniteDimensional (ZMod p) A] (m : ℕ)
    (hm : m + finrank (ZMod p) A.ρ.invariants ≤ finrank (ZMod p) A) :
    ∃ (B : Rep.{0} (ZMod p) P) (f : A ⟶ B), Function.Surjective f.hom ∧
      FiniteDimensional (ZMod p) B ∧ finrank (ZMod p) B = m ∧
      ∀ v : A.ρ.invariants, f.hom v.val = 0 := by
  let k := ZMod p
  let j : Rep.trivial k P A.ρ.invariants ⟶ A := {
    hom'.toLinearMap := A.ρ.invariants.subtype
    hom'.isIntertwining' := fun g => by ext v; exact (v.property g).symm }
  let C := quotientRange j
  letI : FiniteDimensional k C :=
    inferInstanceAs (FiniteDimensional k (A ⧸ LinearMap.range j.hom.toLinearMap))
  have dim := (LinearMap.range j.hom.toLinearMap).finrank_quotient_add_finrank
  have hr : finrank k (LinearMap.range j.hom.toLinearMap) = finrank k A.ρ.invariants :=
    LinearMap.finrank_range_of_inj (show Function.Injective j.hom.toLinearMap from Subtype.val_injective)
  have hC : finrank k C + finrank k A.ρ.invariants = finrank k A := by
    simpa only [← hr] using! dim
  obtain ⟨B,f,hf,hfin,he⟩ := exists_equivariant_quotient hP C m (by
    change m + finrank k A.ρ.invariants ≤ finrank k A at hm
    change m ≤ finrank k C
    omega)
  refine ⟨B, quotientRangeMap j ≫ f, hf.comp (quotientRangeMap_surjective j), hfin, he, fun v => ?_⟩
  change f.hom ((quotientRangeMap j).hom v.val) = 0
  have e : v.val ∈ LinearMap.ker (quotientRangeMap j).hom.toLinearMap :=
    (quotientRangeMap_exact j) ▸ (show v.val ∈ LinearMap.range j.hom.toLinearMap from ⟨v,rfl⟩)
  rw [show (quotientRangeMap j).hom v.val = 0 from e, map_zero]

private theorem coefficient_dimension_in_kernel (hP : IsPGroup p P)
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt p W)
    (hU : elementaryCenter (⊤ : Subgroup P) p ≤ W) (hΦ : W ≤ frattini P)
    (hnc : ¬ IsCyclic (P ⧸ W)) (hdrop : kernelDrop p W) :
    finrank (ZMod p) (relativeRepresentation W p) ≤ Nat.card (P ⧸ W) + 2 := by
  classical
  let A := relativeRepresentation W p
  let C := elementaryCenter W p
  have hCW : C = W := le_antisymm (elementaryCenter_le W p) fun x hx =>
    ⟨hx, fun y hy => hW.2 x hx y hy, hW.1 x hx⟩
  let q := Nat.card (P ⧸ W)
  let u := finrank (ZMod p) A.ρ.invariants
  let h := finrank (ZMod p) (H1 A)
  have hd : h < u := positive_defect_in_kernel W hW hU hΦ hdrop
  have hq : 4 ≤ q := index_ge_four (hP.to_quotient W) hnc
  have lo : q * (u - h) + h ≤ finrank (ZMod p) A :=
    CokernelBounds.first_cohomology_lower (hP.to_quotient W) A hd.le
  have hi := Nat.mul_le_mul_right (u-h) hq
  have gap : 2 + u ≤ finrank (ZMod p) A := by omega
  obtain ⟨B,f,hf,hfin,hdim,hkill⟩ := quotient_killing_fixed (hP.to_quotient W) A 2 gap
  letI : FiniteDimensional (ZMod p) B := hfin
  let ψ : C →* Multiplicative B := f.hom.toLinearMap.toAddMonoidHom.toMultiplicative
  have surj : Function.Surjective ψ := fun v => hf v.toAdd
  let X := ψ.ker.map C.subtype
  have hXC : X ≤ C := fun _ ⟨a,_,he⟩ => he ▸ a.2
  have hXW : X ≤ W := hXC.trans hCW.le
  letI : X.Normal := ⟨by
    rintro _ ⟨x, hx, rfl⟩ g
    refine ⟨MulAut.conjNormal g x, ?_, rfl⟩
    change f.hom (A.ρ (QuotientGroup.mk' W g) (Additive.ofMul x)) = 0
    exact (Rep.hom_comm_apply f _ (Additive.ofMul x)).trans
      ((congrArg (B.ρ (QuotientGroup.mk' W g)) (show f.hom (Additive.ofMul x) = 0 from hx)).trans (map_zero _))⟩
  let D := C.map (QuotientGroup.mk' X)
  let e : D ≃* Multiplicative B := ambientImageEquiv ψ surj
  let R := relativeRepresentation X p
  let T := restrictRep D.subtype R
  letI : FiniteDimensional (ZMod p) T := inferInstanceAs (FiniteDimensional (ZMod p) R)
  letI := Fintype.ofFinite (P ⧸ X)
  have hXE : IsElementaryAt p X :=
    ⟨fun x hx => hW.1 x (hXW hx), fun x hx y hy => hW.2 x (hXW hx) y (hXW hy)⟩
  have hcard : Nat.card D = p^2 := (Nat.card_congr e.toEquiv).trans (by change Nat.card B = p^2; rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hdim])
  have hXX := RelativeRestriction.card_quotient_image_mul_inf X C
  rw [show C ⊓ X = X from inf_eq_right.mpr hXC, ← show p ^ 2 = Nat.card D from hcard.symm,
    card_coefficient X hXE, hCW, card_coefficient W hW, ← pow_add] at hXX
  have dims : 2 + finrank (ZMod p) R = finrank (ZMod p) A := (Nat.pow_right_injective hp.out.one_lt) hXX
  have hUX : elementaryCenter (⊤ : Subgroup P) p ≤ X := by
    intro z hz
    let v := (relativeInvariantsEquiv W p hU).symm ⟨z,hz⟩
    exact ⟨v.val.toMul,hkill v,rfl⟩
  have full := hdrop _ (relative_in_kernel X hUX (hXW.trans hΦ)) (elementary_relative X)
  rw [card_cocycles_actor, card_coefficient W hW] at full
  have hless : finrank (ZMod p) (cocycles₁ R) < finrank (ZMod p) A := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp full
  have hz := cocycleDimension R
  have hH : finrank (ZMod p) (H1 R) ≤ finrank (ZMod p) R.ρ.invariants + 1 := by omega
  have idx : D.index = Nat.card (P ⧸ W) := by
    rw [← Subgroup.index_eq_card]
    change (C.map (QuotientGroup.mk' X)).index = W.index
    rw [← hCW]
    exact Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective X) (by rwa [QuotientGroup.ker_mk'])
  have fixed : T.ρ.invariants = ⊤ := by
    apply top_unique
    intro v _ g
    obtain ⟨x,hx,he⟩ := g.property
    change R.ρ g.val v = v
    rw [← he]
    apply Subtype.ext
    change x * v.toMul.val * x⁻¹ = v.toMul.val
    rw [hW.2 _ (hCW ▸ hx) _ (hXW v.toMul.property.1)]
    simp [mul_assoc]
  have dimfix : finrank (ZMod p) T.ρ.invariants = finrank (ZMod p) R := by rw [fixed, finrank_top]
  have lower := elementaryQuotient_cohomology_lower_bound T e.toMonoidHom e.surjective
  rw [hdim, dimfix] at lower
  have upper := subgroupRestrictionInequality (hP.to_quotient X) D R
  change finrank (ZMod p) (H1 T) + _ ≤ finrank (ZMod p) T.ρ.invariants + _ at upper
  rw [dimfix, idx] at upper
  have hi := Nat.mul_le_mul_left (Nat.card (P ⧸ W)) hH
  rw [Nat.mul_add, Nat.mul_one] at hi
  change finrank (ZMod p) A ≤ Nat.card (P ⧸ W) + 2
  change 2 * finrank (ZMod p) R + finrank (ZMod p) R ≤ finrank (ZMod p) R + finrank (ZMod p) (H1 T) at lower
  omega

theorem normal_Frattini_kernel_drop (hP : IsPGroup p P)
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt p W)
    (hU : elementaryCenter (⊤ : Subgroup P) p ≤ W) (hΦ : W ≤ frattini P)
    (hne : W ≠ ⊥) (hnc : ¬ IsCyclic (P ⧸ W)) (hdrop : kernelDrop p W) :
    let A := relativeRepresentation W p
    let q := Nat.card (P ⧸ W)
    finrank (ZMod p) (H1 A) = 1 ∧ finrank (ZMod p) A.ρ.invariants = 2 ∧
      (finrank (ZMod p) A = q+1 ∨ finrank (ZMod p) A = q+2) := by
  let A := relativeRepresentation W p
  have hd := positive_defect_in_kernel W hW hU hΦ hdrop
  have ht := coefficient_dimension_in_kernel hP W hW hU hΦ hnc hdrop
  obtain ⟨delta,hh,_⟩ := Copresentation.small_module_fixed_rank (hP.to_quotient W) hnc A hd ht
  have hlo := CokernelBounds.first_cohomology_lower (hP.to_quotient W) A hd.le
  have hpos := FrattiniCofree.positive_H1 hP W hW hΦ hne
  rw [delta,Nat.mul_one] at hlo
  change 0 < finrank (ZMod p) (H1 A) at hpos
  change finrank (ZMod p) A ≤ _ at ht
  change finrank (ZMod p) (H1 A) < finrank (ZMod p) A.ρ.invariants at hd
  change finrank (ZMod p) (H1 A) = 1 ∧ finrank (ZMod p) A.ρ.invariants = 2 ∧
    (finrank (ZMod p) A = Nat.card (P ⧸ W) + 1 ∨ finrank (ZMod p) A = Nat.card (P ⧸ W) + 2)
  omega

end MannPeriodic.TwoRankGeometry

namespace MannPeriodic.TwoNormalLifts
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction
open MannOdd.ExtensionFactors MannOdd.NonfaithfulConclusion
open MannPeriodic.TwoRankGeometry

theorem fixed_cofree_is_norm {Q V : Type} [Group Q] [Finite Q]
    [AddCommGroup V] [Module (ZMod 2) V] (c : Q) (hc : c ≠ 1) (hc2 : c^2 = 1)
    (f : cofree (ZMod 2) Q V) (hf : (cofree (ZMod 2) Q V).ρ c f = f) :
    ∃ u : cofree (ZMod 2) Q V, u + (cofree (ZMod 2) Q V).ρ c u = f := by
  classical
  letI := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let u (x : Q) : V := if e x < e (x*c) then f x else 0
  refine ⟨u, funext fun x => ?_⟩
  have hxx : x*c*c = x := by rw [mul_assoc, ← pow_two, hc2, mul_one]
  have hne : e x ≠ e (x*c) := by
    intro h
    exact hc (mul_left_cancel ((e.injective h).symm.trans (mul_one x).symm))
  have he : f (x*c) = f x := congrFun hf x
  change u x + u (x*c) = f x
  by_cases h : e x < e (x*c)
  · simp [u,h,hxx,not_lt_of_ge h.le]
  · have h' : e (x*c) < e x := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    simp [u,h,hxx,h',he]

theorem cofree_kills_fixed {Q V : Type} [Group Q] [Finite Q]
    [AddCommGroup V] [Module (ZMod 2) V] {A : Rep (ZMod 2) Q}
    (c : Q) (hc : c ≠ 1) (hc2 : c^2 = 1)
    (b : cofree (ZMod 2) Q V ⟶ A) (hb : ∀ v, A.ρ c (b.hom v) = b.hom v)
    (x : cofree (ZMod 2) Q V) (hx : (cofree (ZMod 2) Q V).ρ c x = x) :
    b.hom x = 0 := by
  obtain ⟨u,rfl⟩ := fixed_cofree_is_norm c hc hc2 x hx
  rw [map_add, Rep.hom_comm_apply, hb, ← two_nsmul]
  exact ZModModule.char_nsmul_eq_zero 2 _

variable {P : Type} [Group P] [Finite P]

def fixedKernel (W : Subgroup P) [W.Normal] (c : P ⧸ W) : Subgroup P :=
  ((quotientAction W 2 c).toMonoidHom.eqLocus (MonoidHom.id _)).map (elementaryCenter W 2).subtype

omit [Finite P] in
theorem fixedKernel_le (W : Subgroup P) [W.Normal] (c : P ⧸ W) :
    fixedKernel W c ≤ elementaryCenter W 2 := fun _ ⟨x,_,h⟩ => h ▸ x.property

omit [Finite P] in
theorem fixedKernel_normal (W : Subgroup P) [W.Normal] (c : P ⧸ W)
    (hc : c ∈ center (P ⧸ W)) : (fixedKernel W c).Normal := by
  constructor
  rintro _ ⟨w,hw,rfl⟩ x
  let q := QuotientGroup.mk' W x
  refine ⟨quotientAction W 2 q w, ?_, rfl⟩
  change quotientAction W 2 c (quotientAction W 2 q w) = quotientAction W 2 q w
  have he := Commute.map ((mem_center_iff.mp hc q).symm) (quotientAction W 2)
  have e := DFunLike.congr_fun he.eq w
  exact e.trans (congrArg (quotientAction W 2 q) (show quotientAction W 2 c w = w from hw))

theorem realize_cofree_restriction (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    (c : P ⧸ W) (hc : c ∈ center (P ⧸ W)) (hc1 : c ≠ 1) (hc2 : c^2 = 1)
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (i : relativeRepresentation W 2 ⟶ cofree (ZMod 2) (P ⧸ W) V)
    (b : cofree (ZMod 2) (P ⧸ W) V ⟶ relativeRepresentation W 2)
    (hb : ∀ v, (relativeRepresentation W 2).ρ c (b.hom v) = b.hom v) :
    letI := fixedKernel_normal W c hc
    ∃ β ∈ relativeGroup (fixedKernel W c) 2, ∀ w : relativeRepresentation W 2,
      β w.toMul.val = (b.hom (i.hom w)).toMul.val * w.toMul.val := by
  let A := relativeRepresentation W 2
  let F := cofree (ZMod 2) (P ⧸ W) V
  let S := elementaryExtension W 2 hW
  let K := fixedKernel W c
  letI : K.Normal := fixedKernel_normal W c hc
  obtain ⟨d,hd,hw⟩ := FrattiniCofree.extend_to_cofree S (elementaryExtension_compatible W 2 hW) i
  let δ (x : P) : A := b.hom (d x)
  have hδ (x y : P) : δ (x*y) = δ x + A.ρ (S.rightHom x) (δ y) := by
    dsimp only [δ]
    rw [hd, map_add, Rep.hom_comm_apply]
  let f : P →* P := MonoidHom.mk' (fun x => inlA S (δ x) * x) (by
    intro x y
    rw [hδ, inlA_add, elementaryExtension_compatible W 2 hW]
    group
    rfl)
  have hK (x : P) : inlA S (δ x) ∈ K := ⟨(δ x).toMul,hb (d x),rfl⟩
  have hf (w : A) : f w.toMul.val = (b.hom (i.hom w)).toMul.val * w.toMul.val := by
    change (b.hom (d (inlA S w))).toMul.val * _ = _
    rw [hw]
  have hfK : ∀ x ∈ K, f x = x := by
    rintro _ ⟨w,hw',rfl⟩
    let w' : A := Additive.ofMul w
    have hwi : F.ρ c (i.hom w') = i.hom w' := by
      rw [← Rep.hom_comm_apply, show A.ρ c w' = w' from hw']
    have hzero := cofree_kills_fixed c hc1 hc2 b hb (i.hom w') hwi
    change f w'.toMul.val = w'.toMul.val
    rw [hf w',hzero]
    exact one_mul _
  have hfi : Function.Involutive f := by
    intro x
    change f (inlA S (δ x) * x) = x
    rw [map_mul, hfK _ (hK x)]
    change inlA S (δ x) * (inlA S (δ x) * x) = x
    rw [← mul_assoc, ← pow_two, show inlA S (δ x) ^ 2 = 1 from (δ x).toMul.property.2.2, one_mul]
  let β := MulEquiv.ofBijective f hfi.bijective
  refine ⟨β, (mem_relativeGroup_iff K 2 β).mpr ⟨hfK,fun x => ?_⟩,hf⟩
  change (inlA S (δ x)*x)*x⁻¹ ∈ elementaryCenter K 2
  rw [mul_assoc,mul_inv_cancel,mul_one]
  exact ⟨hK x,fun y hy => (δ x).toMul.property.2.1 y (fixedKernel_le W c hy).1,
    (δ x).toMul.property.2.2⟩

def displacementOn (p : ℕ) (W K : Subgroup P) [K.Normal] :
    relativeGroup K p →* (elementaryCenter W p → P) :=
  MonoidHom.mk' (fun a w => a.val w.val * w.val⁻¹) (by
    intro a b
    funext w
    let d := b.val w.val * w.val⁻¹
    obtain ⟨aFix,aDisp⟩ := (mem_relativeGroup_iff K p _).mp a.property
    have dK : d ∈ elementaryCenter K p := ((mem_relativeGroup_iff K p _).mp b.property).2 w
    have hb : b.val w.val = d * w.val := by simp [d,mul_assoc]
    change a.val (b.val w.val) * w.val⁻¹ = (a.val w.val * w.val⁻¹) * d
    calc
      _ = d * (a.val w.val * w.val⁻¹) := by rw [hb,map_mul,aFix _ dK.1,mul_assoc]
      _ = _ := (dK.2.1 _ (aDisp w.val).1).eq)

omit [Finite P] in
private theorem displacement_ker (p : ℕ) (W K : Subgroup P) [W.Normal] [K.Normal]
    (hW : IsElementaryAt p W) (hKW : K ≤ W) :
    (displacementOn p W K).ker = (relativeGroup W p).subgroupOf (relativeGroup K p) := by
  ext a
  constructor
  · intro ha
    apply (mem_relativeGroup_iff W p a.val).mpr
    refine ⟨fun w hw => ?_,fun x => ?_⟩
    · let w' : elementaryCenter W p := ⟨w,hw,(fun y hy => hW.2 w hw y hy),hW.1 w hw⟩
      exact mul_inv_eq_one.mp (congrFun (show displacementOn p W K a = 1 from ha) w')
    · have h := ((mem_relativeGroup_iff K p a.val).mp a.property).2 x
      exact ⟨hKW h.1,fun y hy => hW.2 _ (hKW h.1) y hy,h.2.2⟩
  · intro ha
    change displacementOn p W K a = 1
    funext w
    change a.val w.val * w.val⁻¹ = 1
    rw [((mem_relativeGroup_iff W p a.val).mp ha).1 w.val w.property.1, mul_inv_cancel]

noncomputable def throughCofree (W : Subgroup P) [W.Normal] (c : P ⧸ W)
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (i : relativeRepresentation W 2 ⟶ cofree (ZMod 2) (P ⧸ W) V) :
    Set (elementaryCenter W 2 → P) :=
  Set.range fun b : { b : cofree (ZMod 2) (P ⧸ W) V ⟶ relativeRepresentation W 2 //
    ∀ v, (relativeRepresentation W 2).ρ c (b.hom v) = b.hom v } =>
    fun w => (b.val.hom (i.hom (Additive.ofMul w))).toMul.val

theorem cofree_restriction_order (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    (c : P ⧸ W) (hc : c ∈ center (P ⧸ W)) (hc1 : c ≠ 1) (hc2 : c^2 = 1)
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (i : relativeRepresentation W 2 ⟶ cofree (ZMod 2) (P ⧸ W) V) :
    letI := fixedKernel_normal W c hc
    Nat.card (throughCofree W c i) *
      Nat.card ((relativeGroup W 2).subgroupOf (relativeGroup (fixedKernel W c) 2)) ≤
      Nat.card (relativeGroup (fixedKernel W c) 2) := by
  let K := fixedKernel W c
  letI : K.Normal := fixedKernel_normal W c hc
  let φ := displacementOn 2 W K
  have hI : throughCofree W c i ⊆ (φ.range : Set (elementaryCenter W 2 → P)) := by
    rintro _ ⟨⟨b,hb⟩,rfl⟩
    obtain ⟨β,hβ,hr⟩ := realize_cofree_restriction W hW c hc hc1 hc2 i b hb
    refine ⟨⟨β,hβ⟩,funext fun w => ?_⟩
    change β w.val * w.val⁻¹ = (b.hom (i.hom (Additive.ofMul w))).toMul.val
    rw [show β w.val = (b.hom (i.hom (Additive.ofMul w))).toMul.val * w.val from hr (Additive.ofMul w),
      mul_assoc,mul_inv_cancel,mul_one]
  have hs : Nat.card (throughCofree W c i) ≤ Nat.card φ.range :=
    Nat.card_le_card_of_injective (Set.inclusion hI) (Set.inclusion_injective hI)
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
    displacement_ker 2 W K hW ((fixedKernel_le W c).trans (elementaryCenter_le W 2))] at h
  exact (Nat.mul_le_mul_right _ hs).trans_eq h.symm

def kernelCocycles (p : ℕ) (W K : Subgroup P) [W.Normal] :
    Subgroup (cocycles (quotientAction W p)) where
  carrier := {d | ∀ q, (d.val q).val ∈ K}
  one_mem' := fun _ => K.one_mem
  mul_mem' := fun ha hb q => K.mul_mem (ha q) (hb q)
  inv_mem' := fun ha q => K.inv_mem (ha q)

omit [Finite P] in
private theorem rel_displacement (p : ℕ) (W : Subgroup P) [W.Normal]
    (d : cocycles (quotientAction W p)) (x : P) :
    relativeHom W p d x * x⁻¹ = (d.val (QuotientGroup.mk' W x)).val := by
  change ((d.val (QuotientGroup.mk' W x)).val*x)*x⁻¹ = _
  rw [mul_assoc,mul_inv_cancel,mul_one]

omit [Finite P] in

noncomputable def kernelCocyclesEquiv (p : ℕ) (W K : Subgroup P) [W.Normal] [K.Normal]
    (hKW : K ≤ W) :
    kernelCocycles p W K ≃ (relativeGroup W p).subgroupOf (relativeGroup K p) := by
  let F := relativeGroup W p
  let F' := relativeGroup K p
  have hm (d : kernelCocycles p W K) : relativeHom W p d.val ∈ F' := by
    have hF : relativeHom W p d.val ∈ F := ⟨d.val,rfl⟩
    refine (mem_relativeGroup_iff K p _).mpr
      ⟨fun x hx => ((mem_relativeGroup_iff W p _).mp hF).1 x (hKW hx), ?_⟩
    intro x
    rw [rel_displacement]
    exact ⟨d.property _,fun y hy => (d.val.val _).property.2.1 y (hKW hy),
      (d.val.val _).property.2.2⟩
  let f (d : kernelCocycles p W K) : F.subgroupOf F' :=
    ⟨⟨relativeHom W p d.val,hm d⟩,d.val,rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro d e h
    exact Subtype.ext (relativeHom_injective W p (congrArg (fun a : F.subgroupOf F' => a.val.val) h))
  · intro a
    have ha : a.val.val ∈ F := a.property
    obtain ⟨d,hd⟩ := ha
    have hk (q : P ⧸ W) : (d.val q).val ∈ K := by
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective W q
      rw [← rel_displacement, hd]
      exact (((mem_relativeGroup_iff K p _).mp a.val.property).2 x).1
    exact ⟨⟨d,hk⟩,Subtype.ext (Subtype.ext hd)⟩

theorem cofree_inflated_order (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    (c : P ⧸ W) (hc : c ∈ center (P ⧸ W)) (hc1 : c ≠ 1) (hc2 : c^2 = 1)
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (i : relativeRepresentation W 2 ⟶ cofree (ZMod 2) (P ⧸ W) V) :
    letI := fixedKernel_normal W c hc
    Nat.card (throughCofree W c i) * Nat.card (kernelCocycles 2 W (fixedKernel W c)) ≤
      Nat.card (relativeGroup (fixedKernel W c) 2) := by
  let K := fixedKernel W c
  letI : K.Normal := fixedKernel_normal W c hc
  have hKW : K ≤ W := (fixedKernel_le W c).trans (elementaryCenter_le W 2)
  rw [Nat.card_congr (kernelCocyclesEquiv 2 W K hKW)]
  exact cofree_restriction_order W hW c hc hc1 hc2 i

end MannPeriodic.TwoNormalLifts

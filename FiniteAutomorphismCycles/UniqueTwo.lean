import FiniteAutomorphismCycles.OddCycles

/-! Analyze a unique maximum at the prime two, separating cyclic and noncyclic quotients. -/

open scoped IsMulCommutative

namespace MannPeriodic.TwoActorMultiplicity
open Subgroup CategoryTheory Module groupCohomology MannOdd MannOdd.RelativeCocycles MannOdd.Transport
open MannOdd.StrictTransport MannPeriodic.Residual MannTwo.DetectedTrace MannTwo.TraceGeometry
variable {P : Type} [Group P] [Finite P]

private abbrev k := ZMod 2

private theorem all_maxima_eq {G : Type*} [Group G] (h : Subsingleton (MaximumElementaryAt 2 G))
    {E F : Subgroup G} (hE : E ∈ MaximumElementaryAt 2 G) (hF : F ∈ MaximumElementaryAt 2 G) : E = F :=
  congrArg Subtype.val (h.elim (⟨E,hE⟩ : MaximumElementaryAt 2 G) ⟨F,hF⟩)

theorem many_of_moving (hP : IsPGroup 2 P) (hSoc : U 2 P ≤ frattini P)
    (cap : RankCap 2 P) (move : Moves P) : ¬ Subsingleton (MaximumElementaryAt 2 (MulAut P)) := by
  intro unique
  obtain ⟨T,x,hx,b,hb⟩ := move
  have mov : Moves P := ⟨T,x,hx,b,hb⟩
  apply TwoMovingExclusion.no_moving_maximum hP hSoc cap T ⟨x,hx,b,hb⟩
  intro E hE iE F hF iF
  apply movingProduct_injective_on_family (frattini P) hE hF (K := ⊥) bot_le bot_le
  · rw [bot_sup_eq,inf_eq_left.mpr iE]
  · rw [bot_sup_eq,inf_eq_left.mpr iF]
  · exact all_maxima_eq unique (moving_maxima_and_cover hP hSoc cap mov E hE).1
      (moving_maxima_and_cover hP hSoc cap mov F hF).1

theorem many_of_fixed [Nontrivial P] (hP : IsPGroup 2 P) (hA : IsPGroup 2 (MulAut P))
    (hSoc : U 2 P ≤ frattini P) (cap : RankCap 2 P) (line : TwoFixedLine.FixedLine 2 P)
    (many : ¬ Subsingleton (MaximumElementaryAt 2 P)) :
    ¬ Subsingleton (MaximumElementaryAt 2 (MulAut P)) := by
  intro unique
  let prod (E : Subgroup P) := LineDetection.shearSubgroup hSoc ⊔ E.map MulAut.conj
  have hmax (E : Subgroup P) (hE : E ∈ MaximumElementaryAt 2 P) :
      prod E ∈ MaximumElementaryAt 2 (MulAut P) := TwoFixedLine.shear_product_maximum hSoc hP cap line E hE
  apply AbsorbingLocal.no_absorbing_fixed_line hP hSoc cap line many
  · intro E F hE hF
    apply TwoFixedLine.fixed_trace_reflects hSoc hP hA cap line hE hF
    exact congrArg (fun A : Subgroup (MulAut P) => A ⊓ frattini (MulAut P))
      (all_maxima_eq unique (hmax E hE) (hmax F hF))
  · intro F hF
    apply map_le_iff_le_comap.mpr
    apply sSup_le
    intro E hE
    apply map_le_iff_le_comap.mp
    exact le_sup_right.trans ((all_maxima_eq unique (hmax E hE) hF).le)

set_option synthInstance.maxHeartbeats 120000 in

theorem many_of_regular (hP : IsPGroup 2 P) (hA : IsPGroup 2 (MulAut P)) (cap : RankCap 2 P)
    (hnc : ¬ IsCyclic (P ⧸ J 2 P)) (hU : Nat.card (U 2 P) = 2)
    (hH : finrank k (H1 (Thompson.thompsonRep 2 P)) = 0)
    (many : ¬ Subsingleton (MaximumElementaryAt 2 P)) :
    ¬ Subsingleton (MaximumElementaryAt 2 (MulAut P)) := by
  classical
  intro unique
  obtain ⟨A⟩ := MannTwo.RegularTransfer.exists_actor hP cap many hnc hU hH
  let C := traceSubgroup (J 2 P)
  let prod (E : Subgroup P) := A.D ⊔ E.map MulAut.conj
  have same {E F : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P) (hF : F ∈ MaximumElementaryAt 2 P) :
      prod E = prod F := all_maxima_eq unique (MannTwo.RegularTransfer.maximum_product hP cap hnc hU hH A E hE).1
        (MannTwo.RegularTransfer.maximum_product hP cap hnc hU hH A F hF).1
  have same_trace {E F : Subgroup P} (hE : E ∈ MaximumElementaryAt 2 P) (hF : F ∈ MaximumElementaryAt 2 P) :
      E ⊓ C = F ⊓ C := MannTwo.RegularTransfer.trace_reflects hP hA cap hnc hU hH A hE hF
        (congrArg (fun B : Subgroup (MulAut P) => B ⊓ traceSubgroup (J 2 (MulAut P))) (same hE hF))
  apply many
  constructor
  intro E F
  apply Subtype.ext
  apply MannTwo.CollisionEnd.no_collision hP cap hnc hU hH A E.property F.property (same E.property F.property)
  apply le_antisymm _ (inf_le_inf_right C (elementaryCenter_le_maximum E.property (Thompson.maximum_le E.property)))
  apply le_inf _ inf_le_right
  rw [←Thompson.intersection_eq_elementaryCenter]
  apply le_sInf
  intro B hB
  exact (same_trace E.property hB).le.trans inf_le_left

theorem many_actor_of_many [Nontrivial P] (hP : IsPGroup 2 P) (hA : IsPGroup 2 (MulAut P))
    (hSoc : U 2 P ≤ frattini P) (cap : RankCap 2 P) (hna : commutator P ≠ ⊥)
    (hD : ¬ Nonempty (P ≃* DihedralGroup 4)) (many : ¬ Subsingleton (MaximumElementaryAt 2 P)) :
    ¬ Subsingleton (MaximumElementaryAt 2 (MulAut P)) := by
  classical
  by_cases out : ∃ E : MaximumElementaryAt 2 P, ¬ E.val ≤ frattini P
  · rcases outside_cases hP hSoc cap out with line | m | hd
    · exact many_of_fixed hP hA hSoc cap line.some many
    · exact many_of_moving hP hSoc cap m
    · exact (hD hd).elim
  · have hJ : J 2 P ≤ frattini P := sSup_le (fun E hE => Classical.byContradiction (fun no => out ⟨⟨E,hE⟩,no⟩))
    rcases TwoScalarExclusion.inside_equality_or_regular hP hna many cap hJ with eq | ⟨hu,hz⟩
    · obtain ⟨_,f,hf,_⟩ := EqualCohomology.thompson_transfer_of_eq cap eq
      exact fun unique => many ⟨fun E F => hf (unique.elim (f E) (f F))⟩
    · apply many_of_regular hP hA cap _ hu hz many
      intro h
      letI := Thompson.cyclic_of_frattini_quotient (J 2 P) hJ h
      letI := IsCyclic.commGroup (α := P)
      exact hna (commutator_eq_bot_iff_le_centralizer.mpr fun _ _ => mem_centralizer_iff.mpr (fun _ _ => mul_comm _ _))

end MannPeriodic.TwoActorMultiplicity

namespace MannPeriodic.Cycle
open Subgroup MannOdd MannOdd.Transport MannPeriodic.Residual
universe u

private theorem actor_family_subsingleton_of_equiv {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) (hu : Subsingleton (MaximumElementaryAt 2 H)) : Subsingleton (MaximumElementaryAt 2 G) := by
  constructor
  intro E F
  have he : E.val.map e.toMonoidHom = F.val.map e.toMonoidHom := congrArg Subtype.val
    (hu.elim (⟨E.val.map e.toMonoidHom,maximum_map e E.property⟩ : MaximumElementaryAt 2 H)
      ⟨F.val.map e.toMonoidHom,maximum_map e F.property⟩)
  have h := congrArg (Subgroup.comap e.toMonoidHom) he
  rw [comap_map_eq_self_of_injective e.injective,comap_map_eq_self_of_injective e.injective] at h
  exact Subtype.ext h

theorem many_everywhere_of_many {ι : Type u} [Finite ι] (C : Cycle.{u,0} ι) (i : ι)
    (hi : IsPGroup 2 (C.Phase i)) (hne : Nontrivial (C.Phase i))
    (hD : ∀ j, ¬ Nonempty (C.Phase j ≃* DihedralGroup 4))
    {k : ι} (many : ¬ Subsingleton (MaximumElementaryAt 2 (C.Phase k))) :
    ∀ j, ¬ Subsingleton (MaximumElementaryAt 2 (C.Phase j)) := by
  have phases := C.all_nonabelian_two_groups hi hne
  have soc := (C.two_socle_and_ranks hi hne).2
  apply C.all_of_successor_step (fun j => ¬ Subsingleton (MaximumElementaryAt 2 (C.Phase j))) many
  intro j hprev unique
  let l := C.prev j
  letI : Nontrivial (C.Phase l) := by
    by_contra hs
    letI := not_nontrivial_iff_subsingleton.mp hs
    exact (phases l).2 (Subsingleton.elim _ _)
  have hn := TwoActorMultiplicity.many_actor_of_many (phases l).1 ((phases j).1.of_equiv (C.mark j))
    (soc l) (C.two_rank_caps hi hne l) (phases l).2 (hD l) hprev
  exact hn (actor_family_subsingleton_of_equiv (C.mark j).symm unique)

theorem dihedral_of_one_multiple {ι : Type u} [Finite ι] (C : Cycle.{u,0} ι) (i : ι)
    (hi : IsPGroup 2 (C.Phase i)) (hne : Nontrivial (C.Phase i)) {k : ι}
    (many : ¬ Subsingleton (MaximumElementaryAt 2 (C.Phase k))) :
    Nonempty (C.Phase i ≃* DihedralGroup 4) := by
  by_contra no
  have hD (j : ι) (d : Nonempty (C.Phase j ≃* DihedralGroup 4)) : False := no (C.all_dihedral_of_one d i)
  exact no (C.dihedral_of_multiple_everywhere i hi hne (C.many_everywhere_of_many i hi hne hD many))

end MannPeriodic.Cycle

namespace MannPeriodic.TwoExceptionalGrowth
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction
open MannPeriodic.TwoNormalCount MannPeriodic.TwoNormalLifts MannPeriodic.TwoNormalFirstCase

theorem q_add_one_relative_growth {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W) (hnc : ¬ IsCyclic (P ⧸ W))
    (hu : finrank (ZMod 2) (relativeRepresentation W 2).ρ.invariants = 2)
    (h1 : finrank (ZMod 2) (H1 (relativeRepresentation W 2)) = 1)
    (ht : finrank (ZMod 2) (relativeRepresentation W 2) = Nat.card (P ⧸ W) + 1) :
    ∃ E : Subgroup (MulAut P), IsElementaryAt 2 E ∧ Nat.card W * 2 ≤ Nat.card E := by
  classical
  let k := ZMod 2
  let Q := P ⧸ W
  let A := relativeRepresentation W 2
  letI := Fintype.ofFinite Q
  letI : Nontrivial Q := not_subsingleton_iff_nontrivial.mp (fun h => hnc inferInstance)
  obtain ⟨c,_,hc,ho⟩ := UniqueMaximum.exists_central_prime_order 2 (hP.to_quotient W)
    (⊤ : Subgroup Q) top_ne_bot
  have hc1 : c ≠ 1 := fun h => by simp [h] at ho
  have hc2 : c^2 = 1 := ho ▸ pow_orderOf_eq_one c
  let K := fixedKernel W c
  letI : K.Normal := fixedKernel_normal W c hc
  let F := cofree k Q A.ρ.invariants
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (Q → A.ρ.invariants))
  obtain ⟨i,hi⟩ := exists_cofree_embedding (hP.to_quotient W) A
  let B := quotientRange i
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap))
  have hF : finrank k F = Nat.card Q * 2 := by
    change finrank k (Q → A.ρ.invariants) = _
    rw [Module.finrank_pi_fintype,hu]
    simp [Nat.card_eq_fintype_card]
  have hB : finrank k B + 1 = Nat.card Q := by
    have h := (LinearMap.range i.hom.toLinearMap).finrank_quotient_add_finrank
    change finrank k B + finrank k (LinearMap.range i.hom.toLinearMap) = finrank k F at h
    rw [LinearMap.finrank_range_of_inj hi,ht,hF] at h
    change finrank k B + (Nat.card Q + 1) = Nat.card Q * 2 at h
    omega
  have hfix : finrank k B.ρ.invariants = 1 := by
    have h := fixedEuler (B := F) (C := B) i (quotientRangeMap i) hi
      (quotientRangeMap_surjective i) (quotientRangeMap_exact i) cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := Q) (X := A.ρ.invariants)).finrank_eq,h1,hu] at h
    omega
  obtain ⟨z,hz⟩ := spanning_of_codimension_one (hP.to_quotient W) B hB hfix
  have hker := kernel_bound_of_spanning W c hc i z hz
  have hcount := cofree_cocycle_count W hW c hc hc1 hc2 i
  change Nat.card K ^ finrank k A.ρ.invariants * Nat.card (kernelCocycles 2 W K) ≤
    Nat.card (relativeGroup K 2) * _ at hcount
  rw [hu] at hcount
  have hk : Nat.card K ^ 2 ≤ Nat.card (relativeGroup K 2) :=
    Nat.le_of_mul_le_mul_right (hcount.trans (Nat.mul_le_mul_left _ hker)) Nat.card_pos
  have hcard : Nat.card K = 2 ^ finrank k (fixedVectors A c) := by
    rw [← Nat.card_congr (fixedAmbientEquiv W c),Module.natCard_eq_pow_finrank (K := k),Nat.card_zmod]
  have hnorm := TwoFixedNormRank.q_add_one_fixed_rank (hP.to_quotient W) A hu h1 ht c hc1 hc2
  have hsize : Nat.card K ^ 2 = Nat.card W * 2 := by
    rw [hcard,← pow_mul,Nat.mul_comm _ 2,hnorm,pow_succ,RankDropGeometry.card_coefficient W hW]
  exact ⟨relativeGroup K 2,RankDropGeometry.elementary_relative K,hsize ▸ hk⟩

end MannPeriodic.TwoExceptionalGrowth

namespace MannPeriodic.TwoCyclicReversal
open Polynomial Submodule MannOdd
open scoped Polynomial
noncomputable section

private abbrev k := ZMod 2

private abbrev modulus (n : ℕ) : Ideal k[X] := Ideal.span {X^n}

private abbrev Block (n : ℕ) := k[X] ⧸ modulus n

private abbrev xbar (n : ℕ) : Block n := Ideal.Quotient.mk (modulus n) X

private theorem nil (n : ℕ) : xbar n ^ n = 0 := by
  rw [xbar,← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private def tau (n : ℕ) : (Block n)ˣ := (IsNilpotent.isUnit_one_add ⟨n,nil n⟩).unit

private theorem tau_val (n : ℕ) : (tau n : Block n) = 1 + xbar n :=
  (IsNilpotent.isUnit_one_add ⟨n,nil n⟩).unit_spec

private theorem delta (n : ℕ) : ((tau n)⁻¹ : (Block n)ˣ).val - 1 =
    ((tau n)⁻¹ : (Block n)ˣ).val * xbar n := by
  have hn : -xbar n = xbar n := neg_eq_of_add_eq_zero_left (by
    rw [← two_nsmul]; exact ZModModule.char_nsmul_eq_zero 2 _)
  calc
    _ = ((tau n)⁻¹ : (Block n)ˣ).val * (1 - (tau n).val) := by rw [mul_sub,mul_one,Units.inv_mul]
    _ = ((tau n)⁻¹ : (Block n)ˣ).val * (-xbar n) := by rw [tau_val]; ring
    _ = _ := by rw [hn]

private def flip (n : ℕ) : Block n →ₐ[k] Block n :=
  Ideal.Quotient.liftₐ (modulus n) (aeval ((tau n)⁻¹.val - 1)) (by
    intro f hf
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul,map_pow,aeval_X,delta,mul_pow,nil,mul_zero,zero_mul])

private theorem flip_x (n : ℕ) : flip n (xbar n) = (tau n)⁻¹.val - 1 := aeval_X _

private theorem flip_tau (n : ℕ) : flip n (tau n).val = (tau n)⁻¹.val := by
  rw [tau_val,map_add,map_one,flip_x]; abel

private theorem flip_tau_inv (n : ℕ) : flip n (tau n)⁻¹.val = (tau n).val := by
  have h := congrArg (flip n) (tau n).mul_inv
  rw [map_mul,map_one,flip_tau] at h
  calc
    _ = (tau n).val * ((tau n)⁻¹.val * flip n (tau n)⁻¹.val) := by rw [← mul_assoc,Units.mul_inv,one_mul]
    _ = _ := by rw [h,mul_one]

private theorem flip_involutive (n : ℕ) : Function.Involutive (flip n) := by
  intro w
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective w
  let m := Ideal.Quotient.mkₐ k (modulus n)
  have h : ((flip n).comp (flip n)).comp m = m := by
    apply Polynomial.algHom_ext
    change flip n (flip n (xbar n)) = xbar n
    rw [flip_x,map_sub,map_one,flip_tau_inv,tau_val]
    abel
  exact DFunLike.congr_fun h f

private theorem socle_repr (n : ℕ) (u : Block (n+1)) (hu : (X : k[X]) • u = 0) :
    ∃ a : k, u = Ideal.Quotient.mk (modulus (n+1)) (X ^ n * C a) := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective u
  change Ideal.Quotient.mk (modulus (n+1)) (X*f) = 0 at hu
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hu)
  rw [pow_succ'] at hd
  obtain ⟨h,rfl⟩ := (mul_dvd_mul_iff_left (X_ne_zero : (X:k[X]) ≠ 0)).mp hd
  refine ⟨h.coeff 0,Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ?_)⟩
  rw [← mul_sub,pow_succ]
  apply mul_dvd_mul_left
  apply X_dvd_iff.mpr
  simp

private theorem flip_fixed (n : ℕ) (v : Block n) (h : (X : k[X]) • v = 0) : flip n v = v := by
  cases n with
  | zero =>
    have ho : Ideal.Quotient.mk (modulus 0) (1 : k[X]) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton.mpr (by simp)
    have hv : v=0 := by simpa using! congrArg (fun z : Block 0 => z*v) ho
    simp [hv]
  | succ n =>
    obtain ⟨a,rfl⟩ := socle_repr n v h
    let x := xbar (n+1)
    let t := tau (n+1)
    have hmul : t.val * x^n = x^n := by
      rw [tau_val,add_mul,one_mul,← pow_succ',nil,add_zero]
    have hinv : t⁻¹.val * x^n = x^n := by
      have he := congrArg (fun w : Block (n+1) => t⁻¹.val*w) hmul
      change t⁻¹.val * (t.val*x^n) = t⁻¹.val*x^n at he
      exact (by simpa only [← mul_assoc,Units.inv_mul,one_mul] using! he.symm)
    have hpow (m : ℕ) : t⁻¹.val^m*x^n=x^n := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ',mul_assoc,ih,hinv]
    change flip (n+1) ((Ideal.Quotient.mk (modulus (n+1))) (X^n*C a)) = _
    rw [map_mul,map_pow,map_mul,map_pow]
    have hCA : flip (n+1) (Ideal.Quotient.mk (modulus (n+1)) (C a)) =
        Ideal.Quotient.mk (modulus (n+1)) (C a) := (flip (n+1)).commutes a
    rw [hCA]
    change flip (n+1) x ^ n * _ = x ^ n * _
    rw [show flip (n+1) x=t⁻¹.val*x from (flip_x _).trans (delta _),mul_pow,hpow]

private def blockEquiv (n : ℕ) : Block n ≃ₗ[k] Block n :=
  {(flip n).toLinearMap with invFun := flip n,left_inv := flip_involutive n,right_inv := flip_involutive n}

theorem exists_linear_reversal {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (σ : V ≃ₗ[ZMod 2] V)
    (hD : IsNilpotent (σ.toLinearMap - 1)) :
    ∃ S : V ≃ₗ[ZMod 2] V, Function.Involutive S ∧
      (∀ v, S (σ v) = σ.symm (S v)) ∧ ∀ v, σ v = v → S v = v := by
  classical
  let D : Module.End k V := σ.toLinearMap - 1
  obtain ⟨N,hN⟩ := hD
  let M := Module.AEval' D
  let ofV := Module.AEval'.of D
  have htor : Module.IsTorsion' M (Submonoid.powers (X : k[X])) := by
    intro v
    refine ⟨⟨X ^ N, ⟨N, rfl⟩⟩, ?_⟩
    change (X ^ N : k[X]) • v = 0
    apply ofV.symm.injective
    change (Module.AEval.of k V D).symm ((X ^ N : k[X]) • v) = _
    rw [Module.AEval.of_symm_smul,map_pow,aeval_X,show D^N=0 from hN,zero_smul,map_zero]
  obtain ⟨d,j,⟨primary⟩⟩ := Module.torsion_by_prime_power_decomposition irreducible_X htor
  let coord : M ≃ₗ[k[X]] ((i : Fin d) → Block (j i)) :=
    primary.trans (DirectSum.linearEquivFunOnFintype _ _ _)
  let e := ofV.trans (coord.restrictScalars k)
  have he (v : V) : e (D v) = (X : k[X]) • e v := by
    change coord (Module.AEval'.of D (D v)) = (X : k[X]) • coord (Module.AEval'.of D v)
    rw [← Module.AEval'.X_smul_of,coord.map_smul]
  have ht (v : V) (i : Fin d) : e (σ v) i = (tau (j i)).val * e v i := by
    have h := congrFun (he v) i
    change e (σ v-v) i = xbar (j i) * e v i at h
    rw [map_sub,Pi.sub_apply] at h
    rw [tau_val,add_mul,one_mul,add_comm]
    exact (sub_eq_iff_eq_add.mp h)
  let S₀ := LinearEquiv.piCongrRight fun i : Fin d => blockEquiv (j i)
  let S := (e.trans S₀).trans e.symm
  have hs (v : V) (i : Fin d) : e (S v) i = flip (j i) (e v i) := by
    change e (e.symm (S₀ (e v))) i = _
    rw [e.apply_symm_apply]
    rfl
  refine ⟨S,?_,?_,?_⟩
  · intro v
    apply e.injective
    funext i
    rw [hs,hs,flip_involutive]
  · intro v
    apply σ.injective
    rw [σ.apply_symm_apply]
    apply e.injective
    funext i
    rw [ht,hs,ht,map_mul,flip_tau,← mul_assoc,Units.mul_inv,one_mul,hs]
  · intro v hv
    have hd : D v = 0 := sub_eq_zero.mpr hv
    have hzero := (he v).symm.trans (by rw [hd,map_zero])
    apply e.injective
    funext i
    rw [hs]
    exact flip_fixed _ _ (congrFun hzero i)

theorem exists_group_reversal {P : Type*} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (W : Subgroup P) [W.Normal] (hW : Transport.IsElementaryAt 2 W) [IsCyclic (P ⧸ W)] :
    ∃ a : MulAut P, a^2=1 ∧
      (∀ g : P, QuotientGroup.mk' W (a g) = (QuotientGroup.mk' W g)⁻¹) ∧
      ∀ w : W, w.val ∈ Subgroup.center P → a w.val = w.val := by
  classical
  obtain ⟨x,hgen⟩ := CyclicExtension.exists_normal_forms W
  letI : CommGroup W := { (inferInstance : Group W) with
    mul_comm := fun a b => Subtype.ext (hW.2 a.val a.property b.val b.property) }
  letI : Module k (Additive W) := AddCommGroup.zmodModule
    (fun w => show w.toMul^2 = 1 from Subtype.ext (hW.1 _ w.toMul.property))
  let a := MulAut.conjNormal (H := W)
  let act : P →* Module.End k (Additive W) := {
    toFun g := (a g).toAdditive.toAddMonoidHom.toZModLinearMap 2
    map_one' := by
      apply LinearMap.ext
      intro v
      change a 1 v.toMul = v.toMul
      rw [map_one,MulAut.one_apply]
    map_mul' := fun g h => by
      apply LinearMap.ext
      intro v
      change a (g*h) v.toMul = a g (a h v.toMul)
      rw [map_mul,MulAut.mul_apply] }
  let σ := LinearEquiv.ofBijective (act x) (a x).toAdditive.bijective
  obtain ⟨n,hn⟩ := hP x
  have pow : (act x)^2^n=1 :=
    (act.map_pow x (2^n)).symm.trans ((congrArg act hn).trans act.map_one)
  obtain ⟨S,hS,hrev,hsoc⟩ := exists_linear_reversal σ
    ⟨2^n,CyclicOuterNorm.displacement_nilpotent 2 (act x) n pow⟩
  let T : MulAut W := {
    toFun w := (S (Additive.ofMul w)).toMul
    invFun w := (S (Additive.ofMul w)).toMul
    map_mul' u v := S.map_add (Additive.ofMul u) (Additive.ofMul v)
    left_inv w := hS (Additive.ofMul w)
    right_inv w := hS (Additive.ofMul w) }
  have hr : SemiconjBy T (a x) (a x⁻¹) := by
    apply DFunLike.ext
    intro w
    have inv (v : Additive W) : σ.symm v = act x⁻¹ v := by
      apply σ.injective
      rw [σ.apply_symm_apply]
      change v = (act x * act x⁻¹) v
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    exact (hrev (Additive.ofMul w)).trans (inv _)
  have hfix (w : W) (hw : Commute x w.val) : T w = w := by
    apply hsoc (Additive.ofMul w)
    change (a x) w = w
    apply Subtype.ext
    change x*w.val*x⁻¹ = w.val
    rw [hw.eq,mul_assoc,mul_inv_cancel,mul_one]
  obtain ⟨α,hα,hx,hres⟩ := CyclicExtension.lift_reflection W x hgen T
    (fun w => hS (Additive.ofMul w)) hr (fun w hw => (hfix w hw).trans
      (eq_inv_of_mul_eq_one_left (by rw [← pow_two]; exact Subtype.ext (hW.1 _ w.property))))
  refine ⟨α,hα,?_,fun w hw => (hres w).trans (congrArg Subtype.val
    (hfix w (Subgroup.mem_center_iff.mp hw x)))⟩
  intro g
  obtain ⟨w,n,rfl⟩ := hgen g
  rw [map_mul,map_zpow,hx,hres,map_mul,map_mul,map_zpow,map_zpow,map_inv,
    show QuotientGroup.mk' W w.val = 1 from (QuotientGroup.eq_one_iff _).mpr w.property,
    show QuotientGroup.mk' W (T w).val = 1 from (QuotientGroup.eq_one_iff _).mpr (T w).property,
    one_mul,one_mul,inv_zpow]

end
end MannPeriodic.TwoCyclicReversal

namespace MannPeriodic.TwoUniqueCyclic
open Subgroup Module groupCohomology MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction
variable {P : Type} [Group P] [Finite P]

omit [Finite P] in
private theorem kernel_not_central (W : Subgroup P) [W.Normal] [IsCyclic (P ⧸ W)]
    (hn : commutator P ≠ ⊥) : ¬ W ≤ center P := by
  intro h
  letI := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' W) (by rwa [QuotientGroup.ker_mk'])
  exact hn (commutator_eq_bot_iff_le_centralizer.mpr fun x _ =>
    mem_centralizer_iff.mpr fun y _ => mul_comm y x)

theorem two_lt_quotient_card (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    [IsCyclic (P ⧸ W)] (hn : commutator P ≠ ⊥)
    (hF : Nat.card (relativeGroup W 2) = Nat.card W) : 2 < Nat.card (P ⧸ W) := by
  classical
  let k := ZMod 2
  let Q := P ⧸ W
  let A := relativeRepresentation W 2
  letI := Fintype.ofFinite Q
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Q)
  have hnon : A.ρ g ≠ 1 := by
    intro h
    apply kernel_not_central W hn
    intro w hw
    apply mem_center_iff.mpr
    intro x
    have hker : zpowers g ≤ A.ρ.ker := zpowers_le.mpr h
    have triv : A.ρ (QuotientGroup.mk' W x) = 1 := hker (hg _)
    let v : A := Additive.ofMul (⟨w,hw,fun y hy => hW.2 _ hw _ hy,hW.1 _ hw⟩ : elementaryCenter W 2)
    have he := congrArg (fun z : A => z.toMul.val) (DFunLike.congr_fun triv v)
    change x*w*x⁻¹ = w at he
    exact mul_inv_eq_iff_eq_mul.mp he
  have hd := hF
  rw [RankDropGeometry.card_cocycles_actor,RankDropGeometry.card_coefficient W hW] at hd
  have z : finrank k (cocycles₁ A) = finrank k A := Nat.pow_right_injective (by decide : 1 < 2) hd
  have dim := cocycleDimension A
  have hnorm := cyclicNorm_rank A g hg
  change finrank k (cocycles₁ A) + finrank k A.ρ.invariants = finrank k A + finrank k (H1 A) at dim
  change finrank k (LinearMap.range (cyclicNorm A g)) + finrank k (H1 A) = finrank k A.ρ.invariants at hnorm
  have nr : cyclicNorm A g = 0 := LinearMap.range_eq_bot.mp
    (Submodule.finrank_eq_zero.mp (by omega : finrank k (LinearMap.range (cyclicNorm A g)) = 0))
  have gen := orderOf_eq_card_of_forall_mem_zpowers hg
  by_contra! hsmall
  change Nat.card Q ≤ 2 at hsmall
  have pos := orderOf_pos g
  rcases (show orderOf g=1 ∨ orderOf g=2 by omega) with h | h
  · exact hnon (by rw [orderOf_eq_one_iff.mp h,map_one])
  · rw [LocalCocycles.cyclicNorm_eq_displacement_pow A g h,show 2-1=1 by decide,pow_one] at nr
    exact hnon (sub_eq_zero.mp nr)

theorem four_le_actor_quotient (hP : IsPGroup 2 P) (hA : IsPGroup 2 (MulAut P))
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W) [IsCyclic (P ⧸ W)]
    (hcard : 2 < Nat.card (P ⧸ W)) (V : Subgroup (MulAut P)) [V.Normal]
    (hact : ∀ β ∈ V, ∀ z : P, QuotientGroup.mk' W (β z) = QuotientGroup.mk' W z)
    (hne : (OuterQuotient.innerAut P).map (QuotientGroup.mk' V) ≠ ⊥) :
    4 ≤ maximumOrder 2 (MulAut P ⧸ V) := by
  classical
  let Q := P ⧸ W
  let A := MulAut P
  let Q' := A ⧸ V
  let π := QuotientGroup.mk' W
  let p := QuotientGroup.mk' V
  let I := (OuterQuotient.innerAut P).map p
  letI : I.Normal := (OuterQuotient.instInnerAutNormal P).map p (QuotientGroup.mk'_surjective V)
  obtain ⟨α,hα,hrev,_⟩ := TwoCyclicReversal.exists_group_reversal hP W hW
  have hout : p α ∉ I := by
    rintro ⟨_,⟨x,rfl⟩,he⟩
    have hv : α*(MulAut.conj x)⁻¹ ∈ V := (QuotientGroup.eq_one_iff _).mp (by
      change p (α*(MulAut.conj x)⁻¹) = 1
      rw [map_mul,map_inv,← he,mul_inv_cancel])
    have hr (z : P) : π z = (π z)⁻¹ := by
      have hh := hact _ hv (MulAut.conj x z)
      have hleft : (α*(MulAut.conj x)⁻¹) (MulAut.conj x z) = α z := congrArg α ((MulAut.conj x).symm_apply_apply z)
      rw [hleft] at hh
      letI : CommGroup Q := IsCyclic.commGroup
      have hx : π (MulAut.conj x z) = π z := by
        change π (x*z*x⁻¹) = π z
        simp
      exact (hh.trans hx).symm.trans (hrev z)
    obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Q)
    obtain ⟨v,hv⟩ := QuotientGroup.mk'_surjective W g
    have hs := hr v
    change (QuotientGroup.mk' W v) = _ at hs
    change π v = g at hv
    change π v = (π v)⁻¹ at hs
    rw [hv] at hs
    have hd := orderOf_dvd_of_pow_eq_one (show g^2=1 from (pow_two g).trans ((congrArg (fun a => g*a) hs).trans (mul_inv_cancel g)))
    exact (not_le_of_gt hcard) (hg ▸ Nat.le_of_dvd (by decide : 0<2) hd)
  obtain ⟨c,hc,hcentral,order⟩ := UniqueMaximum.exists_central_prime_order 2 (hA.to_quotient V) I hne
  let E := zpowers c
  have he : IsElementaryAt 2 E := by
    constructor
    · rintro z ⟨n,rfl⟩
      rw [← zpow_natCast,← zpow_mul,Int.mul_comm,zpow_mul,zpow_natCast,← order,pow_orderOf_eq_one,one_zpow]
    · rintro z ⟨m,rfl⟩ w ⟨n,rfl⟩
      exact ((Commute.refl c).zpow_zpow m n).eq
  have h := DirectFactors.double_by_involution E he (p α) ((p.map_pow α 2).symm.trans (by rw [hα,map_one]))
    (fun z hz => (mem_center_iff.mp ((zpowers_le.mpr hcentral) hz) _)) (fun hz => hout ((zpowers_le.mpr hc) hz))
  simpa only [E,Nat.card_zpowers,order] using! h

theorem four_le_quotient_maximum (hP : IsPGroup 2 P) (hA : IsPGroup 2 (MulAut P))
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W) [IsCyclic (P ⧸ W)]
    (hn : commutator P ≠ ⊥) (hcard : 2 < Nat.card (P ⧸ W))
    (V : Subgroup (MulAut P)) [V.Normal] (hV : V = relativeGroup W 2) :
    4 ≤ maximumOrder 2 (MulAut P ⧸ V) := by
  classical
  let p := QuotientGroup.mk' V
  let I := (OuterQuotient.innerAut P).map p
  have hne : I ≠ ⊥ := by
    intro hz
    apply kernel_not_central W hn
    intro w hw
    apply mem_center_iff.mpr
    intro x
    have hx : p (MulAut.conj x) ∈ I := ⟨_,⟨x,rfl⟩,rfl⟩
    have hx' : MulAut.conj x ∈ V := (QuotientGroup.eq_one_iff _).mp (hz ▸ hx : p (MulAut.conj x) ∈ ⊥)
    have hfix := ((mem_relativeGroup_iff W 2 _).mp (hV ▸ hx')).1 w hw
    change x*w*x⁻¹=w at hfix
    exact mul_inv_eq_iff_eq_mul.mp hfix
  apply four_le_actor_quotient hP hA W hW hcard V _ hne
  intro β hb z
  apply mul_inv_eq_one.mp
  rw [← map_inv,← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr (((mem_relativeGroup_iff W 2 β).mp (hV ▸ hb)).2 _).1

theorem relative_eq_unique (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P)
    (V : Subgroup (MulAut P)) (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (unique : Subsingleton (MaximumElementaryAt 2 (MulAut P))) (equal : Nat.card V = Nat.card W)
    (hzero : finrank (ZMod 2) (H1 (relativeRepresentation W 2)) =
      finrank (ZMod 2) (relativeRepresentation W 2).ρ.invariants) :
    V = relativeGroup W 2 ∧ Nat.card (relativeGroup W 2) = Nat.card W := by
  classical
  letI := Fintype.ofFinite (P ⧸ W)
  let A := relativeRepresentation W 2
  have e := cocycleDimension A
  have z : finrank (ZMod 2) (cocycles₁ A) = finrank (ZMod 2) A :=
    Nat.add_right_cancel (e.trans (congrArg (finrank (ZMod 2) A + ·) hzero))
  have card : Nat.card (relativeGroup W 2) = Nat.card W := by
    rw [RankDropGeometry.card_cocycles_actor,RankDropGeometry.card_coefficient W hW.1,z]
  have hm : relativeGroup W 2 ∈ MaximumElementaryAt 2 (MulAut P) :=
    ⟨RankDropGeometry.elementary_relative _,fun D hD => (hV.2 _ hD).trans_eq (equal.trans card.symm)⟩
  exact ⟨congrArg Subtype.val (@Subsingleton.elim _ unique (⟨V,hV⟩ : MaximumElementaryAt _ _) ⟨_,hm⟩),card⟩

theorem cyclic_maximum_le_two (Q : Type*) [Group Q] [Finite Q] [IsCyclic Q] :
    maximumOrder 2 Q ≤ 2 := by
  obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := Q) 2
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := E)
  have hh : g^2=1 := Subtype.ext (hE.1.1 g g.property)
  rw [maximumOrder_eq hE,← hg]
  exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hh)

theorem cyclic_zero_defect_growth (hP : IsPGroup 2 P) (hA : IsPGroup 2 (MulAut P))
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P) [IsCyclic (P ⧸ W)]
    (hn : commutator P ≠ ⊥) (V : Subgroup (MulAut P)) [V.Normal]
    (hV : V ∈ MaximumElementaryAt 2 (MulAut P)) (hu : Subsingleton (MaximumElementaryAt 2 (MulAut P)))
    (eq : Nat.card V = Nat.card W)
    (hzero : finrank (ZMod 2) (H1 (relativeRepresentation W 2)) =
      finrank (ZMod 2) (relativeRepresentation W 2).ρ.invariants) :
    maximumOrder 2 (P ⧸ W) < maximumOrder 2 (MulAut P ⧸ V) := by
  obtain ⟨he,hF⟩ := relative_eq_unique W hW V hV hu eq hzero
  have hq := two_lt_quotient_card W hW.1 hn hF
  have hg := four_le_quotient_maximum hP hA W hW.1 hn hq V he
  exact (cyclic_maximum_le_two (P ⧸ W)).trans_lt ((by decide : 2 < 4).trans_le hg)

end MannPeriodic.TwoUniqueCyclic

namespace MannPeriodic.TwoUniqueProper
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction
variable {P : Type} [Group P] [Finite P]

theorem proper_relative_dimension_bound (hP : IsPGroup 2 P)
    (W X : Subgroup P) [W.Normal] [X.Normal] (hW : IsElementaryAt 2 W) (hx : X ≤ W)
    (m : ℕ) (hm : 2 ≤ m) (hcodim : finrank (ZMod 2) (relativeRepresentation X 2) + m =
      finrank (ZMod 2) (relativeRepresentation W 2))
    (hsmall : Nat.card (relativeGroup X 2) < Nat.card W) :
    finrank (ZMod 2) (relativeRepresentation W 2) ≤ Nat.card (P ⧸ W) + m := by
  classical
  let k := ZMod 2
  let A := relativeRepresentation W 2
  let R := relativeRepresentation X 2
  let D := W.map (QuotientGroup.mk' X)
  let T := restrictRep D.subtype R
  letI := Fintype.ofFinite (P ⧸ X)
  letI : FiniteDimensional k T := inferInstanceAs (FiniteDimensional k R)
  have hD : IsElementaryAt 2 D := elementary_map _ hW
  letI : CommGroup D := {(inferInstance : Group D) with
    mul_comm x y := Subtype.ext (hD.2 x.val x.property y.val y.property) }
  letI : Module k (Additive D) := AddCommGroup.zmodModule (fun w =>
    show w.toMul^2=1 from Subtype.ext (hD.1 _ w.toMul.property))
  have hXe : IsElementaryAt 2 X :=
    ⟨fun y hy => hW.1 _ (hx hy),fun y hy z hz => hW.2 _ (hx hy) _ (hx hz)⟩
  have hcard := RelativeRestriction.card_quotient_image_mul_inf X W
  rw [inf_eq_right.mpr hx,RankDropGeometry.card_coefficient W hW,RankDropGeometry.card_coefficient X hXe,
    ← hcodim,pow_add,Nat.mul_comm (2^finrank (ZMod 2) (relativeRepresentation X 2))] at hcard
  have hDcard : Nat.card D = 2^m := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hcard
  have dimD : finrank k (Additive D) = m := by
    apply Nat.pow_right_injective (by decide : 1<2)
    have e := Module.natCard_eq_pow_finrank (K := k) (V := Additive D)
    rw [show Nat.card k=2 from Nat.card_zmod 2] at e
    exact e.symm.trans hDcard
  have idx : D.index = Nat.card (P ⧸ W) := by
    rw [← Subgroup.index_eq_card]
    exact Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective X) (by rwa [QuotientGroup.ker_mk'])
  have fixed : T.ρ.invariants = ⊤ := by
    apply top_unique
    intro v _ g
    obtain ⟨x,hx',he⟩ := g.property
    change R.ρ g.val v=v
    rw [← he]
    apply Subtype.ext
    change x*v.toMul.val*x⁻¹=v.toMul.val
    rw [hW.2 x hx' _ (hx v.toMul.property.1),mul_assoc,mul_inv_cancel,mul_one]
  have dimfix : finrank k T.ρ.invariants = finrank k R := by rw [fixed,finrank_top]
  let idhom : D →* Multiplicative (Additive D) := MonoidHom.id _
  have low := elementaryQuotient_cohomology_lower_bound T idhom (fun x => ⟨x,rfl⟩)
  rw [dimD,dimfix] at low
  have up := subgroupRestrictionInequality (hP.to_quotient X) D R
  change finrank k (H1 T) + D.index * finrank k R.ρ.invariants ≤
    finrank k T.ρ.invariants + D.index * finrank k (H1 R) at up
  rw [idx,dimfix] at up
  rw [RankDropGeometry.card_cocycles_actor,RankDropGeometry.card_coefficient W hW] at hsmall
  have hsm : finrank k (cocycles₁ R) < finrank k A := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hsmall
  have hz := cocycleDimension R
  change finrank k (cocycles₁ R) + finrank k R.ρ.invariants = finrank k R + finrank k (H1 R) at hz
  change finrank k R + m = finrank k A at hcodim
  let q := Nat.card (P ⧸ W)
  change finrank k (H1 T) + q * finrank k R.ρ.invariants ≤ finrank k R + q * finrank k (H1 R) at up
  have hH : finrank k (H1 R) ≤ finrank k R.ρ.invariants + (m-1) := by omega
  have hh := Nat.mul_le_mul_left q hH
  rw [Nat.mul_add] at hh
  have bound : m * finrank k R ≤ finrank k R + q*(m-1) := by
    change m * finrank k R + finrank k R ≤ finrank k R + finrank k (H1 T) at low
    omega
  have eqm : m = (m-1)+1 := by omega
  conv_lhs at bound => rw [eqm,Nat.add_mul,one_mul]
  rw [Nat.add_comm (finrank k R) _,Nat.add_le_add_iff_right, Nat.mul_comm q] at bound
  have qr := Nat.le_of_mul_le_mul_left bound (show 0 < m-1 by omega)
  change finrank k A ≤ q+m
  omega

omit [Finite P] in

theorem proper_relative_order (X : Subgroup P) [X.Normal]
    (V : Subgroup (MulAut P)) (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (hu : Subsingleton (MaximumElementaryAt 2 (MulAut P))) (hne : relativeGroup X 2 ≠ V) :
    Nat.card (relativeGroup X 2) < Nat.card V := by
  have h := hV.2 _ (RankDropGeometry.elementary_relative X)
  exact lt_of_le_of_ne h fun eq => hne (congrArg Subtype.val (@Subsingleton.elim _ hu
    (⟨relativeGroup X 2,RankDropGeometry.elementary_relative X,fun E hE => (hV.2 E hE).trans_eq eq.symm⟩ :
      MaximumElementaryAt _ _) ⟨V,hV⟩))

theorem two_trivial_quotient (hP : IsPGroup 2 P) (W : Subgroup P) [W.Normal]
    (hW : IsElementaryAt 2 W)
    (hlarge : Nat.card (P ⧸ W) < finrank (ZMod 2) (relativeRepresentation W 2)) :
    ∃ (X : Subgroup P) (_ : X.Normal), X ≤ W ∧
      finrank (ZMod 2) (relativeRepresentation X 2) + 2 = finrank (ZMod 2) (relativeRepresentation W 2) ∧
      W.map MulAut.conj ≤ relativeGroup X 2 := by
  classical
  let k := ZMod 2
  let Q := P ⧸ W
  let A := relativeRepresentation W 2
  let C := elementaryCenter W 2
  let I := LocalCocycles.augmentationSubmodule A
  have hCW : C = W := le_antisymm (elementaryCenter_le W 2)
    (fun x hx => ⟨hx,fun y hy => hW.2 _ hx _ hy,hW.1 _ hx⟩)
  let T := Rep.trivial k Q (A ⧸ I)
  letI : FiniteDimensional k T := inferInstanceAs (FiniteDimensional k (A ⧸ I))
  obtain ⟨B,f,hf,hB,hBdim⟩ := ElementaryQuotients.exists_equivariant_quotient (hP.to_quotient W) T 2
    (SquareZeroKernel.two_le_coinvariants (hP.to_quotient W) A hlarge)
  letI : FiniteDimensional k B := hB
  let t : A →ₗ[k] B := f.hom.toLinearMap.comp I.mkQ
  have hsur : Function.Surjective t := hf.comp I.mkQ_surjective
  have hinv (g : Q) (v : A) : t (A.ρ g v) = t v :=
    congrArg f.hom ((Submodule.Quotient.eq I).mpr (LocalCocycles.displacement_mem A g v))
  let ψ : C →* Multiplicative B := t.toAddMonoidHom.toMultiplicative
  have hs : Function.Surjective ψ := fun v => hsur v.toAdd
  let X := ψ.ker.map C.subtype
  have hXC : X ≤ C := fun _ ⟨a,_,he⟩ => he ▸ a.2
  have hXW := hXC.trans hCW.le
  letI : X.Normal := ⟨by
    rintro _ ⟨v,hv,rfl⟩ g
    exact ⟨MulAut.conjNormal g v, (hinv (QuotientGroup.mk' W g) (Additive.ofMul v)).trans hv,rfl⟩⟩
  have hXe : IsElementaryAt 2 X :=
    ⟨fun x hx => hW.1 _ (hXW hx),fun x hx y hy => hW.2 _ (hXW hx) _ (hXW hy)⟩
  let D := C.map (QuotientGroup.mk' X)
  let e : D ≃* Multiplicative B := ElementaryQuotients.ambientImageEquiv ψ hs
  have hD : Nat.card D = 2^2 := (Nat.card_congr e.toEquiv).trans (by
    change Nat.card B=2^2
    rw [Module.natCard_eq_pow_finrank (K := k),show Nat.card k=2 from Nat.card_zmod 2,hBdim])
  have m := RelativeRestriction.card_quotient_image_mul_inf X C
  rw [inf_eq_right.mpr hXC,← show 2^2 = Nat.card D from hD.symm,
    RankDropGeometry.card_coefficient X hXe,hCW,RankDropGeometry.card_coefficient W hW,← pow_add] at m
  refine ⟨X,inferInstance,hXW,?_,?_⟩
  · rw [Nat.add_comm _ 2]
    exact Nat.pow_right_injective (by decide : 1<2) m
  · rintro _ ⟨w,hw,rfl⟩
    apply (mem_relativeGroup_iff X 2 _).mpr
    constructor
    · intro x hx
      change w*x*w⁻¹=x
      rw [hW.2 _ hw _ (hXW hx),mul_assoc,mul_inv_cancel,mul_one]
    · intro g
      let a : C := ⟨w,hCW ▸ hw⟩
      let b : C := MulAut.conjNormal g a
      have hb : ψ b=ψ a := hinv (QuotientGroup.mk' W g) (Additive.ofMul a)
      have hz : (MulAut.conj w) g * g⁻¹ ∈ X := by
        refine ⟨a*b⁻¹,?_,?_⟩
        · change ψ (a*b⁻¹)=1
          rw [map_mul,map_inv,hb,mul_inv_cancel]
        · change w*(g*w*g⁻¹)⁻¹ = (w*g*w⁻¹)*g⁻¹
          group
      exact ⟨hz,fun y hy => hW.2 _ (hXW hz) _ (hXW hy),hW.1 _ (hXW hz)⟩

theorem large_inner_transport (hP : IsPGroup 2 P) (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    (V : Subgroup (MulAut P)) (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (hu : Subsingleton (MaximumElementaryAt 2 (MulAut P))) (equal : Nat.card V = Nat.card W)
    (hlarge : Nat.card (P ⧸ W)+2 < finrank (ZMod 2) (relativeRepresentation W 2)) :
    W.map MulAut.conj ≤ V := by
  obtain ⟨X,hX,hXW,hXdim,hinner⟩ := two_trivial_quotient hP W hW (by omega)
  letI : X.Normal := hX
  by_cases he : relativeGroup X 2=V
  · exact he ▸ hinner
  · have lt := (proper_relative_order X V hV hu he).trans_eq equal
    exact False.elim ((not_le_of_gt hlarge) (proper_relative_dimension_bound hP W X hW hXW 2 (by decide) hXdim lt))

end MannPeriodic.TwoUniqueProper

namespace MannPeriodic.TwoUniqueTransport
open Subgroup Module groupCohomology MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction MannOdd.StrictTransport
variable {P : Type} [Group P] [Finite P]

theorem outside_inner_transport (hP : IsPGroup 2 P)
    (hs : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (W : Subgroup P) (hW : W ∈ MaximumElementaryAt 2 P) (hout : ¬ W ≤ frattini P)
    (V : Subgroup (MulAut P)) (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (hu : Subsingleton (MaximumElementaryAt 2 (MulAut P))) :
    W.map MulAut.conj ≤ V ∧ ∀ a ∈ V, ∀ w ∈ W, a w*w⁻¹ ∈ center P := by
  obtain ⟨D,_,hd,hc,hf,hcard,_⟩ := MannPeriodic.LineDetection.exists_detecting_shears_of_socle_le hP hs cap W hW hout
  have mst := MannPeriodic.LineDetection.maximum_product_of_disjoint cap D hd hc hcard W hW
    (MannOdd.LineDetection.detects_inner_intersection D W hW.1 hf)
  have eq : V = D ⊔ W.map MulAut.conj := congrArg Subtype.val
    (@Subsingleton.elim _ hu (⟨V,hV⟩ : MaximumElementaryAt 2 (MulAut P)) ⟨_,mst⟩)
  rw [eq]
  refine ⟨le_sup_right,?_⟩
  have comm : ∀ a ∈ D, ∀ b ∈ W.map MulAut.conj, Commute a b := by
    rintro a ha _ ⟨x,_,rfl⟩
    exact commutes_conj_of_central_displacement a (hc a ha) x
  intro a ha w hw
  rw [← SetLike.mem_coe,coe_sup_of_commuting D _ comm] at ha
  obtain ⟨d,hd',_,⟨x,hx,rfl⟩,rfl⟩ := ha
  change d (x*w*x⁻¹)*w⁻¹ ∈ center P
  rw [hW.1.2 _ hx _ hw,mul_assoc,mul_inv_cancel,mul_one]
  exact hc d hd' w

theorem frattini_positive_large (hP : IsPGroup 2 P) (hn : commutator P ≠ ⊥)
    (cap : RankCap 2 P) (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P)
    (hΦ : W ≤ frattini P) (hne : W ≠ ⊥)
    (hd : finrank (ZMod 2) (H1 (relativeRepresentation W 2)) <
      finrank (ZMod 2) (relativeRepresentation W 2).ρ.invariants) :
    Nat.card (P ⧸ W)+2 < finrank (ZMod 2) (relativeRepresentation W 2) := by
  classical
  by_contra! ht
  let Q := P ⧸ W
  letI := Fintype.ofFinite Q
  let k := ZMod 2
  let A := relativeRepresentation W 2
  have hnc : ¬ IsCyclic Q := by
    intro h
    letI := Thompson.cyclic_of_frattini_quotient W hΦ h
    letI := IsCyclic.commGroup (α := P)
    exact hn (commutator_eq_bot_iff_le_centralizer.mpr fun x _ =>
      mem_centralizer_iff.mpr fun y _ => mul_comm y x)
  obtain ⟨δ,hh,_⟩ := Copresentation.small_module_fixed_rank (hP.to_quotient W) hnc A hd ht
  have hpos := FrattiniCofree.positive_H1 hP W hW.1 hΦ hne
  have hlow := CokernelBounds.first_cohomology_lower (hP.to_quotient W) A hd.le
  rw [δ,Nat.mul_one] at hlow
  change 0 < finrank k (H1 A) at hpos
  change finrank k (H1 A) ≤ 1 at hh
  change finrank k A.ρ.invariants - finrank k (H1 A) = 1 at δ
  have h1 : finrank k (H1 A) = 1 := by omega
  have hu : finrank k A.ρ.invariants = 2 := by omega
  change finrank k A ≤ Nat.card Q+2 at ht
  change Nat.card Q + finrank k (H1 A) ≤ finrank k A at hlow
  have hcases : finrank k A = Nat.card Q+1 ∨ finrank k A = Nat.card Q+2 := by omega
  have pos : 0 < Nat.card W := Nat.card_pos
  obtain h | h := hcases
  · obtain ⟨E,hE,hlen⟩ := TwoExceptionalGrowth.q_add_one_relative_growth hP W hW.1 hnc hu h1 h
    have hcap := cap W hW E hE
    omega
  · obtain ⟨S⟩ := TwoIndexTwoPresentation.exists_second_presentation (hP.to_quotient W) A hu h1 h
    obtain ⟨c,hc,hlen⟩ := TwoNormalSecondCase.secondPresentation_strict hP W hW.1 hnc S
    let K := TwoNormalLifts.fixedKernel W c
    letI : K.Normal := TwoNormalLifts.fixedKernel_normal W c hc
    change 2 * Nat.card W ≤ Nat.card (relativeGroup K 2) at hlen
    have hcap := cap W hW (relativeGroup K 2) (RankDropGeometry.elementary_relative K)
    omega

theorem inner_image_le_unique (hP : IsPGroup 2 P) (hN : commutator P ≠ ⊥)
    (hs : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (W : Subgroup P) [W.Normal]
    (hW : W ∈ MaximumElementaryAt 2 P) (V : Subgroup (MulAut P)) (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (hu : Subsingleton (MaximumElementaryAt 2 (MulAut P))) (equal : Nat.card V = Nat.card W) :
    W.map MulAut.conj ≤ V := by
  classical
  have cap : RankCap 2 P := rankCap_iff.mpr (by rw [maximumOrder_eq hV,maximumOrder_eq hW,equal])
  by_cases hout : W ≤ frattini P
  · by_cases hne : W=⊥
    · simp [hne]
    let A := relativeRepresentation W 2
    letI := Fintype.ofFinite (P ⧸ W)
    have hz := cocycleDimension A
    have size := cap W hW _ (RankDropGeometry.elementary_relative W)
    rw [RankDropGeometry.card_cocycles_actor,RankDropGeometry.card_coefficient W hW.1] at size
    have less : finrank (ZMod 2) (cocycles₁ A) ≤ finrank (ZMod 2) A :=
      (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size
    have le : finrank (ZMod 2) (H1 A) ≤ finrank (ZMod 2) A.ρ.invariants := by omega
    obtain hd | he := lt_or_eq_of_le le
    · exact TwoUniqueProper.large_inner_transport hP W hW.1 V hV hu equal
        (frattini_positive_large hP hN cap W hW hout hne hd)
    · rw [(TwoUniqueCyclic.relative_eq_unique W hW V hV hu equal he).1]
      exact UniqueMaximum.inner_le_relative_of_elementary W hW.1
  · exact (outside_inner_transport hP hs cap W hW hout V hV hu).1

end MannPeriodic.TwoUniqueTransport

namespace MannPeriodic.TwoUniqueIndexTwo
open Subgroup Module MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.StrictTransport PeriodicAutomorphismSequences.Elementary
variable {P : Type} [Group P] [Finite P]

omit [Finite P] in

theorem squares_in_socle (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    (hidx : W.index=2) (g : P) : g^2 ∈ elementaryCenter (⊤ : Subgroup P) 2 := by
  have hcard : Nat.card (P ⧸ W) = 2 := hidx
  have hw : g^2 ∈ W := (QuotientGroup.eq_one_iff _).mp (by
    change (QuotientGroup.mk' W) (g^2) = 1
    rw [map_pow,← hcard,pow_card_eq_one'])
  refine ⟨mem_top _,?_,hW.1 _ hw⟩
  intro x _
  by_cases hg : g ∈ W
  · rw [hW.1 g hg]
    exact Commute.one_left _
  by_cases hx : x ∈ W
  · exact hW.2 _ hw _ hx
  have hmem : x*g⁻¹ ∈ W := (Subgroup.mul_mem_iff_of_index_two hidx).mpr
    ⟨fun h => (hx h).elim,fun h => (hg (W.inv_mem_iff.mp h)).elim⟩
  have hc := (show Commute (g^2) (x*g⁻¹) from hW.2 _ hw _ hmem).mul_right
    ((Commute.refl g).pow_left 2)
  simpa using! hc

theorem frattini_eq_socle (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    (hidx : W.index=2) (hs : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) :
    frattini P = elementaryCenter (⊤ : Subgroup P) 2 := by
  let U := elementaryCenter (⊤ : Subgroup P) 2
  let Q := P ⧸ U
  have sq (x : Q) : x^2=1 := by
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective U x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (squares_in_socle W hW hidx y)
  have hi (x : Q) : x⁻¹=x := inv_eq_of_mul_eq_one_right ((pow_two x).symm.trans (sq x))
  have comm (x y : Q) : x*y=y*x := (hi (x*y)).symm.trans
    ((mul_inv_rev x y).trans (congrArg₂ (· * ·) (hi y) (hi x)))
  letI : CommGroup Q := {(inferInstance : Group Q) with mul_comm := comm }
  letI : Module (ZMod 2) (Additive Q) := AddCommGroup.zmodModule (fun x => sq x.toMul)
  have e := frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective U)
  rw [elementary_frattini_eq_bot (p := 2) Q,MonoidHom.comap_bot,QuotientGroup.ker_mk'] at e
  exact le_antisymm e hs

omit [Finite P] in

private theorem outside_involution (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    (hidx : W.index=2) (hn : commutator P ≠ ⊥)
    (hU : Nat.card (elementaryCenter (⊤ : Subgroup P) 2)=2) : ∃ x : P, x∉W ∧ x^2=1 := by
  classical
  let U := elementaryCenter (⊤ : Subgroup P) 2
  have ncomm : ¬ (∀ x y : P, x*y=y*x) := fun h => hn
    (commutator_eq_bot_iff_le_centralizer.mpr fun x _ => mem_centralizer_iff.mpr fun y _ => h y x)
  have hnW : ¬ W ≤ center P := by
    letI : IsCyclic (P ⧸ W) := isCyclic_of_prime_card (show Nat.card (P ⧸ W)=2 from hidx)
    intro h
    letI := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' W) (by rwa [QuotientGroup.ker_mk'])
    exact ncomm (fun x y => mul_comm x y)
  obtain ⟨w,hw,hout⟩ := not_le_iff_exists_mem_notMem.mp hnW
  rw [mem_center_iff] at hout
  push Not at hout
  obtain ⟨x,hx⟩ := hout
  have hxW : x∉W := fun h => hx (hW.2 x h w hw)
  by_cases hxx : x^2=1
  · exact ⟨x,hxW,hxx⟩
  refine ⟨w*x,fun h => hxW ((W.mul_mem_cancel_left hw).mp h),?_⟩
  let u : U := ⟨x^2,squares_in_socle W hW hidx x⟩
  let v : U := ⟨(w*x)^2,squares_in_socle W hW hidx (w*x)⟩
  have huv : v ≠ u := by
    intro h
    have e := congrArg Subtype.val h
    change (w*x)^2 = x^2 at e
    rw [pow_two,pow_two,← mul_assoc] at e
    have ee := mul_right_cancel e
    have hw2 : w*w=1 := (pow_two w).symm.trans (hW.1 w hw)
    have h' := congrArg (fun y => w*y) ee
    apply hx
    simpa only [← mul_assoc,hw2,one_mul] using! h'
  have hu1 : u ≠ 1 := fun h => hxx (congrArg Subtype.val h)
  obtain ⟨_,_,one⟩ := (Nat.card_eq_two_iff' (1:U)).mp hU
  exact congrArg Subtype.val (show v=1 from by_contra fun hv => huv ((one _ hv).trans (one _ hu1).symm))

theorem multiple_of_index_two (hP : IsPGroup 2 P) (hn : commutator P ≠ ⊥)
    (hs : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P) (hidx : W.index = 2) :
    ¬ Subsingleton (MaximumElementaryAt 2 P) := by
  classical
  let U := elementaryCenter (⊤ : Subgroup P) 2
  let k := ZMod 2
  let A := modPAbelianization 2 P
  have hUW : U ≤ W := elementaryCenter_le_maximum hW le_top
  have hneq : U ≠ W := by
    intro e
    letI : IsCyclic (P ⧸ W) := isCyclic_of_prime_card (show Nat.card (P ⧸ W)=2 from hidx)
    have hcen : W ≤ center P := e ▸ fun _ hz => mem_center_iff.mpr fun x => (hz.2.1 x (mem_top x)).symm
    letI := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' W) (by rwa [QuotientGroup.ker_mk'])
    exact hn (commutator_eq_bot_iff_le_centralizer.mpr fun x _ => mem_centralizer_iff.mpr fun y _ => mul_comm y x)
  have hΦ := frattini_eq_socle W hW.1 hidx hs
  have him := FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hs cap W hW
  have hUWcard := RelativeRestriction.card_quotient_image_mul_inf (frattini P) W
  have hWU : W ⊓ frattini P = U := by rw [hΦ,inf_eq_right.mpr hUW]
  rw [hWU] at hUWcard
  obtain hcard | hcard := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp him
  · rw [hcard,one_mul] at hUWcard
    exact (hneq (eq_of_le_of_card_ge hUW hUWcard.ge)).elim
  rw [hcard] at hUWcard
  have hPcard := Subgroup.card_eq_card_quotient_mul_card_subgroup W
  change Nat.card P = W.index * Nat.card W at hPcard
  rw [hidx,← hUWcard] at hPcard
  have hu := Subgroup.card_eq_card_quotient_mul_card_subgroup U
  have hQ : Nat.card (P ⧸ U)=4 := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := U)) (by
    rw [← hu,hPcard]; omega)
  have head : Nat.card A = 4 := by
    rw [← Nat.card_congr (frattiniQuotientEquiv hP).toEquiv,hΦ]
    exact hQ
  have dim : finrank k (Additive A) = 2 := by
    apply Nat.pow_right_injective (by decide : 1<2)
    have h := Module.natCard_eq_pow_finrank (K := k) (V := Additive A)
    rw [show Nat.card k = 2 from Nat.card_zmod 2] at h
    exact h.symm.trans head
  have low := DirectFactors.central_shear_order_le_kernel hP hs
  rw [dim] at low
  let K := TwoRankGeometry.headSocleKernel 2 P
  obtain ⟨F,hF⟩ := Thompson.maximum_nonempty (G := K) 2
  have bound := cap W hW (F.map K.subtype) (elementary_map _ hF.1)
  rw [maximumOrder_eq hF] at low
  have eql : Nat.card F = Nat.card (F.map K.subtype) :=
    Nat.card_congr (Subgroup.equivMapOfInjective F K.subtype K.subtype_injective).toEquiv
  have usq : Nat.card U * Nat.card U ≤ 2*Nat.card U := by
    rw [← pow_two,hUWcard]
    exact (low.trans_eq eql).trans bound
  have u2 : Nat.card U ≤ 2 := Nat.le_of_mul_le_mul_right usq Nat.card_pos
  obtain ⟨z,_,hz,ho⟩ := UniqueMaximum.exists_central_prime_order 2 hP (commutator P) hn
  have lowU : 2 ≤ Nat.card U := ((Nat.card_zpowers z).trans ho).symm.le.trans
    (card_le_of_le (zpowers_le.mpr (show z ∈ U from
      ⟨mem_top _,fun x _ => (mem_center_iff.mp hz x).symm,ho ▸ pow_orderOf_eq_one z⟩)))
  have exactU := le_antisymm u2 lowU
  obtain ⟨s,hsW,hs2⟩ := outside_involution W hW.1 hidx hn exactU
  obtain ⟨hL,hlen⟩ := DirectFactors.double_involution_subgroup U
    ⟨fun x hx => hx.2.2,fun x hx y _ => (hx.2.1 y (mem_top _)).eq⟩ s hs2
    (fun x hx => (hx.2.1 _ (mem_top _)).symm) (fun h => hsW (hUW h))
  have hm : U ⊔ zpowers s ∈ MaximumElementaryAt 2 P := ⟨hL,fun T hT =>
    (hW.2 T hT).trans (hUWcard ▸ hlen)⟩
  intro unique
  have eq : U⊔zpowers s=W := congrArg Subtype.val (@Subsingleton.elim _ unique (⟨_,hm⟩ : MaximumElementaryAt _ _) ⟨W,hW⟩)
  exact hsW (eq ▸ (mem_sup_right (mem_zpowers s) : s∈U⊔zpowers s))

end MannPeriodic.TwoUniqueIndexTwo

namespace MannPeriodic.TwoUniqueCyclicAll
open Subgroup Module groupCohomology MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction MannOdd.StrictTransport
variable {P : Type} [Group P] [Finite P]

private theorem outside_quotient_fixed (hP : IsPGroup 2 P)
    (hs : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P) (hout : ¬ W ≤ frattini P)
    (V : Subgroup (MulAut P)) (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (hu : Subsingleton (MaximumElementaryAt 2 (MulAut P))) :
    ∀ a∈V, ∀ z:P, QuotientGroup.mk' W (a z) = QuotientGroup.mk' W z := by
  let π := QuotientGroup.mk' W
  obtain ⟨D,hD,hd,hc,hf,hcard,_⟩ := MannPeriodic.LineDetection.exists_detecting_shears_of_socle_le hP hs cap W hW hout
  have mst := MannPeriodic.LineDetection.maximum_product_of_disjoint cap D hd hc hcard W hW
    (MannOdd.LineDetection.detects_inner_intersection D W hW.1 hf)
  have eq : V = D ⊔ W.map MulAut.conj := congrArg Subtype.val
    (@Subsingleton.elim _ hu (⟨V,hV⟩ : MaximumElementaryAt 2 (MulAut P)) ⟨_,mst⟩)
  have comm : ∀ a ∈ D, ∀ b ∈ W.map MulAut.conj, Commute a b := by
    rintro a ha _ ⟨x,_,rfl⟩
    exact commutes_conj_of_central_displacement a (hc a ha) x
  intro a ha z
  rw [eq,← SetLike.mem_coe,coe_sup_of_commuting D _ comm] at ha
  obtain ⟨d,hd',_,⟨x,hx,rfl⟩,rfl⟩ := ha
  obtain ⟨f,rfl⟩ := hD hd'
  let y := x*z*x⁻¹
  let u := f (QuotientGroup.mk' (frattini P) y)
  have hU : π u.val = 1 := (QuotientGroup.eq_one_iff _).mpr
    (elementaryCenter_le_maximum hW le_top u.property)
  change π (u.val*y) = π z
  rw [map_mul,hU,one_mul]
  change π (x*z*x⁻¹) = π z
  rw [map_mul,map_mul,map_inv,show π x=1 from (QuotientGroup.eq_one_iff _).mpr hx,one_mul,inv_one,mul_one]

theorem vanishing_inner_forces_zero_defect (hP : IsPGroup 2 P)
    (W : Subgroup P) [W.Normal] [IsCyclic (P ⧸ W)] (hcard : 2 < Nat.card (P ⧸ W))
    (V : Subgroup (MulAut P)) [V.Normal] (hV : IsElementaryAt 2 V)
    (hI : (OuterQuotient.innerAut P).map (QuotientGroup.mk' V) = ⊥) :
    finrank (ZMod 2) (H1 (relativeRepresentation W 2)) =
      finrank (ZMod 2) (relativeRepresentation W 2).ρ.invariants := by
  let Q := P ⧸ W
  let A := relativeRepresentation W 2
  obtain ⟨g,hgen⟩ := IsCyclic.exists_generator (α := Q)
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective W g
  have m : QuotientGroup.mk' V (MulAut.conj x) ∈ (OuterQuotient.innerAut P).map (QuotientGroup.mk' V) :=
    ⟨_,⟨x,rfl⟩,rfl⟩
  have v : MulAut.conj x ∈ V := (QuotientGroup.eq_one_iff _).mp
    (hI ▸ m : QuotientGroup.mk' V (MulAut.conj x) ∈ ⊥)
  have sq : (A.ρ g)^2=1 := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    rw [← hx]
    exact DFunLike.congr_fun (hV.1 _ v) w.toMul.val
  obtain ⟨n,hg⟩ := (hP.to_quotient W).exists_card_eq
  have ord : orderOf g = 2^n := (orderOf_eq_card_of_forall_mem_zpowers hgen).trans hg
  have hy := CyclicOuterNorm.displacement_nilpotent 2 (A.ρ g) 1 (by simpa only [pow_one] using! sq)
  have nil : (A.ρ g - 1)^(2^n - 1) = 0 :=
    pow_eq_zero_of_le (by rw [pow_one]; omega : 2^1 ≤ 2^n - 1) hy
  have hz := congrArg (Polynomial.aeval (A.ρ g)) (CyclicOuterNorm.cyclic_geom_polynomial 2 n)
  have nr : cyclicNorm A g = 0 := (show cyclicNorm A g = (A.ρ g-1)^(2^n-1) by
    simpa only [cyclicNorm,normSum,ord,map_sum,map_pow,Polynomial.aeval_X,map_sub,map_one] using! hz).trans nil
  have h := cyclicNorm_rank A g hgen
  rwa [nr,LinearMap.range_zero,finrank_bot,zero_add] at h

theorem cyclic_unique_growth (hP : IsPGroup 2 P) (hA : IsPGroup 2 (MulAut P))
    (hn : commutator P ≠ ⊥) (hs : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P)
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt 2 P) [IsCyclic (P ⧸ W)]
    (huW : Subsingleton (MaximumElementaryAt 2 P))
    (V : Subgroup (MulAut P)) [V.Normal] (hV : V ∈ MaximumElementaryAt 2 (MulAut P))
    (huV : Subsingleton (MaximumElementaryAt 2 (MulAut P))) (equal : Nat.card V = Nat.card W) :
    maximumOrder 2 (P ⧸ W) < maximumOrder 2 (MulAut P ⧸ V) := by
  classical
  let Q := P ⧸ W
  have cap : RankCap 2 P := rankCap_iff.mpr (by rw [maximumOrder_eq hV,maximumOrder_eq hW,equal])
  have ns : ¬ W ≤ frattini P := by
    intro h
    letI := Thompson.cyclic_of_frattini_quotient W h (inferInstance : IsCyclic Q)
    letI := IsCyclic.commGroup (α := P)
    exact hn (commutator_eq_bot_iff_le_centralizer.mpr fun x _ => mem_centralizer_iff.mpr fun y _ => mul_comm y x)
  have one : Nat.card Q ≠ 1 := by
    intro h
    have ht : W = ⊤ := index_eq_one.mp h
    have ha (x y : P) : x*y=y*x := hW.1.2 _ (ht ▸ mem_top x) _ (ht ▸ mem_top y)
    exact hn (commutator_eq_bot_iff_le_centralizer.mpr fun x _ => mem_centralizer_iff.mpr fun y _ => ha y x)
  have two : Nat.card Q ≠ 2 := fun h => TwoUniqueIndexTwo.multiple_of_index_two hP hn hs cap W hW h huW
  have pos : 0 < Nat.card Q := Nat.card_pos
  have card : 2 < Nat.card Q := by omega
  by_cases hI : (OuterQuotient.innerAut P).map (QuotientGroup.mk' V) = ⊥
  · have hd := vanishing_inner_forces_zero_defect hP W card V hV.1 hI
    exact TwoUniqueCyclic.cyclic_zero_defect_growth hP hA W hW hn V hV huV equal hd
  · have four := TwoUniqueCyclic.four_le_actor_quotient hP hA W hW.1 card V
      (outside_quotient_fixed hP hs cap W hW ns V hV huV) hI
    exact (TwoUniqueCyclic.cyclic_maximum_le_two Q).trans_lt ((by decide : 2<4).trans_le four)

end MannPeriodic.TwoUniqueCyclicAll

namespace MannPeriodic.TwoUniqueCircuit
open Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles

theorem maximumOrder_mono_of_injective {p : ℕ} {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H) (hf : Function.Injective f) : maximumOrder p G ≤ maximumOrder p H := by
  obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := G) p
  rw [maximumOrder_eq hE,Nat.card_congr (Subgroup.equivMapOfInjective E f hf).toEquiv]
  exact elementary_card_le (elementary_map f hE.1)

theorem unique_congr {p : ℕ} {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) (hu : Subsingleton (MaximumElementaryAt p G)) : Subsingleton (MaximumElementaryAt p H) := by
  refine ⟨fun ⟨E,hE⟩ ⟨F,hF⟩ => Subtype.ext ?_⟩
  have he := congrArg Subtype.val
    (hu.elim (⟨_,maximum_map e.symm hE⟩ : MaximumElementaryAt p G) ⟨_,maximum_map e.symm hF⟩)
  have idcomp : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id _ := MonoidHom.ext e.apply_symm_apply
  simpa only [Subgroup.map_map,idcomp,Subgroup.map_id] using! congrArg (fun K : Subgroup G => K.map e.toMonoidHom) he

end MannPeriodic.TwoUniqueCircuit
namespace MannPeriodic.Cycle
open Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles TwoUniqueCircuit
variable {ι : Type*} (C : Cycle.{_,0} ι)

theorem unique_inner_quotient_step {i : ι} (hi : IsPGroup 2 (C.Phase i)) (hni : Nontrivial (C.Phase i))
    (W : ∀ j, Subgroup (C.Phase j)) [∀ j, (W j).Normal] (hw : ∀ j, W j ∈ MaximumElementaryAt 2 (C.Phase j))
    (hu : ∀ j, Subsingleton (MaximumElementaryAt 2 (C.Phase j))) (j : ι) :
    W (C.prev j) ≤ (W j).comap (C.edge j) ∧
      (IsCyclic (C.Phase (C.prev j) ⧸ W (C.prev j)) →
        maximumOrder 2 (C.Phase (C.prev j) ⧸ W (C.prev j)) < maximumOrder 2 (C.Phase j ⧸ W j)) := by
  let a := C.prev j
  let P := C.Phase a
  let e := C.mark j
  let V := (W j).map e.toMonoidHom
  letI : V.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have hV := maximum_map e (hw j)
  have uniq := unique_congr e (hu j)
  obtain ⟨ord,soc⟩ := C.two_socle_and_ranks hi hni
  have hG := C.all_nonabelian_two_groups hi hni
  have hcard : Nat.card V = Nat.card (W a) :=
    (Nat.card_congr (e.subgroupMap (W j)).toEquiv).symm.trans
      ((maximumOrder_eq (hw j)).symm.trans ((ord j a).trans (maximumOrder_eq (hw a))))
  have ht := TwoUniqueTransport.inner_image_le_unique (hG a).1 (hG a).2 (soc a)
    (W a) (hw a) V hV uniq hcard
  constructor
  · intro x hx
    have h := ht (Subgroup.mem_map_of_mem MulAut.conj hx)
    exact (Subgroup.map_equiv_eq_comap_symm' e (W j) ▸ h : MulAut.conj x ∈ (W j).comap e.symm.toMonoidHom)
  · intro cyc
    letI : IsCyclic (P ⧸ W a) := cyc
    have h := TwoUniqueCyclicAll.cyclic_unique_growth (hG a).1 ((hG j).1.of_equiv e) (hG a).2
      (soc a) (W a) (hw a) (hu a) V hV uniq hcard
    exact h.trans_eq (maximumOrder_congr (p := 2) (QuotientGroup.congr (W j) V e rfl)).symm

theorem exists_noncyclic_singular_edge [Finite ι] {i : ι}
    (hi : IsPGroup 2 (C.Phase i)) (hni : Nontrivial (C.Phase i))
    (W : ∀ j, Subgroup (C.Phase j)) [∀ j, (W j).Normal] (hw : ∀ j, W j ∈ MaximumElementaryAt 2 (C.Phase j))
    (hu : ∀ j, Subsingleton (MaximumElementaryAt 2 (C.Phase j))) :
    ∃ j, ¬ IsCyclic (C.Phase (C.prev j) ⧸ W (C.prev j)) ∧
      W (C.prev j) < (W j).comap (C.edge j) ∧
      maximumOrder 2 (C.Phase j ⧸ W j) ≤ maximumOrder 2 (C.Phase (C.prev j) ⧸ W (C.prev j)) := by
  classical
  by_contra hbad
  let Q (j : ι) := C.Phase j ⧸ W j
  let r (j : ι) := maximumOrder 2 (Q j)
  have step := C.unique_inner_quotient_step hi hni W hw hu
  have dich (j : ι) : W (C.prev j) = (W j).comap (C.edge j) ∨ r (C.prev j)<r j := by
    by_cases eq : W (C.prev j) = (W j).comap (C.edge j)
    · exact Or.inl eq
    right
    by_contra! h
    by_cases cy : IsCyclic (Q (C.prev j))
    · exact (not_lt_of_ge h) ((step j).2 cy)
    exact hbad ⟨j,cy,lt_of_le_of_ne (step j).1 eq,h⟩
  have mono (j : ι) : r (C.prev j) ≤ r j := by
    obtain eq | strict := dich j
    · let f := QuotientGroup.map (W (C.prev j)) (W j) (C.edge j) (step j).1
      apply maximumOrder_mono_of_injective f
      apply (injective_iff_map_eq_one _).mpr
      intro q h
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (W (C.prev j)) q
      exact (QuotientGroup.eq_one_iff _).mpr (eq.symm ▸
        (show x ∈ (W j).comap (C.edge j) from (QuotientGroup.eq_one_iff (N := W j) (C.edge j x)).mp h))
    · exact strict.le
  have allLe (j l : ι) : r l ≤ r j :=
    C.all_of_predecessor_step (fun k => r k ≤ r j) le_rfl (fun k hk => (mono k).trans hk) l
  have pre (j : ι) : (W j).comap (C.edge j) = W (C.prev j) :=
    ((dich j).resolve_right (not_lt_of_ge (allLe (C.prev j) j))).symm
  have cy := C.isCyclic_quotient_of_comap 2 (C.all_two_groups hi) W pre (C.prev i)
  exact (not_lt_of_ge (allLe (C.prev i) i)) ((step i).2 cy)

end MannPeriodic.Cycle

namespace MannPeriodic.TwoUniqueCircuit
open Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles

theorem singular_inner_line {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (W : Subgroup P) [W.Normal] (V : Subgroup (MulAut P)) [V.Normal]
    (singular : W < V.comap MulAut.conj) :
    ∃ a : P ⧸ W, a ∈ center (P ⧸ W) ∧ orderOf a=2 ∧
      ∀ y : P, QuotientGroup.mk' W y=a → MulAut.conj y ∈ V := by
  let f := QuotientGroup.map W V MulAut.conj singular.le
  have hk : f.ker ≠ ⊥ := by
    obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_lt singular
    intro e
    have hym : QuotientGroup.mk' W y ∈ f.ker := (QuotientGroup.eq_one_iff _).mpr hy
    exact hn ((QuotientGroup.eq_one_iff _).mp (e ▸ hym : QuotientGroup.mk' W y ∈ ⊥))
  obtain ⟨a,ha,hc,ho⟩ := UniqueMaximum.exists_central_prime_order 2 (hP.to_quotient W) f.ker hk
  refine ⟨a,hc,ho,fun y hy => (QuotientGroup.eq_one_iff (N := V) _).mp ?_⟩
  exact (congrArg f hy).trans ha

theorem singular_relative_line {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (W : Subgroup P) [W.Normal] (V : Subgroup (MulAut P)) [V.Normal]
    (singular : W < V.comap MulAut.conj) (eq : V=relativeGroup W 2) :
    ∃ a : P ⧸ W, a ∈ center (P ⧸ W) ∧ orderOf a=2 ∧ (relativeRepresentation W 2).ρ a=1 := by
  obtain ⟨a,hc,ho,ha⟩ := singular_inner_line hP W V singular
  refine ⟨a,hc,ho,?_⟩
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective W a
  have hy := (mem_relativeGroup_iff W 2 _).mp (eq ▸ ha y rfl)
  apply LinearMap.ext
  intro w
  exact Subtype.ext (hy.1 w.toMul.val w.toMul.property.1)

end MannPeriodic.TwoUniqueCircuit
namespace MannPeriodic.Cycle
open Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles

theorem exists_noncyclic_singular_actor [Finite ι] (C : Cycle.{_,0} ι) {i : ι}
    (hi : IsPGroup 2 (C.Phase i)) (hni : Nontrivial (C.Phase i))
    (W : ∀ j, Subgroup (C.Phase j)) [∀ j, (W j).Normal] (hw : ∀ j, W j ∈ MaximumElementaryAt 2 (C.Phase j))
    (hu : ∀ j, Subsingleton (MaximumElementaryAt 2 (C.Phase j))) :
    ∃ j, let V := (W j).map (C.mark j).toMonoidHom
      letI : V.Normal := Subgroup.Normal.map inferInstance _ (C.mark j).surjective
      ¬ IsCyclic (C.Phase (C.prev j) ⧸ W (C.prev j)) ∧
        W (C.prev j) < V.comap MulAut.conj ∧
        maximumOrder 2 (MulAut (C.Phase (C.prev j)) ⧸ V) ≤
          maximumOrder 2 (C.Phase (C.prev j) ⧸ W (C.prev j)) := by
  obtain ⟨j,hc,hp,hr⟩ := C.exists_noncyclic_singular_edge hi hni W hw hu
  let V := (W j).map (C.mark j).toMonoidHom
  letI : V.Normal := Subgroup.Normal.map inferInstance _ (C.mark j).surjective
  exact ⟨j,hc,by simpa only [V,Subgroup.map_equiv_eq_comap_symm',Subgroup.comap_comap,Cycle.edge] using! hp,
    (maximumOrder_congr (p := 2) (QuotientGroup.congr (W j) V (C.mark j) rfl)).symm.le.trans hr⟩

end MannPeriodic.Cycle

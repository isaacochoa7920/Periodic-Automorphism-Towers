import FiniteAutomorphismCycles.Iterates

/-! Exclude nontrivial odd-primary cycles and project onto a largest Sylow factor. -/

open scoped IsMulCommutative

open scoped commutatorElement

namespace MannPeriodic.LocalTransfer
open MannOdd MannOdd.Transport MannPeriodic.Residual Subgroup groupCohomology Module

private theorem not_dvd_succ {p q t : ℕ} (hodd : 2 < p) (hd : p ∣ q)
    (hlo : q ≤ t) (hhi : t ≤ q + 1) : ¬ p ∣ t + 1 := by
  intro h
  have he := Nat.le_of_dvd (show 0 < t + 1 - q by omega) (Nat.dvd_sub h hd)
  omega

variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [Finite P] [Nontrivial P]

theorem nonunique_step (hodd : 2 < p) (hP : IsPGroup p P)
    (hAut : IsPGroup p (MulAut P)) (cap : RankCap p P)
    (hmany : ¬ Subsingleton (MaximumElementaryAt p P)) :
    FrattiniTransfer p P ∧ RankWitness p P := by
  classical
  by_cases detectable : ∃ E ∈ MaximumElementaryAt p P, ¬ E ≤ frattini P
  · obtain ⟨E,hE,hex⟩ := detectable
    exact ⟨Frattini.transfer hodd hP hAut cap E hE hex,
      Frattini.rank_witness hodd hP hAut cap E hE hex⟩
  have hJ : J p P ≤ frattini P := by
    apply sSup_le
    intro E hE
    exact by_contra fun hn => detectable ⟨E,hE,hn⟩
  have hnc : ¬ IsCyclic (P ⧸ J p P) := by
    intro hc
    letI := Thompson.cyclic_of_frattini_quotient _ hJ hc
    letI := IsCyclic.commGroup (α := P)
    exact not_subsingleton P (abelian_subsingleton_of_odd_actor (by omega) hP hAut)
  let A := Thompson.thompsonRep p P
  have hle := EqualCohomology.thompson_h1_le cap
  change finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants at hle
  rcases hle.eq_or_lt with heq | hstrict
  · exact ⟨EqualCohomology.thompson_transfer_of_eq cap heq,
      EqualCohomology.thompson_rank_witness heq.ge⟩
  let q := Nat.card (P ⧸ J p P)
  have hq : 9 ≤ q := ElementaryQuotients.nine_le_card_of_noncyclic (hP.to_quotient _) (by omega) hnc
  have hDiv : p ∣ q := (hP.to_quotient (J p P)).card_eq_or_dvd.resolve_left (by
    change ¬ q = 1
    omega)
  have hcap : SmallDefect.ActorCapacity p P := fun E K hK => cap E.val E.property K hK
  have hq' : 3 ≤ q := by omega
  obtain ⟨hlo,hhi,hdef,h2⟩ := SmallDefect.thompson_positive_defect hP hcap hmany hq' hstrict
  obtain ⟨β,L,hLU,hL,hfix,hdisp,hjoin,hmoves⟩ := LiftedCharacter.exists_lifted_automorphism hP hmany h2
  let D := liftedActorsOfAutomorphism β L hLU hL hfix hdisp hjoin hmoves
    (LiftedCharacter.card_relative_defect_one hdef)
  have hsize : ¬ p ∣ finrank (ZMod p) A + 1 := not_dvd_succ hodd hDiv hlo hhi
  exact ⟨Residual.transfer D hodd hP cap hnc hsize,Residual.rank_witness D hodd hP cap hnc hsize⟩

end MannPeriodic.LocalTransfer

namespace MannPeriodic.Socle
open Module groupCohomology MannOdd MannOdd.LocalCocycles PeriodicAutomorphismSequences.Elementary
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Finite Q]

theorem generator_rank_le_h1_of_surviving_fixed
    (A : Rep.{0} (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (v : A) (hfix : v ∈ A.ρ.invariants) (hv : v ∉ augmentationSubmodule A) :
    finrank (ZMod p) (Additive (modPAbelianization p Q)) ≤ finrank (ZMod p) (H1 A) := by
  classical
  let k := ZMod p
  let V := Additive (modPAbelianization p Q)
  let q (x : Q) : V := Additive.ofMul (modPProjection p Q x)
  have hq (g h : Q) : q (g * h) = q g + q h := congrArg Additive.ofMul ((modPProjection p Q).map_mul g h)
  let chars : (V →ₗ[k] k) →ₗ[k] cocycles₁ A := {
    toFun := fun l => ⟨fun g => l (q g) • v, (mem_cocycles₁_iff _).mpr fun g h => by
      rw [hq, map_add, add_smul, map_smul, hfix g, add_comm]⟩
    map_add' := fun l m => cocycles₁_ext fun g => add_smul (l (q g)) (m (q g)) v
    map_smul' := fun a l => cocycles₁_ext fun g => mul_smul a (l (q g)) v }
  let θ : (V →ₗ[k] k) →ₗ[k] H1 A := (H1π A).hom.comp chars
  have hinj : Function.Injective θ := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro l hl
    have hzero : H1π A (chars l) = 0 := hl
    obtain ⟨b, hb⟩ := (H1π_eq_zero_iff _).mp hzero
    apply LinearMap.ext
    intro a
    obtain ⟨g, hg⟩ := modPProjection_surjective p Q a.toMul
    have ha : q g = a := congrArg Additive.ofMul hg
    change l a = 0
    by_contra hla
    have eqg : A.ρ g b - b = l a • v := (congrFun hb g).trans (congrArg (fun z => l z • v) ha)
    have hmem := displacement_mem A g b
    rw [eqg] at hmem
    exact hv (((augmentationSubmodule A).smul_mem_iff hla).mp hmem)
  letI := Fintype.ofFinite Q
  have : FiniteDimensional k (H1 A) :=
    Module.Finite.of_surjective (H1π A).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  have hdim := LinearMap.finrank_le_finrank_of_injective (f := θ) hinj
  simpa only [Module.finrank_linearMap_self] using! hdim

theorem invariants_le_augmentation_of_h1_le_one (hQ : IsPGroup p Q) (hnc : ¬ IsCyclic Q)
    (A : Rep.{0} (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (hh : finrank (ZMod p) (H1 A) ≤ 1) : A.ρ.invariants ≤ augmentationSubmodule A := by
  intro v hv
  by_contra hn
  exact hnc (isCyclic_of_modP_finrank_le_one p hQ
    ((generator_rank_le_h1_of_surviving_fixed A v hv hn).trans hh))

theorem invariants_le_augmentation_of_small_module (hQ : IsPGroup p Q) (hnc : ¬ IsCyclic Q)
    (A : Rep.{0} (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (hd : finrank (ZMod p) (H1 A) < finrank (ZMod p) A.ρ.invariants)
    (ht : finrank (ZMod p) A ≤ Nat.card Q + 2) : A.ρ.invariants ≤ augmentationSubmodule A :=
  invariants_le_augmentation_of_h1_le_one hQ hnc A
    (Copresentation.small_module_fixed_rank hQ hnc A hd ht).2.1

end MannPeriodic.Socle

namespace MannPeriodic.SquareZeroKernel
open CategoryTheory Module groupCohomology MannOdd MannOdd.Restriction
  MannOdd.LocalCocycles MannOdd.ExtensionFactors
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Finite Q]

theorem dim_le_order_mul_coinvariants (hQ : IsPGroup p Q)
    (A : Rep.{0} (ZMod p) Q) [FiniteDimensional (ZMod p) A] :
    finrank (ZMod p) A ≤ Nat.card Q * finrank (ZMod p) (A ⧸ augmentationSubmodule A) := by
  classical
  let k := ZMod p
  let I := augmentationSubmodule A
  let B := Rep.of A.ρ.dual
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (A →ₗ[k] k))
  letI : Fintype Q := Fintype.ofFinite Q
  have kills (l : B.ρ.invariants) : I ≤ LinearMap.ker (l.1 : A →ₗ[k] k) := by
    apply iSup_le
    intro g
    rintro _ ⟨x, rfl⟩
    have hf := LinearMap.congr_fun (l.property g⁻¹) x
    change l.1 (A.ρ (g⁻¹)⁻¹ x) = l.1 x at hf
    change l.1 (A.ρ g x - x) = 0
    rw [map_sub, ← inv_inv g, hf, sub_self]
  let descend : B.ρ.invariants →ₗ[k] ((A ⧸ I) →ₗ[k] k) := {
    toFun := fun l => I.liftQ l.1 (kills l)
    map_add' := fun l m => LinearMap.ext (fun x => by
      obtain ⟨y, rfl⟩ := I.mkQ_surjective x
      rfl)
    map_smul' := fun c l => LinearMap.ext (fun x => by
      obtain ⟨y, rfl⟩ := I.mkQ_surjective x
      rfl) }
  have inj : Function.Injective descend := by
    intro l m he
    apply Subtype.ext
    exact LinearMap.ext fun x => LinearMap.congr_fun he (I.mkQ x)
  have hcoin := LinearMap.finrank_le_finrank_of_injective (f := descend) inj
  rw [Module.finrank_linearMap_self] at hcoin
  obtain ⟨i, hi⟩ := exists_cofree_embedding hQ B
  let iL : (A →ₗ[k] k) →ₗ[k] (Q → B.ρ.invariants) := i.hom.toLinearMap
  have hdim := LinearMap.finrank_le_finrank_of_injective (f := iL) hi
  simp only [Module.finrank_linearMap_self, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card] at hdim
  exact hdim.trans (Nat.mul_le_mul_left _ hcoin)

theorem two_le_coinvariants (hQ : IsPGroup p Q)
    (A : Rep.{0} (ZMod p) Q) [FiniteDimensional (ZMod p) A] (hbig : Nat.card Q < finrank (ZMod p) A) :
    2 ≤ finrank (ZMod p) (A ⧸ augmentationSubmodule A) := by
  by_contra! h
  have ht := (dim_le_order_mul_coinvariants hQ A).trans (Nat.mul_le_mul_left (Nat.card Q) (Nat.le_of_lt_succ h))
  exact (not_le_of_gt hbig) (by simpa only [Nat.mul_one] using! ht)

private noncomputable def socleOperator (A : Rep.{0} (ZMod p) Q)
    (l : (A ⧸ augmentationSubmodule A) →ₗ[ZMod p] A.ρ.invariants) : A ⟶ A where
  hom'.toLinearMap := (A.ρ.invariants.subtype.comp (l.comp (augmentationSubmodule A).mkQ))
  hom'.isIntertwining' := fun g => by

    apply LinearMap.ext
    intro x
    have hcoin : (augmentationSubmodule A).mkQ (A.ρ g x) = (augmentationSubmodule A).mkQ x :=
      (Submodule.Quotient.eq _).mpr (displacement_mem A g x)
    change (l ((augmentationSubmodule A).mkQ (A.ρ g x)) : A) =
      A.ρ g (l ((augmentationSubmodule A).mkQ x))
    rw [hcoin, (l ((augmentationSubmodule A).mkQ x)).property g]

theorem exists_square_zero_killing_factor {E : Type} [Group E]
    (hQ : IsPGroup p Q) (A : Rep.{0} (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (S : GroupExtension (Multiplicative A) E Q) (act : CompatibleAction S) (s : S.Section)
    (hbig : Nat.card Q < finrank (ZMod p) A) (hu : 2 ≤ finrank (ZMod p) A.ρ.invariants)
    (h2 : finrank (ZMod p) (H2 A) ≤ 2) (hsoc : A.ρ.invariants ≤ augmentationSubmodule A)
    (hcoc : ∀ c : cocycles₁ A, ∀ g, c g ∈ augmentationSubmodule A) :
    ∃ b : A ⟶ A, b.hom.toLinearMap ≠ 0 ∧ (∀ a, b.hom (b.hom a) = 0) ∧
      (∀ c : cocycles₁ A, ∀ g, b.hom (c g) = 0) ∧ H2π A (pushFactor S act s b) = 0 := by
  classical
  let k := ZMod p
  let I := augmentationSubmodule A
  let U := A.ρ.invariants
  let V := A ⧸ I
  letI : Fintype Q := Fintype.ofFinite Q
  letI : FiniteDimensional k (H2 A) := Module.Finite.of_surjective (H2π A).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let T : (V →ₗ[k] U) →ₗ[k] cocycles₂ A := {
    toFun := fun l => pushFactor S act s (socleOperator A l)
    map_add' := fun l m => cocycles₂_ext fun _ _ => rfl
    map_smul' := fun c l => cocycles₂_ext fun _ _ => rfl }
  let θ := (H2π A).hom.comp T
  have hrank : finrank k (H2 A) < finrank k (V →ₗ[k] U) := by
    rw [Module.finrank_linearMap]
    have h := Nat.mul_le_mul (two_le_coinvariants hQ A hbig) hu
    exact lt_of_le_of_lt h2 (lt_of_lt_of_le (by decide : 2 < 2*2) h)
  obtain ⟨l, hl, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := θ) hrank)
  let b := socleOperator A l
  have hb (x : A) (hx : x ∈ I) : b.hom x = 0 := by
    change (l (I.mkQ x) : A) = 0
    have hzero : I.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hx
    rw [hzero, map_zero]
    rfl
  refine ⟨b, ?_, fun a => hb _ (hsoc (l (I.mkQ a)).property), fun c g => hb _ (hcoc c g), hl⟩
  intro hzero
  apply hn
  apply LinearMap.ext
  intro t
  obtain ⟨x, rfl⟩ := I.mkQ_surjective t
  exact Subtype.ext (LinearMap.congr_fun hzero x)

end MannPeriodic.SquareZeroKernel

namespace MannPeriodic.UniqueRank
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.ExtensionFactors
open MannOdd.NonfaithfulConclusion MannOdd.Restriction MannPeriodic.RankDropGeometry
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [Finite P] [Nontrivial P]

theorem positive_H2 (hodd : 2 < p) (hP : IsPGroup p P) (hAut : IsPGroup p (MulAut P))
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt p P) :
    0 < finrank (ZMod p) (H2 (relativeRepresentation W p)) := by
  classical
  let A := relativeRepresentation W p
  let S := elementaryExtension W p hW.1
  let act := elementaryExtension_compatible W p hW.1
  let s := normalizedSection S
  letI := Fintype.ofFinite (P ⧸ W)
  letI : FiniteDimensional (ZMod p) (H2 A) := Module.Finite.of_surjective (H2π A).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  by_contra! hzero
  letI : Subsingleton (H2 A) := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hzero)
  let b : A ⟶ A := -(𝟙 A + 𝟙 A)
  have hlin (v : A) : v + b.hom v = -v := by
    change v + -(v+v) = -v
    abel
  have hbij : Function.Bijective (fun v : A ↦ v + b.hom v) := by
    rw [show (fun v : A ↦ v + b.hom v) = fun v : A ↦ -v from funext hlin]
    exact (show Function.Involutive (fun v : A ↦ -v) from neg_neg).bijective
  have hz : H2π A (pushFactor S act s b) = 0 := Subsingleton.elim _ _
  obtain ⟨β, _, hr⟩ := lift_of_zero_factor_class S act s (normalizedSection_one S) b hz hbij
  have hr' (v : A) : β (inlA S v) = inlA S (-v) := (hr v).trans (congrArg (inlA S) (hlin v))
  have htwo (v : A) : (β ^ 2) (inlA S v) = inlA S v := by
    rw [pow_two, MulAut.mul_apply, hr', hr', neg_neg]
  have hev (m : ℕ) (v : A) : (β ^ (2*m)) (inlA S v) = inlA S v := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, MulAut.mul_apply, htwo, ih]
  obtain ⟨n, hβ⟩ := hAut β
  obtain ⟨m, hm⟩ := (hp.out.odd_of_ne_two (by omega)).pow (n := n)
  letI : Nontrivial A := coefficient_nontrivial hP W hW
  obtain ⟨v, hv⟩ := exists_ne (0 : A)
  have hfix := DFunLike.congr_fun hβ (inlA S v)
  rw [hm, pow_succ', MulAut.mul_apply, hev, hr', MulAut.one_apply] at hfix
  have hvv : (-v : A) = v := S.inl_injective hfix
  have htwo0 : (2 : ZMod p) • v = 0 := by
    rw [two_smul]
    exact (congrArg (fun y : A ↦ y + v) hvv).symm.trans (neg_add_cancel v)
  have h2 : (2 : ZMod p) ≠ 0 := fun h ↦ (Nat.not_dvd_of_pos_of_lt (by decide) hodd)
    ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  exact hv ((smul_eq_zero.mp htwo0).resolve_left h2)

omit [Nontrivial P] in

private theorem impossible_lift (hodd : 2 < p) (hAut : IsPGroup p (MulAut P))
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt p W)
    (drop : StrictDrop p W) (delta : finrank (ZMod p) (relativeRepresentation W p).ρ.invariants -
      finrank (ZMod p) (H1 (relativeRepresentation W p)) = 1)
    (b : relativeRepresentation W p ⟶ relativeRepresentation W p) (hb : b.hom.toLinearMap ≠ 0)
    (hsquare : ∀ a, b.hom (b.hom a) = 0)
    (hkill : ∀ c : cocycles₁ (relativeRepresentation W p), ∀ g, b.hom (c g) = 0)
    (hclass : H2π _ (pushFactor (elementaryExtension W p hW) (elementaryExtension_compatible W p hW)
      (normalizedSection (elementaryExtension W p hW)) b) = 0) : False := by
  classical
  letI := Fintype.ofFinite (P ⧸ W)
  let A := relativeRepresentation W p
  let S := elementaryExtension W p hW
  let act := elementaryExtension_compatible W p hW
  let s := normalizedSection S
  obtain ⟨β,hquot,hres⟩ := lift_of_zero_factor_class S act s (normalizedSection_one S) b hclass
    (one_add_bijective b.hom.toLinearMap hsquare)
  let t : Monoid.End (elementaryCenter W p) := MonoidHom.toAdditive.symm b.hom.toLinearMap.toAddMonoidHom
  have hnon : ∃ w, t w ≠ 1 := by
    by_contra! hall
    exact hb (LinearMap.ext fun w => hall w.toMul)
  have hdisp (g : P) : β g * g⁻¹ ∈ elementaryCenter W p := by
    have hw : β g * g⁻¹ ∈ W := by
      apply (QuotientGroup.eq_one_iff _).mp
      change (QuotientGroup.mk' W) (β g * g⁻¹) = 1
      rw [map_mul, map_inv, show (QuotientGroup.mk' W) (β g) = (QuotientGroup.mk' W) g from hquot g,
        mul_inv_cancel]
    exact ⟨hw, fun y hy => hW.2 _ hw _ hy, hW.1 _ hw⟩
  obtain ⟨he,hlt⟩ := ElementaryEnlargement.enlargement p hp.out hodd W t
    (fun w => hsquare (Additive.ofMul w)) hnon
    (fun d g => hkill (nativeCocycle (quotientAction W p) p d) g) β hdisp hres
  let K := relativeGroup W p ⊔ zpowers β
  have hmore : Nat.card (relativeGroup W p) < Nat.card K :=
    lt_of_not_ge fun hc => hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le hc)
  obtain ⟨n, hn⟩ := (hAut.to_subgroup K).exists_card_eq
  have hless := drop K he
  rw [card_cocycles_actor, hn] at hmore
  rw [hn, card_coefficient W hW] at hless
  have l := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hmore
  have u := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hless
  have z := cocycleDimension (relativeRepresentation W p)
  omega

theorem normal_maximum_witness (hodd : 2 < p) (hP : IsPGroup p P) (hAut : IsPGroup p (MulAut P))
    (W : Subgroup P) [W.Normal] (hW : W ∈ MaximumElementaryAt p P) :
    ∃ D : Subgroup (MulAut P), IsElementaryAt p D ∧ Nat.card W ≤ Nat.card D := by
  classical
  by_contra! drop
  let A := relativeRepresentation W p
  let S := elementaryExtension W p hW.1
  let act := elementaryExtension_compatible W p hW.1
  let s := normalizedSection S
  have hd := positive_defect W hW.1 drop
  have ht := coefficient_dimension_le hP W hW.1 drop
  have hnc := UniqueStep.noncyclic hodd hP hAut W hW.1
  have ⟨h2, hzero⟩ := CokernelBounds.second_cohomology (hP.to_quotient W) A hd ht
  have h2pos := positive_H2 hodd hP hAut W hW
  have hn : 0 < finrank (ZMod p) (H1 A) := Nat.pos_of_ne_zero fun eq => h2pos.ne' (hzero eq)
  have ⟨delta,_,_⟩ := Copresentation.small_module_fixed_rank (hP.to_quotient W) hnc A hd ht
  have hlo := CokernelBounds.first_cohomology_lower (hP.to_quotient W) A hd.le
  rw [delta, Nat.mul_one] at hlo
  have hbig : Nat.card (P ⧸ W) < finrank (ZMod p) A := lt_of_lt_of_le (Nat.lt_add_of_pos_right hn) hlo
  have hu : 2 ≤ finrank (ZMod p) A.ρ.invariants := by omega
  obtain ⟨b,hb,hs,hc,hz⟩ := SquareZeroKernel.exists_square_zero_killing_factor (hP.to_quotient W)
    A S act s hbig hu h2
    (Socle.invariants_le_augmentation_of_small_module (hP.to_quotient W) hnc A hd ht)
    (LocalPrincipal.cocycle_values_in_augmentation hodd (hP.to_quotient W) hnc A hd ht)
  exact impossible_lift hodd hAut W hW.1 drop delta b hb hs hc hz

theorem unique_rank_witness (hodd : 2 < p) (hP : IsPGroup p P) (hAut : IsPGroup p (MulAut P))
    (hu : Subsingleton (MaximumElementaryAt p P)) : RankWitness p P := by
  obtain ⟨W,hW⟩ := Thompson.maximum_nonempty (G := P) p
  letI : W.Characteristic := UniqueMaximum.characteristic_of_unique W hW hu
  exact ⟨W,hW,normal_maximum_witness hodd hP hAut W hW⟩

end MannPeriodic.UniqueRank

namespace MannPeriodic
open MannOdd.Transport

theorem maximumOrder_le_actor {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [Finite P] [Nontrivial P]
    (hodd : 2 < p) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P)) :
    maximumOrder p P ≤ maximumOrder p (MulAut P) := by
  classical
  by_contra! drop
  have cap : RankCap p P := rankCap_iff.mpr drop.le
  have witness : RankWitness p P := by
    by_cases hu : Subsingleton (MaximumElementaryAt p P)
    · exact UniqueRank.unique_rank_witness hodd hP hA hu
    · exact (LocalTransfer.nonunique_step hodd hP hA cap hu).2
  obtain ⟨E,hE,K,hK,hl⟩ := witness
  exact (Nat.not_le_of_lt drop) ((maximumOrder_eq hE).le.trans (hl.trans (elementary_card_le hK)))

theorem Cycle.subsingleton_at_odd_prime {ι : Type*} [Finite ι] (C : Cycle.{_,0} ι)
    {p : ℕ} [Fact p.Prime] (hodd : 2 < p) (i : ι) (hP : IsPGroup p (C.Phase i)) :
    Subsingleton (C.Phase i) := by
  cases subsingleton_or_nontrivial (C.Phase i) with
  | inl hs => exact hs
  | inr hn =>
    obtain h := C.all_nonabelian_pgroups hodd hP hn
    have hG (j : ι) := (h j).1
    have hA (j : ι) : IsPGroup p (MulAut (C.Phase j)) := by
      obtain ⟨k,rfl⟩ := C.prev.surjective j
      exact (hG k).of_equiv (C.mark k)
    letI hnon (j : ι) : Nontrivial (C.Phase j) := by
      classical
      by_contra hnt
      letI : Subsingleton (C.Phase j) := not_nontrivial_iff_subsingleton.mp hnt
      exact (h j).2 (Subsingleton.elim _ _)
    exact (C.contradiction_of_local_steps hodd hG
      (fun j => maximumOrder_le_actor hodd (hG j) (hA j))
      (fun j cap many => (LocalTransfer.nonunique_step hodd (hG j) (hA j) cap many).1) i).elim

end MannPeriodic

namespace MannPeriodic.NilpotentSylow
open Subgroup

private theorem map_eq_one_of_coprime {G H : Type*} [Group G] [Group H]
    (hc : (Nat.card G).Coprime (Nat.card H)) (f : G →* H) (x : G) : f x = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
    ((orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)) (orderOf_dvd_natCard (f x)))

noncomputable def productAut {ι : Type*} [Finite ι] (F : ι → Type*) [∀ i, Group (F i)]
    (hc : Pairwise fun i j => (Nat.card (F i)).Coprime (Nat.card (F j))) :
    (∀ i, MulAut (F i)) ≃* MulAut (∀ i, F i) := by
  classical
  let incl : (∀ i, MulAut (F i)) →* MulAut (∀ i, F i) :=
    { toFun := MulEquiv.piCongrRight
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  apply MulEquiv.ofBijective incl
  constructor
  · intro a b hab
    funext i
    apply MulEquiv.ext
    intro x
    have h := congrArg (fun d : MulAut (∀ j, F j) => d (Pi.mulSingle i x) i) hab
    change a i (Pi.mulSingle i x i) = b i (Pi.mulSingle i x i) at h
    simpa only [Pi.mulSingle_eq_same] using! h
  · intro a
    let coord (d : MulAut (∀ j, F j)) (i : ι) : F i →* F i :=
      (Pi.evalMonoidHom F i).comp (d.toMonoidHom.comp (MonoidHom.mulSingle F i))
    have single (d : MulAut (∀ j, F j)) (i : ι) (x : F i) :
        d (Pi.mulSingle i x) = Pi.mulSingle i (coord d i x) := by
      funext j
      by_cases hij : j = i
      · subst j
        rw [Pi.mulSingle_eq_same]
        rfl
      · rw [Pi.mulSingle_eq_of_ne hij]
        exact map_eq_one_of_coprime (hc (Ne.symm hij))
          ((Pi.evalMonoidHom F j).comp (d.toMonoidHom.comp (MonoidHom.mulSingle F i))) x
    have undo (d : MulAut (∀ j, F j)) (i : ι) (x : F i) :
        coord d.symm i (coord d i x) = x := by
      change d.symm (Pi.mulSingle i (coord d i x)) i = x
      rw [← single, d.symm_apply_apply, Pi.mulSingle_eq_same]
    let e (i : ι) : MulAut (F i) :=
      { coord a i with
        invFun := coord a.symm i
        left_inv := undo a i
        right_inv := undo a.symm i }
    refine ⟨e, MulEquiv.toMonoidHom_injective (MonoidHom.pi_ext fun i x => ?_)⟩
    change (fun j => e j (Pi.mulSingle i x j)) = a (Pi.mulSingle i x)
    rw [single]
    funext j
    by_cases hij : j = i
    · subst j
      simp only [Pi.mulSingle_eq_same]
      rfl
    · simp only [Pi.mulSingle_eq_of_ne hij, map_one]

abbrev SylowFactor (G : Type*) [Group G] (p : ℕ) := ↥(default : Sylow p G)

noncomputable def sylowProduct (G : Type*) [Group G] [Finite G] (hn : Group.IsNilpotent G) :
    (∀ r : (Nat.card G).primeFactors, SylowFactor G r) ≃* G := by
  classical
  have hnormal := ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 4).mp hn
  let e (r : (Nat.card G).primeFactors) :
      (∀ S : Sylow r G, ↥S) ≃* SylowFactor G r := by
    letI : Fact (Nat.Prime (r : ℕ)) := ⟨Nat.prime_of_mem_primeFactors r.property⟩
    letI := Sylow.unique_of_normal (default : Sylow r G) (hnormal r inferInstance _)
    exact MulEquiv.piUnique _
  exact (MulEquiv.piCongrRight e).symm.trans (Sylow.directProductOfNormal
    fun {p _} S => hnormal p inferInstance S)

noncomputable def actorProduct (G : Type*) [Group G] [Finite G] (hn : Group.IsNilpotent G) :
    MulAut G ≃* (∀ r : (Nat.card G).primeFactors, MulAut (SylowFactor G r)) := by
  apply (MulAut.congr (sylowProduct G hn).symm).trans
  apply MulEquiv.symm
  apply productAut
  intro i j hij
  letI : Fact (Nat.Prime (i : ℕ)) := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  letI : Fact (Nat.Prime (j : ℕ)) := ⟨Nat.prime_of_mem_primeFactors j.property⟩
  exact IsPGroup.coprime_card_of_ne (i : ℕ) (j : ℕ) (fun h => hij (Subtype.ext h)) _ _
    (default : Sylow i G).isPGroup (default : Sylow j G).isPGroup

theorem project_sylow {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Group (A i)]
    [∀ i, Finite (A i)] {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (e : G ≃* (∀ j, A j)) (i : ι)
    (hother : ∀ j, j ≠ i → ¬ p ∣ Nat.card (A j)) (S : Sylow p G) :
    ∃ f : S →* A i, Function.Injective f ∧ (IsPGroup p (A i) → Function.Surjective f) := by
  classical
  let v (j : ι) := (Pi.evalMonoidHom A j).comp e.toMonoidHom
  have hv : Function.Surjective (v i) := by
    intro y
    refine ⟨e.symm (Pi.mulSingle i y), ?_⟩
    change e (e.symm _) i = y
    rw [e.apply_symm_apply, Pi.mulSingle_eq_same]
  let f := (v i).comp S.toSubgroup.subtype
  obtain ⟨n, hS⟩ := S.isPGroup.exists_card_eq
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply e.injective
    funext j
    by_cases h : j = i
    · subst j
      exact hxy
    · have hc : (Nat.card S).Coprime (Nat.card (A j)) := by
        rw [hS]
        exact (hp.out.coprime_iff_not_dvd.mpr (hother j h)).pow_left n
      let z := (v j).comp S.toSubgroup.subtype
      exact (map_eq_one_of_coprime hc z x).trans (map_eq_one_of_coprime hc z y).symm
  · intro hA y
    let T := S.mapSurjective hv
    have htop : (⊤ : Subgroup (A i)) = T.toSubgroup :=
      T.maximal_isPGroup.eq_of_ge (hA.to_subgroup ⊤) le_top
    have hy : y ∈ S.toSubgroup.map (v i) := by
      change y ∈ T.toSubgroup
      rw [← htop]
      exact mem_top y
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x,hx⟩, hxy⟩

end MannPeriodic.NilpotentSylow

namespace MannPeriodic.NilpotentSylow
open Subgroup Reduction

theorem sylow_actor_nilpotent {G : Type*} [Group G] [Finite G] (hn : Group.IsNilpotent G)
    (ha : Group.IsNilpotent (MulAut G)) (r : (Nat.card G).primeFactors) :
    Group.IsNilpotent (MulAut (SylowFactor G r)) := by
  classical
  letI := ha
  let e := actorProduct G hn
  let f := (Pi.evalMonoidHom _ r).comp e.toMonoidHom
  apply Group.nilpotent_of_surjective f
  intro y
  refine ⟨e.symm (Pi.mulSingle r y), ?_⟩
  change e (e.symm _) r = y
  rw [e.apply_symm_apply, Pi.mulSingle_eq_same]

private theorem commutes_of_trivial_derived {G : Type*} [Group G] (h : commutator G = ⊥)
    (x y : G) : x * y = y * x :=
  commutatorElement_eq_one_iff_mul_comm.mp (show ⁅x, y⁆ ∈ (⊥ : Subgroup G) from
    h ▸ commutator_mem_commutator (mem_top x) (mem_top y))

private theorem cyclic_of_commuting {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (ho : 2 < p) (hG : IsPGroup p G) (hn : Group.IsNilpotent (MulAut G))
    (hc : ∀ x y : G, x * y = y * x) : IsCyclic G := by
  letI : CommGroup G := { ‹Group G› with mul_comm := hc }
  by_contra h
  exact nonnilpotent_actor_abelian ho hG h hn

theorem no_larger_prime_of_nilpotent_actor {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {H : Type*} [Group H] [Finite H] (hH : IsPGroup q H) (hqp : q < p)
    (hn : Group.IsNilpotent (MulAut H)) : ¬ p ∣ Nat.card (MulAut H) := by
  have hneq : p ≠ q := Ne.symm hqp.ne
  have nd (n : ℕ) : ¬ p ∣ q ^ n := fun h =>
    hneq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp (hp.out.dvd_of_dvd_pow h))
  have no (h : IsPGroup q (MulAut H)) : ¬ p ∣ Nat.card (MulAut H) := by
    obtain ⟨n, hn⟩ := h.exists_card_eq
    exact hn ▸ nd n
  by_cases htwo : q = 2
  · subst q
    exact no (TwoPhase.actor_is_two_group hH hn)
  by_cases hc : commutator H = ⊥
  · letI := cyclic_of_commuting (lt_of_le_of_ne hq.out.two_le (Ne.symm htwo))
      hH hn (commutes_of_trivial_derived hc)
    obtain ⟨n, hc⟩ := hH.exists_card_eq
    rw [IsCyclic.card_mulAut, hc]
    cases n with
    | zero => simpa using! hp.out.not_dvd_one
    | succ n =>
      rw [Nat.totient_prime_pow_succ hq.out n]
      exact hp.out.not_dvd_mul (nd n)
        (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.out.one_lt) (by omega))
  · exact no (pgroup_actor_of_nonabelian hH hc hn)

open scoped BigOperators

theorem occurs_in_predecessor {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hn : Group.IsNilpotent G) (ha : Group.IsNilpotent (MulAut G))
    (hub : ∀ r ∈ (Nat.card G).primeFactors, r ≤ p) (hd : p ∣ Nat.card (MulAut G)) :
    p ∈ (Nat.card G).primeFactors := by
  classical
  rw [Nat.card_congr (actorProduct G hn).toEquiv, Nat.card_pi] at hd
  obtain ⟨r, _, hr⟩ := (hp.out.prime.dvd_finsetProd_iff _).mp hd
  have hr' : (r : ℕ) = p := by
    by_contra h
    letI : Fact (Nat.Prime (r : ℕ)) := ⟨Nat.prime_of_mem_primeFactors r.property⟩
    exact no_larger_prime_of_nilpotent_actor
      (default : Sylow r G).isPGroup (lt_of_le_of_ne (hub r r.property) h)
      (sylow_actor_nilpotent hn ha r) hr
  exact hr' ▸ r.property

theorem largest_sylow_projection {p : ℕ} [Fact p.Prime] {G H : Type*}
    [Group G] [Finite G] [Group H] [Finite H]
    (hn : Group.IsNilpotent G) (ha : Group.IsNilpotent (MulAut G))
    (e : H ≃* MulAut G) (hub : ∀ r ∈ (Nat.card G).primeFactors, r ≤ p)
    (hmem : p ∈ (Nat.card G).primeFactors) (S : Sylow p H) :
    ∃ f : S →* MulAut (SylowFactor G p), Function.Injective f ∧
      (IsPGroup p (MulAut (SylowFactor G p)) → Function.Surjective f) := by
  apply project_sylow (e.trans (actorProduct G hn)) (⟨p,hmem⟩ : (Nat.card G).primeFactors) _ S
  intro r hr
  letI : Fact (Nat.Prime (r : ℕ)) := ⟨Nat.prime_of_mem_primeFactors r.property⟩
  exact no_larger_prime_of_nilpotent_actor (default : Sylow r G).isPGroup
    (lt_of_le_of_ne (hub r r.property) (fun h => hr (Subtype.ext h))) (sylow_actor_nilpotent hn ha r)

theorem largest_prime_not_odd {ι : Type*} [Finite ι] (C : Cycle.{_,0} ι)
    (hn : ∀ i, Group.IsNilpotent (C.Phase i)) {p : ℕ} [hp : Fact p.Prime]
    (bound : ∀ i r, r ∈ (Nat.card (C.Phase i)).primeFactors → r ≤ p)
    {i : ι} (hi : p ∈ (Nat.card (C.Phase i)).primeFactors) (hodd : 2 < p) : False := by
  classical
  letI : Nonempty ι := ⟨i⟩
  letI := Fintype.ofFinite ι
  have hAut (j : ι) : Group.IsNilpotent (MulAut (C.Phase j)) := by
    obtain ⟨k, rfl⟩ := C.prev.surjective j
    letI := hn k
    exact Group.nilpotent_of_mulEquiv (C.mark k)
  have allmem := C.all_of_predecessor_step (fun j => p ∈ (Nat.card (C.Phase j)).primeFactors)
    hi fun j hj => occurs_in_predecessor (hn _) (hAut _) (bound _) (by
      rw [← Nat.card_congr (C.mark j).toEquiv]
      exact (Nat.mem_primeFactors.mp hj).2.1)
  let S (j : ι) : Sylow p (C.Phase j) := default
  have hnil (j : ι) : Group.IsNilpotent (MulAut (S j)) :=
    sylow_actor_nilpotent (hn j) (hAut j) ⟨p, allmem j⟩
  have hsize (j : ι) : 1 < Nat.card (S j) :=
    lt_of_lt_of_le hp.out.one_lt (Nat.le_of_dvd Nat.card_pos
      ((S j).dvd_card_of_dvd_card ((Nat.mem_primeFactors.mp (allmem j)).2.1)))
  have projection (j : ι) : ∃ f : S j →* MulAut (S (C.prev j)), Function.Injective f ∧
      (IsPGroup p (MulAut (S (C.prev j))) → Function.Surjective f) :=
    largest_sylow_projection (hn _) (hAut _) (C.mark j) (bound _) (allmem _) (S j)
  choose f hinj hsur using projection
  by_cases hcyc : ∃ j, IsCyclic (S j)
  · obtain ⟨j, hj⟩ := hcyc
    have cyclic := C.all_of_successor_step (fun k => IsCyclic (S k)) hj fun k h => by
      letI : IsCyclic (S (C.prev k)) := h
      apply cyclic_of_commuting hodd (S k).isPGroup (hnil k)
      intro x y
      apply hinj k
      apply (IsCyclic.mulAutMulEquiv (S (C.prev k))).injective
      simp only [map_mul, mul_comm]
    have drop (k : ι) : Nat.card (S k) < Nat.card (S (C.prev k)) := by
      letI : IsCyclic (S (C.prev k)) := cyclic (C.prev k)
      apply lt_of_le_of_lt (Nat.card_le_card_of_injective (f k) (hinj k))
      rw [IsCyclic.card_mulAut]
      exact Nat.totient_lt _ (hsize _)
    obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (fun k => Nat.card (S k))
      Finset.univ_nonempty
    exact (Nat.not_le_of_lt (drop k)) (hk (C.prev k) (Finset.mem_univ _))
  · have act (j : ι) : IsPGroup p (MulAut (S j)) := by
      apply pgroup_actor_of_nonabelian (S j).isPGroup _ (hnil j)
      intro hc
      exact hcyc ⟨j, cyclic_of_commuting hodd (S j).isPGroup (hnil j)
        (commutes_of_trivial_derived hc)⟩
    let D : Cycle.{_,0} ι :=
      { prev := C.prev
        orbit := C.orbit
        Phase := fun j => S j
        group := fun _ => inferInstance
        finite := fun _ => inferInstance
        mark := fun j => MulEquiv.ofBijective (f j) ⟨hinj j, hsur j (act _)⟩ }
    have ht : Subsingleton (S i) := D.subsingleton_at_odd_prime hodd i (S i).isPGroup
    exact (hsize i).ne' (Nat.card_eq_one_iff_unique.mpr ⟨ht, ⟨1⟩⟩)

end MannPeriodic.NilpotentSylow
namespace MannPeriodic.Cycle

theorem all_two_of_nilpotent {ι : Type*} [Finite ι] (C : Cycle.{_,0} ι) {i : ι}
    (hi : Group.IsNilpotent (C.Phase i)) : ∀ j, IsPGroup 2 (C.Phase j) := by
  classical
  letI := Fintype.ofFinite ι
  let ps : Finset ℕ := Finset.univ.biUnion fun j => (Nat.card (C.Phase j)).primeFactors
  have occurs (r : ℕ) : r ∈ ps ↔ ∃ j, r ∈ (Nat.card (C.Phase j)).primeFactors := by
    simp [ps]
  have allsmall (j : ι) (r : ℕ) (hr : r ∈ (Nat.card (C.Phase j)).primeFactors) : r = 2 := by
    have hrps := (occurs r).mpr ⟨j,hr⟩
    have hne : ps.Nonempty := ⟨r,hrps⟩
    let p := ps.max' hne
    have hbound (j : ι) (q : ℕ) (hq : q ∈ (Nat.card (C.Phase j)).primeFactors) : q ≤ p :=
      ps.le_max' q ((occurs q).mpr ⟨j,hq⟩)
    obtain ⟨k, hk⟩ := (occurs p).mp (ps.max'_mem hne)
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hk⟩
    have hp2 : p ≤ 2 := Nat.le_of_not_gt (fun ho =>
      NilpotentSylow.largest_prime_not_odd C (C.all_nilpotent_of_one hi) hbound hk ho)
    have hrl := (Nat.prime_of_mem_primeFactors hr).two_le
    have hrp := hbound j r hr
    omega
  intro j
  have hpos : Nat.card (C.Phase j) ≠ 0 := Nat.card_pos.ne'
  apply IsPGroup.of_card (n := (Nat.card (C.Phase j)).primeFactorsList.length)
  rw [← List.prod_replicate]
  have hall (r : ℕ) (hr : r ∈ (Nat.card (C.Phase j)).primeFactorsList) : r = 2 :=
    allsmall j r (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactorsList hpos |>.mp hr).1,
      (Nat.mem_primeFactorsList hpos |>.mp hr).2, hpos⟩)
  rw [← List.eq_replicate_of_mem hall, Nat.prod_primeFactorsList hpos]

end MannPeriodic.Cycle
namespace MannPeriodic

theorem isTwoGroup_of_nilpotent_return {G : Type*} [Group G] [Finite G] {m : ℕ}
    (hn : Group.IsNilpotent G) (hm : 0 < m) (e : G ≃* AutIter G m) : IsPGroup 2 G := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨H, groupH, finiteH, ⟨j⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv G
  letI : Group H := groupH
  letI : Fintype H := finiteH
  letI := hn
  let k := (j.symm.trans e).trans (iterCongr (G := GrpCat.of G) (H := GrpCat.of H) j (n+1))
  let C := cycleOfReturn (GrpCat.of H) n k
  have two : IsPGroup 2 H := C.all_two_of_nilpotent (i := 0) (Group.nilpotent_of_mulEquiv j) 0
  exact two.of_equiv j.symm

end MannPeriodic

namespace MannPeriodic
universe u

noncomputable def dihedralReturn {G : Type u} [Group G] (e : G ≃* DihedralGroup 4) (m : ℕ) : G ≃* AutIter G m :=
  (e.trans (MannTwo.D4.certified_return m)).trans
    (iterCongr (G := GrpCat.of (DihedralGroup 4)) (H := GrpCat.of G) e.symm m)

theorem two_return_iff_of_cycle_classification
    (cycles : ∀ (n : ℕ) (C : Cycle.{0,0} (Fin (n+1))) (i : Fin (n+1)),
      IsPGroup 2 (C.Phase i) → Nontrivial (C.Phase i) → Nonempty (C.Phase i ≃* DihedralGroup 4))
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G) {m : ℕ} (hm : 0 < m) :
    Nonempty (G ≃* AutIter G m) ↔ Subsingleton G ∨ Nonempty (G ≃* DihedralGroup 4) := by
  classical
  constructor
  · rintro ⟨e⟩
    by_cases hs : Subsingleton G
    · exact Or.inl hs
    letI := not_subsingleton_iff_nontrivial.mp hs
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨H,gH,fH,⟨j⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv G
    letI := gH
    letI := fH
    let eH := (j.symm.trans e).trans (iterCongr (G := GrpCat.of G) (H := GrpCat.of H) j (n+1))
    let C := cycleOfReturn (GrpCat.of H) n eH
    have h : Nontrivial H := j.toEquiv.nontrivial_congr.mp inferInstance
    obtain ⟨d⟩ := cycles n C 0 (hG.of_equiv j) h
    exact Or.inr ⟨j.trans d⟩
  · intro h
    rcases h with hs | hd
    · exact ⟨trivialReturn G m⟩
    · exact hd.map (fun d => dihedralReturn d m)

theorem nilpotent_return_iff_of_two_classification
    {G : Type u} [Group G] [Finite G] {m : ℕ} (hn : Group.IsNilpotent G) (hm : 0 < m)
    (two : IsPGroup 2 G → (Nonempty (G ≃* AutIter G m) ↔ Subsingleton G ∨ Nonempty (G ≃* DihedralGroup 4))) :
    Nonempty (G ≃* AutIter G m) ↔ Subsingleton G ∨ Nonempty (G ≃* DihedralGroup 4) := by
  constructor
  · rintro ⟨e⟩
    exact (two (isTwoGroup_of_nilpotent_return hn hm e)).mp ⟨e⟩
  · intro h
    rcases h with hs | hd
    · exact ⟨trivialReturn G m⟩
    · exact hd.map (fun d => dihedralReturn d m)

end MannPeriodic

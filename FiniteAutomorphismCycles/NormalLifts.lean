import FiniteAutomorphismCycles.RankBounds

/-! Count equivariant lifts and construct presentations in codimension one and two. -/

open scoped IsMulCommutative

namespace MannPeriodic.TwoNormalCount
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction
open MannPeriodic.TwoNormalLifts
noncomputable section
variable {k Q V : Type} [Field k] [Group Q] [Fintype Q] [AddCommGroup V] [Module k V]

def fixedVectors (A : Rep.{0} k Q) (c : Q) : Submodule k A :=
  LinearMap.ker (A.ρ c - 1)

omit [Fintype Q] in
theorem fixedVectors_iff (A : Rep.{0} k Q) (c : Q) (a : A) :
    a ∈ fixedVectors A c ↔ A.ρ c a = a := sub_eq_zero

def regularMap (A : Rep.{0} k Q) (c : Q) (l : V →ₗ[k] fixedVectors A c) :
    cofree k Q V ⟶ A where
  hom'.toLinearMap := (∑ g : Q,
    (A.ρ g⁻¹).comp (((fixedVectors A c).subtype.comp l).comp (LinearMap.proj g)))
  hom'.isIntertwining' g := by
    ext f
    let w : Q → V := f
    change (∑ t : Q, (A.ρ t⁻¹).comp (((fixedVectors A c).subtype.comp l).comp (LinearMap.proj t)))
      (fun r => f (r*g)) = A.ρ g ((∑ t : Q,
        (A.ρ t⁻¹).comp (((fixedVectors A c).subtype.comp l).comp (LinearMap.proj t))) w)
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply,
      map_sum]
    let a (x : Q) := A.ρ g (A.ρ x⁻¹ (l (f x)))
    calc
      _ = ∑ t : Q, a (t*g) := by
        apply Finset.sum_congr rfl
        intro t _
        change A.ρ t⁻¹ _ = A.ρ g (A.ρ (t*g)⁻¹ _)
        rw [← mul_apply_eq_comp, ← map_mul]
        simp
      _ = _ := Function.Bijective.sum_comp (Group.mulRight_bijective g) a

theorem regularMap_apply (A : Rep.{0} k Q) (c : Q) (l : V →ₗ[k] fixedVectors A c)
    (f : cofree k Q V) :
    (regularMap A c l).hom f = ∑ t : Q, (A.ρ t⁻¹) (l (f t)) := by
  change (∑ t : Q, (A.ρ t⁻¹).comp (((fixedVectors A c).subtype.comp l).comp (LinearMap.proj t))) (show Q → V from f) = _
  rw [LinearMap.sum_apply]
  rfl

theorem regularMap_fixed (A : Rep.{0} k Q) (c : Q) (hc : c ∈ center Q)
    (l : V →ₗ[k] fixedVectors A c) (f : cofree k Q V) :
    A.ρ c ((regularMap A c l).hom f) = (regularMap A c l).hom f := by
  rw [regularMap_apply, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  have he := congrArg (fun T : Module.End k A => T ((l (f t)).val))
    ((Commute.map (show Commute c t⁻¹ from (mem_center_iff.mp hc t⁻¹).symm) A.ρ).eq)
  exact he.trans (congrArg (A.ρ t⁻¹) ((fixedVectors_iff A c _).mp (l (f t)).property))

theorem regularMap_delta (A : Rep.{0} k Q) (c : Q) (l : V →ₗ[k] fixedVectors A c) (v : V)
    [DecidableEq Q] :
    (regularMap A c l).hom (fun x => if x = 1 then v else 0) = l v := by
  erw [regularMap_apply]
  classical
  calc
    _ = ∑ t : Q, if t = 1 then (l v).val else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t = 1 <;> simp [h]
    _ = _ := by simp

def restrictedRegular (A : Rep.{0} k Q) (c : Q) (i : A ⟶ cofree k Q V) :
    (V →ₗ[k] fixedVectors A c) →ₗ[k] (A →ₗ[k] A) where
  toFun l := (regularMap A c l).hom.toLinearMap.comp i.hom.toLinearMap
  map_add' l m := by
    ext a
    change (regularMap A c (l+m)).hom (i.hom a) = (regularMap A c l).hom (i.hom a) + (regularMap A c m).hom (i.hom a)
    simp only [regularMap_apply, LinearMap.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
  map_smul' r l := by
    ext a
    change (regularMap A c (r • l)).hom (i.hom a) = r • (regularMap A c l).hom (i.hom a)
    simp only [regularMap_apply, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
      map_smul, ← Finset.smul_sum]

def fixedAmbientEquiv {P : Type} [Group P] (W : Subgroup P) [W.Normal] (c : P ⧸ W) :
    fixedVectors (relativeRepresentation W 2) c ≃ fixedKernel W c := by
  let A := relativeRepresentation W 2
  let f (v : fixedVectors A c) : fixedKernel W c :=
    ⟨v.val.toMul.val,⟨v.val.toMul,(fixedVectors_iff A c _).mp v.property,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : fixedKernel W c => z.val) h
  · rintro ⟨_,⟨w,hw,rfl⟩⟩
    exact ⟨⟨Additive.ofMul w,(fixedVectors_iff A c _).mpr hw⟩,rfl⟩

private theorem card2 (M : Type) [AddCommGroup M] [Module (ZMod 2) M]
    [FiniteDimensional (ZMod 2) M] : Nat.card M = 2 ^ finrank (ZMod 2) M := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

theorem cofree_cocycle_count {P : Type} [Group P] [Finite P]
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W) [Fintype (P ⧸ W)]
    (c : P ⧸ W) (hc : c ∈ center (P ⧸ W)) (hc1 : c ≠ 1) (hc2 : c^2 = 1)
    {X : Type} [AddCommGroup X] [Module (ZMod 2) X] [FiniteDimensional (ZMod 2) X]
    (i : relativeRepresentation W 2 ⟶ cofree (ZMod 2) (P ⧸ W) X) :
    letI := fixedKernel_normal W c hc
    (Nat.card (fixedKernel W c)) ^ finrank (ZMod 2) X *
        Nat.card (kernelCocycles 2 W (fixedKernel W c)) ≤
      Nat.card (relativeGroup (fixedKernel W c) 2) *
        Nat.card (LinearMap.ker (restrictedRegular (relativeRepresentation W 2) c i)) := by
  let A := relativeRepresentation W 2
  let K := fixedKernel W c
  letI : K.Normal := fixedKernel_normal W c hc
  let R := restrictedRegular A c i
  let par := X →ₗ[ZMod 2] fixedVectors A c
  have hparams : Nat.card par = Nat.card K ^ finrank (ZMod 2) X := by
    change Nat.card (X →ₗ[ZMod 2] fixedVectors A c) = _
    rw [← Nat.card_congr (fixedAmbientEquiv W c),card2,card2,Module.finrank_linearMap,← pow_mul]
    rw [Nat.mul_comm]
  have hrank : Nat.card (LinearMap.range R) * Nat.card (LinearMap.ker R) = Nat.card par := by
    rw [card2,card2,card2,← pow_add,R.finrank_range_add_finrank_ker]
  let incl (f : LinearMap.range R) : throughCofree W c i := by
    refine ⟨fun w => (f.val (Additive.ofMul w)).toMul.val,?_⟩
    obtain ⟨l,hl⟩ := f.property
    exact ⟨⟨regularMap A c l, regularMap_fixed A c hc l⟩, funext fun w =>
      congrArg (fun t : A →ₗ[ZMod 2] A => (t (Additive.ofMul w)).toMul.val) hl⟩
  have hi : Function.Injective incl := by
    intro a b e
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (congrFun (congrArg Subtype.val e) x.toMul)
  have hin := Nat.card_le_card_of_injective incl hi
  have hb := (Nat.mul_le_mul_right (Nat.card (kernelCocycles 2 W K)) hin).trans
    (cofree_inflated_order W hW c hc hc1 hc2 i)
  change Nat.card K ^ finrank (ZMod 2) X * _ ≤ _ * Nat.card (LinearMap.ker R)
  rw [← hparams,← hrank, Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ hb

end
end MannPeriodic.TwoNormalCount

namespace MannPeriodic.TwoNormalFirstCase
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction
open MannPeriodic.TwoNormalLifts MannPeriodic.TwoNormalCount
noncomputable section

theorem cofree_cyclic {k Q V : Type} [Field k] [Group Q] [Fintype Q]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (hV : finrank k V = 1) :
    ∃ y : cofree k Q V, y ≠ 0 ∧
      Submodule.span k (Set.range (fun g => (cofree k Q V).ρ g y)) = ⊤ := by
  classical
  let F := cofree k Q V
  letI : Nontrivial V := Module.finrank_pos_iff.mp (hV ▸ Nat.zero_lt_one)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let y : F := fun x => if x=1 then v else 0
  have hv' : Submodule.span k ({v} : Set V) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hV.symm)
  let S := Submodule.span k (Set.range (fun g => F.ρ g y))
  refine ⟨y,fun h => hv (by simpa [y] using! congrFun h 1),top_unique ?_⟩
  intro f _
  have aux (g : Q) : (fun x : Q => if x=g then f g else 0) ∈ S := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (show f g ∈ Submodule.span k ({v}:Set V) by rw [hv']; trivial)
    have h := S.smul_mem a (Submodule.subset_span (Set.mem_range_self g⁻¹))
    have e : a • (F.ρ g⁻¹ y) = (fun x : Q => if x=g then f g else 0) := by
      funext x
      change a • (if x*g⁻¹=1 then v else 0) = _
      simp only [mul_inv_eq_one]
      split_ifs <;> simp_all
    exact e ▸ h
  have hf : (∑ g : Q, (fun x : Q => if x=g then f g else 0)) = f := by
    funext x
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ h; simp [Ne.symm h]
    · simp
  rw [← hf]
  exact S.sum_mem (fun g _ => aux g)

theorem spanning_derivation {k Q : Type} [Field k] [Group Q] {B F : Rep.{0} k Q}
    [FiniteDimensional k B] [FiniteDimensional k F] (j : B ⟶ F)
    (hj : Function.Injective j.hom) (hd : finrank k B + 1 = finrank k F)
    (y : F) (hy : y ≠ 0) (hgen : Submodule.span k (Set.range fun g => F.ρ g y) = ⊤)
    (hm : ∀ g, F.ρ g y - y ∈ LinearMap.range j.hom.toLinearMap) :
    ∃ z : cocycles₁ B, Submodule.span k (Set.range (fun g => z g)) = ⊤ := by
  classical
  choose v hv using hm
  change ∀ g, j.hom (v g) = _ at hv
  let z : cocycles₁ B := ⟨v,(mem_cocycles₁_iff _).mpr (fun g h => by
    apply hj
    rw [map_add, Rep.hom_comm_apply, hv, hv, hv, map_sub, map_mul]
    change F.ρ g (F.ρ h y) - y = F.ρ g (F.ρ h y) - F.ρ g y + (F.ρ g y - y)
    abel)⟩
  let T := Submodule.span k (Set.range v)
  let S := T.map j.hom.toLinearMap
  let L := Submodule.span k ({y} : Set F)
  have hg : S ⊔ L = ⊤ := by
    rw [← hgen]
    apply le_antisymm (hgen ▸ le_top)
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    have hvS : F.ρ g y-y ∈ S := ⟨v g,Submodule.subset_span (Set.mem_range_self g),hv g⟩
    simpa only [sub_add_cancel] using! (S ⊔ L).add_mem (Submodule.mem_sup_left hvS)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
  have hh := S.finrank_sup_add_finrank_inf_eq L
  rw [hg, finrank_top, finrank_span_singleton hy] at hh
  have hST : finrank k S ≤ finrank k T := Submodule.finrank_map_le _ _
  refine ⟨z,Submodule.eq_top_of_finrank_eq ?_⟩
  change finrank k T = finrank k B
  have := Submodule.finrank_le T
  omega

theorem spanning_of_codimension_one {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Fintype Q]
    (hQ : IsPGroup p Q) (B : Rep.{0} (ZMod p) Q) [FiniteDimensional (ZMod p) B]
    (hB : finrank (ZMod p) B + 1 = Nat.card Q) (hfix : finrank (ZMod p) B.ρ.invariants = 1) :
    ∃ z : cocycles₁ B, Submodule.span (ZMod p) (Set.range (fun g => z g)) = ⊤ := by
  classical
  let k := ZMod p
  let F := cofree k Q B.ρ.invariants
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (Q → B.ρ.invariants))
  have hF : finrank k F = Nat.card Q := by
    change finrank (ZMod p) (Q → B.ρ.invariants) = _
    simp [Module.finrank_pi_fintype,hfix,Nat.card_eq_fintype_card]
  obtain ⟨j,hj⟩ := exists_cofree_embedding hQ B
  let C := quotientRange j
  letI : FiniteDimensional k C :=
    inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range j.hom.toLinearMap))
  let π := quotientRangeMap j
  have hd := (LinearMap.range j.hom.toLinearMap).finrank_quotient_add_finrank
  have hR := LinearMap.finrank_range_of_inj (show Function.Injective j.hom.toLinearMap from hj)
  change finrank k C + finrank k (LinearMap.range j.hom.toLinearMap) = finrank k F at hd
  rw [hR,hF,← hB] at hd
  have hC : finrank k C = 1 := by omega
  have htriv := SquareZero.invariants_top_of_finrank_one hQ C hC
  obtain ⟨y,hy,hgen⟩ := cofree_cyclic (Q := Q) hfix
  apply spanning_derivation j hj (hB.trans hF.symm) y hy hgen
  intro g
  rw [quotientRangeMap_exact j]
  change π.hom (F.ρ g y-y) = 0
  have hv : π.hom y ∈ C.ρ.invariants := htriv ▸ trivial
  rw [map_sub,Rep.hom_comm_apply,hv g,sub_self]

variable {k Q V : Type} [Field k] [Group Q] [Fintype Q] [AddCommGroup V] [Module k V]

def factoredRegular {A : Rep.{0} k Q} (c : Q) (i : A ⟶ cofree k Q V)
    (l : LinearMap.ker (restrictedRegular A c i)) : quotientRange i ⟶ A := by
  let b := regularMap A c l.val
  let π := quotientRangeMap i
  have hbi : LinearMap.range i.hom.toLinearMap ≤ LinearMap.ker b.hom.toLinearMap := by
    rintro _ ⟨a,rfl⟩
    exact LinearMap.congr_fun (show restrictedRegular A c i l.val = 0 from l.property) a
  let f := (LinearMap.range i.hom.toLinearMap).liftQ b.hom.toLinearMap hbi
  refine {hom'.toLinearMap := f, hom'.isIntertwining' := fun g => ?_}
  ext z
  obtain ⟨x,rfl⟩ := quotientRangeMap_surjective i z
  change f ((quotientRange i).ρ g (π.hom x)) = A.ρ g (f (π.hom x))
  rw [← Rep.hom_comm_apply]
  exact Rep.hom_comm_apply b g x

theorem factoredRegular_fixed {A : Rep.{0} k Q} (c : Q) (hc : c ∈ center Q)
    (i : A ⟶ cofree k Q V) (l : LinearMap.ker (restrictedRegular A c i)) (x : quotientRange i) :
    A.ρ c ((factoredRegular c i l).hom x) = (factoredRegular c i l).hom x := by
  obtain ⟨v,rfl⟩ := quotientRangeMap_surjective i x
  exact regularMap_fixed A c hc l.val v

theorem kernel_bound_of_spanning {P : Type} [Group P]
    (W : Subgroup P) [W.Normal] [Fintype (P ⧸ W)] (c : P ⧸ W) (hc : c ∈ center (P ⧸ W))
    {X : Type} [AddCommGroup X] [Module (ZMod 2) X]
    (i : relativeRepresentation W 2 ⟶ cofree (ZMod 2) (P ⧸ W) X)
    (z : cocycles₁ (quotientRange i))
    (hspan : Submodule.span (ZMod 2) (Set.range (fun g => z g)) = ⊤)
    [Finite P] :
    Nat.card (LinearMap.ker (restrictedRegular (relativeRepresentation W 2) c i)) ≤
      Nat.card (kernelCocycles 2 W (fixedKernel W c)) := by
  classical
  let k := ZMod 2
  let A := relativeRepresentation W 2
  let B := quotientRange i
  let R := restrictedRegular A c i
  let toCoc (l : LinearMap.ker R) : kernelCocycles 2 W (fixedKernel W c) := by
    let a := mapCocycles (factoredRegular c i l) z
    let val (g : P ⧸ W) : elementaryCenter W 2 := Additive.toMul (a g)
    let d : cocycles (quotientAction W 2) :=
      ⟨val, fun g h => by
        have e := (mem_cocycles₁_iff _).mp a.property g h
        change val (g*h) = quotientAction W 2 g (val h) * val g at e
        rw [e,mul_comm]⟩
    exact ⟨d,fun g => ⟨(a g).toMul,factoredRegular_fixed c hc i l (z g),rfl⟩⟩
  apply Nat.card_le_card_of_injective toCoc
  intro l m e
  have he : (factoredRegular c i l).hom.toLinearMap = (factoredRegular c i m).hom.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.eqOn_span (s := Set.range (fun g => z g)) _ (hspan ▸ Submodule.mem_top (x := x))
    rintro _ ⟨g,rfl⟩
    exact congrArg (fun d : kernelCocycles 2 W (fixedKernel W c) => Additive.ofMul (d.val.val g)) e
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [← regularMap_delta A c l.val v,← regularMap_delta A c m.val v]
  exact LinearMap.congr_fun he ((quotientRangeMap i).hom (fun q => if q=1 then v else 0))

private theorem square_fixed_bound {Q : Type} [Group Q] (A : Rep.{0} (ZMod 2) Q)
    [FiniteDimensional (ZMod 2) A] (c : Q) (hc : c^2 = 1) :
    finrank (ZMod 2) A ≤ 2 * finrank (ZMod 2) (fixedVectors A c) := by
  let M := A.ρ c - 1
  have hcc : c*c = 1 := (pow_two c).symm.trans hc
  have hn (v : A) : -v = v := neg_eq_of_add_eq_zero_left (by
    rw [← two_nsmul]; exact ZModModule.char_nsmul_eq_zero 2 v)
  have hr : LinearMap.range M ≤ LinearMap.ker M := by
    rintro _ ⟨x,rfl⟩
    apply sub_eq_zero.mpr
    change A.ρ c (A.ρ c x - x) = A.ρ c x - x
    rw [map_sub,← mul_apply_eq_comp,← map_mul,hcc,map_one,one_apply_eq_self]
    simp only [sub_eq_add_neg,hn,add_comm]
  have h := M.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_mono hr
  change finrank (ZMod 2) A ≤ 2 * finrank (ZMod 2) (LinearMap.ker M)
  omega

private theorem card2 (M : Type) [AddCommGroup M] [Module (ZMod 2) M]
    [FiniteDimensional (ZMod 2) M] : Nat.card M = 2 ^ finrank (ZMod 2) M := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]

theorem normal_q_add_one_witness {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    (hU : elementaryCenter (⊤ : Subgroup P) 2 ≤ W) (hΦ : W ≤ frattini P)
    (hne : W ≠ ⊥) (hnc : ¬ IsCyclic (P ⧸ W))
    (hdim : finrank (ZMod 2) (relativeRepresentation W 2) = Nat.card (P ⧸ W) + 1) :
    ∃ D : Subgroup (MulAut P), D ≤ TwoRankGeometry.headSocleKernel 2 P ∧
      IsElementaryAt 2 D ∧ Nat.card W ≤ Nat.card D := by
  classical
  by_contra! drop
  let k := ZMod 2
  let Q := P ⧸ W
  letI := Fintype.ofFinite Q
  let q := Nat.card Q
  let A := relativeRepresentation W 2
  obtain ⟨h1,hu,_⟩ := TwoRankGeometry.normal_Frattini_kernel_drop hP W hW hU hΦ hne hnc drop
  change finrank k A.ρ.invariants = 2 at hu
  change finrank k (H1 A) = 1 at h1
  change finrank k A = q+1 at hdim
  let F := cofree k Q A.ρ.invariants
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (Q → A.ρ.invariants))
  have hF : finrank k F = q * 2 := by
    change finrank k (Q → A.ρ.invariants) = Nat.card Q * 2
    simp [Module.finrank_pi_fintype,hu,Nat.card_eq_fintype_card]
  obtain ⟨i,hi⟩ := exists_cofree_embedding (hP.to_quotient W) A
  let B := quotientRange i
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap))
  have hB : finrank k B + 1 = q := by
    have h := (LinearMap.range i.hom.toLinearMap).finrank_quotient_add_finrank
    change finrank k B + finrank k (LinearMap.range i.hom.toLinearMap) = finrank k F at h
    rw [LinearMap.finrank_range_of_inj hi,hdim,hF] at h
    omega
  have hfix : finrank k B.ρ.invariants = 1 := by
    have h := fixedEuler (B := F) (C := B) i (quotientRangeMap i) hi
      (quotientRangeMap_surjective i) (quotientRangeMap_exact i) cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := Q) (X := A.ρ.invariants)).finrank_eq, h1, hu] at h
    omega
  obtain ⟨z,hz⟩ := spanning_of_codimension_one (hP.to_quotient W) B hB hfix
  letI : Nontrivial Q := not_subsingleton_iff_nontrivial.mp (fun h => hnc inferInstance)
  obtain ⟨c,_,hc,hord⟩ := UniqueMaximum.exists_central_prime_order 2 (hP.to_quotient W)
    (⊤ : Subgroup Q) top_ne_bot
  have hc1 : c ≠ 1 := fun h => by simp [h] at hord
  have hc2 : c^2=1 := hord ▸ pow_orderOf_eq_one c
  let K := fixedKernel W c
  letI : K.Normal := fixedKernel_normal W c hc
  have hKU : elementaryCenter (⊤ : Subgroup P) 2 ≤ K := by
    intro a ha
    let v := (relativeInvariantsEquiv W 2 hU).symm ⟨a,ha⟩
    exact ⟨v.val.toMul,v.property c,rfl⟩
  have hKW : K ≤ W := (fixedKernel_le W c).trans (elementaryCenter_le W 2)
  have ht := drop (relativeGroup K 2) (TwoRankGeometry.relative_in_kernel K hKU (hKW.trans hΦ))
    (RankDropGeometry.elementary_relative K)
  have hker := kernel_bound_of_spanning W c hc i z hz
  have hcount := cofree_cocycle_count W hW c hc hc1 hc2 i
  change Nat.card K ^ finrank k A.ρ.invariants * Nat.card (kernelCocycles 2 W K) ≤
    Nat.card (relativeGroup K 2) * _ at hcount
  rw [hu] at hcount
  have hk : Nat.card K ^ 2 ≤ Nat.card (relativeGroup K 2) :=
    Nat.le_of_mul_le_mul_right (hcount.trans (Nat.mul_le_mul_left _ hker)) Nat.card_pos
  have hcardK : Nat.card K = 2 ^ finrank k (fixedVectors A c) :=
    (Nat.card_congr (fixedAmbientEquiv W c)).symm.trans (card2 _)
  have hf := square_fixed_bound A c hc2
  have hw : Nat.card W ≤ Nat.card K ^ 2 := by
    rw [RankDropGeometry.card_coefficient W hW,hcardK,←pow_mul,Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) hf
  exact (not_lt_of_ge (hw.trans hk)) ht

theorem normal_drop_only_q_add_two {P : Type} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (W : Subgroup P) [W.Normal] (hW : IsElementaryAt 2 W)
    (hU : elementaryCenter (⊤ : Subgroup P) 2 ≤ W) (hΦ : W ≤ frattini P)
    (hne : W ≠ ⊥) (hnc : ¬ IsCyclic (P ⧸ W)) (hdrop : TwoRankGeometry.kernelDrop 2 W) :
    finrank (ZMod 2) (relativeRepresentation W 2) = Nat.card (P ⧸ W) + 2 := by
  obtain ⟨_,_,h | h⟩ := TwoRankGeometry.normal_Frattini_kernel_drop hP W hW hU hΦ hne hnc hdrop
  · obtain ⟨D,hK,he,hlen⟩ := normal_q_add_one_witness hP W hW hU hΦ hne hnc h
    exact False.elim ((not_lt_of_ge hlen) (hdrop D hK he))
  · exact h

end
end MannPeriodic.TwoNormalFirstCase

namespace MannPeriodic.TwoFixedCoefficients
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.RelativeCocycles MannOdd.Restriction
open MannPeriodic.TwoNormalLifts MannPeriodic.TwoNormalCount
noncomputable section
variable {k Q : Type} [Field k] [Group Q]

def fixedRep (A : Rep.{0} k Q) (c : Q) (hc : c ∈ center Q) : Rep.{0} k Q :=
  Rep.of (X := fixedVectors A c) {
    toFun g := (A.ρ g).restrict (by
      intro v hv
      apply (fixedVectors_iff A c _).mpr
      have comm := (Commute.map (show Commute c g from (mem_center_iff.mp hc g).symm) A.ρ).eq
      exact (DFunLike.congr_fun comm v).trans
        (congrArg (A.ρ g) ((fixedVectors_iff A c v).mp hv)))
    map_one' := by ext v; change A.ρ 1 v.val = v.val; rw [map_one]; rfl
    map_mul' := by intro g h; ext v; change A.ρ (g*h) v.val = A.ρ g (A.ρ h v.val); rw [map_mul]; rfl }

theorem fixedRep_c (A : Rep.{0} k Q) (c : Q) (hc : c ∈ center Q) : (fixedRep A c hc).ρ c = 1 := by
  apply LinearMap.ext
  intro v
  exact Subtype.ext ((fixedVectors_iff A c _).mp v.property)

def descended (A : Rep.{0} k Q) (c : Q) (hc : c ∈ center Q) [(zpowers c).Normal] :
    Rep k (Q ⧸ zpowers c) :=
  Rep.of (QuotientGroup.lift (zpowers c) (fixedRep A c hc).ρ
    (zpowers_le.mpr (show (fixedRep A c hc).ρ c = 1 from fixedRep_c A c hc)))

def nativeEquiv {P : Type} [Group P] (W : Subgroup P) [W.Normal]
    (c : P ⧸ W) (hc : c ∈ center (P ⧸ W)) :
    kernelCocycles 2 W (fixedKernel W c) ≃ cocycles₁ (fixedRep (relativeRepresentation W 2) c hc) := by
  let A := relativeRepresentation W 2
  let K := fixedRep A c hc
  let f (d : kernelCocycles 2 W (fixedKernel W c)) (g : P ⧸ W) : K := by
    refine ⟨Additive.ofMul (d.val.val g), (fixedVectors_iff A c _).mpr ?_⟩
    obtain ⟨w,hw,he⟩ := d.property g
    have eq : w = d.val.val g := Subtype.ext he
    exact eq ▸ (show quotientAction W 2 c w = w from hw)
  let fromNative (z : cocycles₁ K) : kernelCocycles 2 W (fixedKernel W c) := by
    let v (g : P ⧸ W) : elementaryCenter W 2 := (z g).val.toMul
    let d : cocycles (quotientAction W 2) := ⟨v,fun g h => by
      have e := congrArg Subtype.val ((mem_cocycles₁_iff _).mp z.property g h)
      change v (g*h) = quotientAction W 2 g (v h) * v g at e
      rw [e,mul_comm]⟩
    exact ⟨d,fun g => ⟨v g,(fixedVectors_iff A c _).mp (z g).property,rfl⟩⟩
  refine ⟨fun d => ⟨f d, (mem_cocycles₁_iff _).mpr (fun g h => ?_)⟩,fromNative,
    fun _ => rfl,fun _ => rfl⟩
  apply Subtype.ext
  change d.val.val (g*h) = quotientAction W 2 g (d.val.val h) * d.val.val g
  rw [cocycle_mul,mul_comm]

end
end MannPeriodic.TwoFixedCoefficients

namespace MannPeriodic.TwoIndexTwoPresentation
open CategoryTheory Module groupCohomology Subgroup MannOdd
open MannOdd.Transport MannOdd.RelativeCocycles MannOdd.Restriction
open MannPeriodic.TwoNormalLifts MannPeriodic.TwoNormalCount
open MannPeriodic.TwoNormalFirstCase MannPeriodic.TwoFixedCoefficients
noncomputable section

theorem cyclic_vector_stabilizer {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup 2 Q)
    (A : Rep.{0} (ZMod 2) Q) [FiniteDimensional (ZMod 2) A] (hA : finrank (ZMod 2) A = 2)
    (y : A) (hgen : Submodule.span (ZMod 2) (Set.range fun g => A.ρ g y) = ⊤) :
    ∃ L : Subgroup Q, L.Normal ∧ L.index = 2 ∧ ∀ g, g ∈ L ↔ A.ρ g y = y := by
  classical
  let k := ZMod 2
  obtain ⟨v,hv⟩ := ElementaryQuotients.exists_nonzero_invariant hQ A (by omega)
  let I := Submodule.span k ({v.val} : Set A)
  have hI : finrank k I = 1 := finrank_span_singleton hv
  let U := Rep.trivial k Q k
  let j : U ⟶ A := {
    hom'.toLinearMap := (LinearMap.toSpanSingleton k A v.val)
    hom'.isIntertwining' := fun g => by

      apply LinearMap.ext
      intro a
      change a • v.val = A.ρ g (a • v.val)
      rw [map_smul,v.property] }
  let C := quotientRange j
  letI : FiniteDimensional k C := inferInstanceAs (FiniteDimensional k (A ⧸ LinearMap.range j.hom.toLinearMap))
  have hr : LinearMap.range j.hom.toLinearMap = I := LinearMap.span_singleton_eq_range k A v.val |>.symm
  have hdim := (LinearMap.range j.hom.toLinearMap).finrank_quotient_add_finrank
  change finrank k C + finrank k (LinearMap.range j.hom.toLinearMap) = finrank k A at hdim
  rw [hr,hI,hA] at hdim
  have hc := SquareZero.invariants_top_of_finrank_one hQ C (show finrank k C = 1 by omega)
  let π := quotientRangeMap j
  have hmov (g : Q) : A.ρ g y - y ∈ I := by
    rw [← hr, quotientRangeMap_exact]
    change π.hom (A.ρ g y - y) = 0
    have h : π.hom y ∈ C.ρ.invariants := hc ▸ trivial
    rw [map_sub,Rep.hom_comm_apply,h g,sub_self]
  have hfix (g : Q) (x : I) : A.ρ g x.val = x.val := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp x.property
    rw [← hr,map_smul,v.property]
  let χ : Q →* Multiplicative I := MonoidHom.mk' (fun g =>
    Multiplicative.ofAdd (⟨A.ρ g y - y,hmov g⟩ : I)) (by
      intro g h
      apply Subtype.ext
      change A.ρ (g*h) y-y = (A.ρ g y-y)+(A.ρ h y-y)
      have e := hfix g ⟨A.ρ h y-y,hmov h⟩
      change A.ρ g (A.ρ h y-y) = _ at e
      change A.ρ g (A.ρ h y-y) = A.ρ h y-y at e
      rw [map_sub] at e
      rw [map_mul,mul_apply_eq_comp]
      rw [← e,add_comm]
      exact (sub_add_sub_cancel _ _ _).symm)
  have hk (g : Q) : g ∈ χ.ker ↔ A.ρ g y = y := by
    change (Multiplicative.ofAdd (⟨A.ρ g y-y,hmov g⟩ : I) = 1) ↔ _
    change (⟨A.ρ g y-y,hmov g⟩ : I) = 0 ↔ _
    rw [Subtype.ext_iff]
    exact sub_eq_zero
  have hn : χ.ker ≠ ⊤ := by
    intro ht
    have ha : ⊤ ≤ Submodule.span k ({y}:Set A) := by
      rw [← hgen]
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      change A.ρ g y ∈ _
      rw [(hk g).mp (ht ▸ Subgroup.mem_top g)]
      exact Submodule.mem_span_singleton_self y
    have htop := top_unique ha
    by_cases hy : y=0
    · rw [hy,Submodule.span_zero_singleton] at htop
      have e := congrArg (fun T : Submodule k A => finrank k T) htop
      simp [hA,k] at e
    · have e := finrank_span_singleton (K := k) hy
      rw [htop,finrank_top,hA] at e
      omega
  have hcard : Nat.card (Multiplicative I) = 2 := by
    change Nat.card I = _
    rw [Module.natCard_eq_pow_finrank (K := k),show Nat.card k = 2 from Nat.card_zmod 2,hI,pow_one]
  have hlow : 1 < χ.ker.index := Subgroup.one_lt_index_of_ne_top hn
  letI : Finite I := Module.finite_of_finite (ZMod 2) (M := I)
  letI : Finite (Multiplicative I) := inferInstanceAs (Finite I)
  have hhi : χ.ker.index ≤ 2 := by
    rw [Subgroup.index_ker]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hcard
  exact ⟨χ.ker,inferInstance,by omega,hk⟩

private theorem span_one_le {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (v : V) : finrank k (Submodule.span k ({v}:Set V)) ≤ 1 := by
  by_cases h : v=0
  · rw [h,Submodule.span_zero_singleton,finrank_bot]; decide
  · exact (finrank_span_singleton h).le

theorem spanning_subgroup_derivation {k Q : Type} [Field k] [Group Q] {B F : Rep.{0} k Q}
    [FiniteDimensional k B] [FiniteDimensional k F] (j : B ⟶ F)
    (hj : Function.Injective j.hom) (hd : finrank k B + 2 = finrank k F)
    (y : F) (hgen : Submodule.span k (Set.range fun g => F.ρ g y) = ⊤)
    (L : Subgroup Q) (hidx : L.index = 2)
    (hm : ∀ l : L, F.ρ l.val y - y ∈ LinearMap.range j.hom.toLinearMap) :
    ∃ z : cocycles₁ (restrictRep L.subtype B),
      Submodule.span k (Set.range (fun t : Q × L => B.ρ t.1 (z t.2))) = ⊤ := by
  classical
  choose v hv using hm
  change ∀ g, j.hom (v g) = _ at hv
  let z : cocycles₁ (restrictRep L.subtype B) := ⟨v,(mem_cocycles₁_iff _).mpr (fun g h => by
    apply hj
    change j.hom (v (g*h)) = j.hom (B.ρ g.val (v h)+v g)
    rw [map_add, Rep.hom_comm_apply, hv, hv, hv, map_sub, Subgroup.coe_mul, map_mul]
    change F.ρ g.val (F.ρ h.val y) - y = F.ρ g.val (F.ρ h.val y) - F.ρ g.val y + (F.ρ g.val y - y)
    abel)⟩
  let T := Submodule.span k (Set.range (fun t : Q × L => B.ρ t.1 (v t.2)))
  let S := T.map j.hom.toLinearMap
  have ht : L ≠ ⊤ := by intro e; simp [e] at hidx
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_lt (show L < (⊤ : Subgroup Q) from lt_top_iff_ne_top.mpr ht)
  let L₁ := Submodule.span k ({y}:Set F)
  let L₂ := Submodule.span k ({F.ρ x y}:Set F)
  let U := L₁ ⊔ L₂
  have hk (r : Q) (l : L) : F.ρ (r*l.val) y - F.ρ r y ∈ S := by
    refine ⟨B.ρ r (v l),Submodule.subset_span (Set.mem_range_self (r,l)),?_⟩
    erw [Rep.hom_comm_apply,hv,map_sub,map_mul,mul_apply_eq_comp]
  have htop : S ⊔ U = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    by_cases hg : g ∈ L
    · have hmem : F.ρ g y-y ∈ S := by simpa using! hk 1 ⟨g,hg⟩
      have hy : y ∈ U := Submodule.mem_sup_left (Submodule.mem_span_singleton_self y)
      simpa only [sub_add_cancel] using! (S⊔U).add_mem (Submodule.mem_sup_left hmem) (Submodule.mem_sup_right hy)
    · have hxl : x⁻¹*g ∈ L := (Subgroup.mul_mem_iff_of_index_two hidx).mpr
        ⟨fun a => (hx (L.inv_mem_iff.mp a)).elim, fun a => (hg a).elim⟩
      have hmem : F.ρ g y-F.ρ x y ∈ S := by simpa using! hk x ⟨x⁻¹*g,hxl⟩
      have hy : F.ρ x y ∈ U := Submodule.mem_sup_right (Submodule.mem_span_singleton_self (F.ρ x y))
      simpa only [sub_add_cancel] using! (S⊔U).add_mem (Submodule.mem_sup_left hmem) (Submodule.mem_sup_right hy)
  have u₁ : finrank k L₁ ≤ 1 := span_one_le y
  have u₂ : finrank k L₂ ≤ 1 := span_one_le (F.ρ x y)
  have u := L₁.finrank_sup_add_finrank_inf_eq L₂
  have su := S.finrank_sup_add_finrank_inf_eq U
  rw [htop,finrank_top] at su
  have hs : finrank k S ≤ finrank k T := Submodule.finrank_map_le _ _
  have ht' := Submodule.finrank_le T
  refine ⟨z, Submodule.eq_top_of_finrank_eq ?_⟩
  change finrank k T = finrank k B
  change finrank k U + _ = _ at u
  omega

theorem kernel_bound_on_subgroup {P : Type} [Group P] [Finite P]
    (W : Subgroup P) [W.Normal] [Fintype (P ⧸ W)] (c : P ⧸ W) (hc : c ∈ center (P ⧸ W))
    {X : Type} [AddCommGroup X] [Module (ZMod 2) X]
    (i : relativeRepresentation W 2 ⟶ cofree (ZMod 2) (P ⧸ W) X) (L : Subgroup (P ⧸ W))
    (z : cocycles₁ (restrictRep L.subtype (quotientRange i)))
    (hspan : Submodule.span (ZMod 2)
      (Set.range (fun t : (P ⧸ W) × L => (quotientRange i).ρ t.1 (z t.2))) = ⊤) :
    Nat.card (LinearMap.ker (restrictedRegular (relativeRepresentation W 2) c i)) ≤
      Nat.card (cocycles₁ (restrictRep L.subtype (fixedRep (relativeRepresentation W 2) c hc))) := by
  classical
  let k := ZMod 2
  let A := relativeRepresentation W 2
  let B := quotientRange i
  let K := fixedRep A c hc
  let R := restrictedRegular A c i
  let m (l : LinearMap.ker R) : B ⟶ K := {
    hom'.toLinearMap := ((factoredRegular c i l).hom.toLinearMap.codRestrict (fixedVectors A c)
      (fun x => (fixedVectors_iff A c _).mpr (factoredRegular_fixed c hc i l x)))
    hom'.isIntertwining' := fun g => by

      apply LinearMap.ext
      intro x
      exact Subtype.ext (Rep.hom_comm_apply (factoredRegular c i l) g x) }
  let f (l : LinearMap.ker R) := mapCocycles (restrictHom L.subtype (m l)) z
  letI : Finite K := inferInstanceAs (Finite (fixedVectors A c))
  letI : Finite (restrictRep L.subtype K) := inferInstanceAs (Finite K)
  apply Nat.card_le_card_of_injective f
  intro a b e
  have he : (factoredRegular c i a).hom.toLinearMap = (factoredRegular c i b).hom.toLinearMap := by
    apply LinearMap.ext_on_range hspan
    rintro ⟨g,l⟩
    change (factoredRegular c i a).hom (B.ρ g (z l)) = (factoredRegular c i b).hom (B.ρ g (z l))
    rw [Rep.hom_comm_apply,Rep.hom_comm_apply]
    exact congrArg (A.ρ g)
      (congrArg (fun t : cocycles₁ (restrictRep L.subtype K) => (t l).val) e)
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [← regularMap_delta A c a.val v,← regularMap_delta A c b.val v]
  exact LinearMap.congr_fun he ((quotientRangeMap i).hom (fun q => if q=1 then v else 0))

variable {Q : Type} [Group Q] [Fintype Q]

structure SecondPresentation (A : Rep.{0} (ZMod 2) Q) where
  i : A ⟶ cofree (ZMod 2) Q A.ρ.invariants
  inj : Function.Injective i.hom
  j : quotientRange i ⟶ cofree (ZMod 2) Q (quotientRange i).ρ.invariants
  j_inj : Function.Injective j.hom
  source_rank : finrank (ZMod 2) A.ρ.invariants = 2
  target_rank : finrank (ZMod 2) (quotientRange i).ρ.invariants = 1
  codim : finrank (ZMod 2) (quotientRange i) + 2 = Nat.card Q
  sub : Subgroup Q
  normal : sub.Normal
  index : sub.index = 2
  trivial_restriction : ∀ l : sub, ∀ x : quotientRange j, (quotientRange j).ρ l.val x = x
  spanning : ∃ z : cocycles₁ (restrictRep sub.subtype (quotientRange i)),
    Submodule.span (ZMod 2)
      (Set.range (fun t : Q × sub => (quotientRange i).ρ t.1 (z t.2))) = ⊤

theorem exists_second_presentation (hQ : IsPGroup 2 Q) (A : Rep.{0} (ZMod 2) Q)
    [FiniteDimensional (ZMod 2) A] (hu : finrank (ZMod 2) A.ρ.invariants = 2)
    (h1 : finrank (ZMod 2) (H1 A) = 1) (ht : finrank (ZMod 2) A = Nat.card Q + 2) :
    Nonempty (SecondPresentation A) := by
  classical
  let k := ZMod 2
  let F := cofree k Q A.ρ.invariants
  letI : FiniteDimensional k F := inferInstanceAs (FiniteDimensional k (Q → A.ρ.invariants))
  have hF : finrank k F = Nat.card Q * 2 := by
    change finrank (ZMod 2) (Q → A.ρ.invariants) = _
    simp [Module.finrank_pi_fintype,hu,Nat.card_eq_fintype_card]
  obtain ⟨i,hi⟩ := exists_cofree_embedding hQ A
  let B := quotientRange i
  letI : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap))
  have hB : finrank k B + 2 = Nat.card Q := by
    have h := (LinearMap.range i.hom.toLinearMap).finrank_quotient_add_finrank
    change finrank k B + finrank k (LinearMap.range i.hom.toLinearMap) = finrank k F at h
    rw [LinearMap.finrank_range_of_inj hi,ht,hF] at h
    omega
  have hfix : finrank k B.ρ.invariants = 1 := by
    have h := fixedEuler (B := F) (C := B) i (quotientRangeMap i) hi
      (quotientRangeMap_surjective i) (quotientRangeMap_exact i) cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := Q) (X := A.ρ.invariants)).finrank_eq,h1,hu] at h
    omega
  let E := cofree k Q B.ρ.invariants
  letI : FiniteDimensional k E := inferInstanceAs (FiniteDimensional k (Q → B.ρ.invariants))
  have hE : finrank k E = Nat.card Q := by
    change finrank k (Q → B.ρ.invariants) = _
    simp [Module.finrank_pi_fintype,hfix,Nat.card_eq_fintype_card]
  obtain ⟨j,hj⟩ := exists_cofree_embedding hQ B
  let D := quotientRange j
  letI : FiniteDimensional k D := inferInstanceAs (FiniteDimensional k (E ⧸ LinearMap.range j.hom.toLinearMap))
  let π := quotientRangeMap j
  have hD : finrank k D = 2 := by
    have h := (LinearMap.range j.hom.toLinearMap).finrank_quotient_add_finrank
    change finrank k D + finrank k (LinearMap.range j.hom.toLinearMap) = finrank k E at h
    rw [LinearMap.finrank_range_of_inj hj,hE] at h
    change finrank k D + finrank k B = Nat.card Q at h
    omega
  obtain ⟨y,_,hgen⟩ := cofree_cyclic (Q := Q) hfix
  have hgenD : Submodule.span k (Set.range (fun g => D.ρ g (π.hom y))) = ⊤ := by
    have h := congrArg (Submodule.map π.hom.toLinearMap) hgen
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,
      LinearMap.range_eq_top.mpr (quotientRangeMap_surjective j)] at h
    simpa only [Function.comp_def,Rep.hom_comm_apply] using! h
  obtain ⟨L,hN,hidx,hL⟩ := cyclic_vector_stabilizer hQ D hD (π.hom y) hgenD
  have hm (l : L) : E.ρ l.val y-y ∈ LinearMap.range j.hom.toLinearMap := by
    rw [quotientRangeMap_exact j]
    change π.hom (E.ρ l.val y-y) = 0
    rw [map_sub,Rep.hom_comm_apply,(hL _).mp l.property,sub_self]
  refine ⟨⟨i,hi,j,hj,hu,hfix,hB,L,hN,hidx,?_,
    spanning_subgroup_derivation j hj (hB.trans hE.symm) y hgen L hidx hm⟩⟩
  intro l x
  have e : D.ρ l.val = 1 := by
    apply LinearMap.ext_on_range hgenD
    intro g
    have hh := (hL _).mp (hN.conj_mem l.val l.property g⁻¹)
    simp only [inv_inv] at hh
    have he := congrArg (D.ρ g) hh
    change D.ρ l.val (D.ρ g (π.hom y)) = D.ρ g (π.hom y)
    rw [← mul_apply_eq_comp,← map_mul]
    rw [← mul_apply_eq_comp,← map_mul] at he
    simpa only [← mul_assoc,mul_inv_cancel,one_mul] using! he
  exact DFunLike.congr_fun e x

end
end MannPeriodic.TwoIndexTwoPresentation

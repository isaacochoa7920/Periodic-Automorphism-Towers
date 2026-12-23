import FiniteAutomorphismCycles.LineLifting

/-! Detect extensions using local cocycles and their second cohomology classes. -/

open scoped IsMulCommutative

namespace MannOdd.LocalCocycles
open groupCohomology Restriction Module
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q]

noncomputable def augmentationSubmodule (A : Rep (ZMod p) Q) : Submodule (ZMod p) A :=
  ⨆ g : Q, LinearMap.range (A.ρ g - 1)

theorem displacement_mem (A : Rep (ZMod p) Q) (g : Q) (v : A) :
    A.ρ g v - v ∈ augmentationSubmodule A :=
  (le_iSup (fun a : Q => LinearMap.range (A.ρ a - 1)) g) ⟨v,rfl⟩

theorem range_of_norm_zero [Finite Q] (A : Rep (ZMod p) Q) [FiniteDimensional (ZMod p) A]
    (g : Q) (hzero : finrank (ZMod p) (H1 (restrictRep (Subgroup.zpowers g).subtype A)) = 0)
    (v : A) (hv : cyclicNorm A g v = 0) : ∃ w : A, A.ρ g w - w = v := by
  classical
  let C := Subgroup.zpowers g
  let c : C := ⟨g, Subgroup.mem_zpowers g⟩
  let B := restrictRep C.subtype A
  letI := Fintype.ofFinite C
  haveI : FiniteDimensional (ZMod p) B := inferInstanceAs (FiniteDimensional (ZMod p) A)
  have hgen (x : C) : x ∈ Subgroup.zpowers c := by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp x.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨i, Subtype.ext hi⟩
  have hv' : cyclicNorm B c v = 0 := by
    have horder : orderOf c = orderOf g := (Subgroup.orderOf_coe c).symm
    simpa only [cyclicNorm,horder] using! hv
  obtain ⟨z,hz⟩ := (cyclicCocycleEquiv B c hgen).surjective ⟨v,hv'⟩
  obtain ⟨w, hw⟩ := principal_surjective_of_finrank_zero B hzero z
  exact ⟨w, (congrArg (fun d : cocycles₁ B => d c) hw).trans
    (show z c = v from congrArg Subtype.val hz)⟩

theorem cyclicNorm_eq_displacement_pow (A : Rep (ZMod p) Q) (g : Q) (hg : orderOf g = p) :
    cyclicNorm A g = (A.ρ g - 1) ^ (p-1) := by
  have h := congrArg (Polynomial.aeval (A.ρ g)) (CyclicOuterNorm.cyclic_geom_polynomial p 1)
  simpa only [cyclicNorm, normSum, hg, pow_one, map_sum, map_pow, Polynomial.aeval_X,
    map_sub, map_one] using h

theorem quadratic_vector_mem [Finite Q] (hodd : 2 < p)
    (A : Rep (ZMod p) Q) [FiniteDimensional (ZMod p) A] (g : Q) (hg : orderOf g = p)
    (hzero : finrank (ZMod p) (H1 (restrictRep (Subgroup.zpowers g).subtype A)) = 0)
    (v : A) (hv : ((A.ρ g - 1) ^ 2 : Module.End (ZMod p) A) v = 0) : v ∈ augmentationSubmodule A := by
  apply (le_iSup (fun a : Q => LinearMap.range (A.ρ a - 1)) g)
  apply range_of_norm_zero A g hzero
  rw [cyclicNorm_eq_displacement_pow A g hg, show p-1 = (p-3)+2 by omega,
    pow_add, mul_apply_eq_comp, hv, map_zero]

private theorem normalized_displacement (A : Rep (ZMod p) Q) (d : cocycles₁ A)
    (a x c : Q) (hprod : a*x = c*(x*a)) (hac : Commute a c)
    (hc : A.ρ c = 1) (ha : d a = 0) :
    ((A.ρ a - 1) ^ 2 : Module.End (ZMod p) A) (d x) = 0 := by
  have hd (g h : Q) : d (g*h) = A.ρ g (d h) + d g := (mem_cocycles₁_iff _).mp d.property g h
  have hx : A.ρ a (d x) = d x + d c := by
    have h := congrArg d hprod
    rw [hd, hd c, hd x a, ha, hc, map_zero, add_zero, zero_add] at h
    exact h
  have hcfix : A.ρ a (d c) = d c := by
    have h := congrArg d hac.eq
    rw [hd, hd c, ha, map_zero, zero_add, add_zero] at h
    exact h
  change (A.ρ a (A.ρ a (d x) - d x)) - (A.ρ a (d x) - d x) = 0
  rw [show A.ρ a (d x) - d x = d c by rw [hx]; abel, hcfix, sub_self]

theorem cocycle_value_mem [Finite Q] (hodd : 2 < p)
    (A : Rep (ZMod p) Q) [FiniteDimensional (ZMod p) A] (d : cocycles₁ A)
    (x a c : Q) (ha : orderOf a = p)
    (hzero : finrank (ZMod p) (H1 (restrictRep (Subgroup.zpowers a).subtype A)) = 0)
    (hprod : a*x = c*(x*a)) (hac : Commute a c) (hc : A.ρ c = 1) :
    d x ∈ augmentationSubmodule A := by
  have hnorm : cyclicNorm A a (d a) = 0 := by
    rw [cyclicNorm, ← cocycle_pow, pow_orderOf_eq_one, cocycles₁_map_one]
  obtain ⟨w,hw⟩ := range_of_norm_zero A a hzero (d a) hnorm
  let z := d - principal A w
  have hza : z a = 0 := by
    change d a - (A.ρ a w - w) = 0
    rw [hw, sub_self]
  have hz := quadratic_vector_mem hodd A a ha hzero (z x)
    (normalized_displacement A z a x c hprod hac hc hza)
  have h := (augmentationSubmodule A).add_mem hz (displacement_mem A x w)
  change d x - (A.ρ x w - w) + (A.ρ x w - w) ∈ _ at h
  simpa only [sub_add_cancel] using! h

end MannOdd.LocalCocycles

namespace MannOdd.SquareZero
open CategoryTheory Module groupCohomology MannOdd.Restriction MannOdd.ElementaryQuotients
  MannOdd.LocalCocycles
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q]

theorem invariants_top_of_finrank_one (hpQ : IsPGroup p Q) (A : Rep (ZMod p) Q)
    [FiniteDimensional (ZMod p) A] (hA : finrank (ZMod p) A = 1) :
    A.ρ.invariants = ⊤ := by
  obtain ⟨z, hz⟩ := exists_nonzero_invariant hpQ A (hA ▸ Nat.zero_lt_one)
  letI : Nontrivial A.ρ.invariants := ⟨⟨z, 0, fun e => hz (congrArg Subtype.val e)⟩⟩
  have lower : 0 < finrank (ZMod p) A.ρ.invariants := Module.finrank_pos_iff.mpr inferInstance
  have upper := Submodule.finrank_le A.ρ.invariants
  exact Submodule.eq_top_of_finrank_eq (by omega)

theorem exists_invariant_functional (hpQ : IsPGroup p Q) (A : Rep.{0} (ZMod p) Q)
    [FiniteDimensional (ZMod p) A] [Nontrivial A] :
    ∃ l : A →ₗ[ZMod p] ZMod p, Function.Surjective l ∧
      (∀ g a, l (A.ρ g a) = l a) ∧
      augmentationSubmodule A ≤ LinearMap.ker l := by
  let k := ZMod p
  obtain ⟨B, t, ht, hfin, hdim⟩ := exists_equivariant_quotient hpQ A 1
    (Module.finrank_pos_iff.mpr inferInstance)
  letI : FiniteDimensional k B := hfin
  obtain ⟨j : B ≃ₗ[k] k⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (hdim.trans (Module.finrank_self k).symm)
  let l := j.toLinearMap.comp t.hom.toLinearMap
  have hfixed (g : Q) (v : A) : l (A.ρ g v) = l v := by
    have hmem : t.hom v ∈ B.ρ.invariants :=
      (invariants_top_of_finrank_one hpQ B hdim).ge trivial
    change j (t.hom (A.ρ g v)) = j (t.hom v)
    rw [Rep.hom_comm_apply, hmem g]
  refine ⟨l, j.surjective.comp ht, hfixed, iSup_le fun g => ?_⟩
  rintro _ ⟨a, rfl⟩
  change l (A.ρ g a - a) = 0
  rw [map_sub, hfixed, sub_self]

theorem exists_square_zero_map (hpQ : IsPGroup p Q) (A : Rep.{0} (ZMod p) Q)
    [FiniteDimensional (ZMod p) A] [Nontrivial A]
    (hsoc : A.ρ.invariants ≤ augmentationSubmodule A)
    (hz : ∀ (c : cocycles₁ A) (g : Q), c g ∈ augmentationSubmodule A) :
    ∃ b : A ⟶ A, b.hom.toLinearMap ≠ 0 ∧ LinearMap.range b.hom.toLinearMap ≤ A.ρ.invariants ∧
      augmentationSubmodule A ≤ LinearMap.ker b.hom.toLinearMap ∧
      (∀ a, b.hom (b.hom a) = 0) ∧ ∀ (c : cocycles₁ A) (g : Q), b.hom (c g) = 0 := by
  let k := ZMod p
  obtain ⟨l, hl, hfix, haug⟩ := exists_invariant_functional hpQ A
  obtain ⟨z, hne⟩ := exists_nonzero_invariant hpQ A (Module.finrank_pos_iff.mpr inferInstance)
  let b : A ⟶ A := {
    hom'.toLinearMap := ((LinearMap.toSpanSingleton k A z.1).comp l)
    hom'.isIntertwining' := fun g => by

      apply LinearMap.ext
      intro a
      change l (A.ρ g a) • z.1 = A.ρ g (l a • z.1)
      rw [hfix, map_smul, z.2 g] }
  have ran : LinearMap.range b.hom.toLinearMap ≤ A.ρ.invariants := by
    rintro _ ⟨a,rfl⟩
    exact A.ρ.invariants.smul_mem (l a) z.2
  have killed : augmentationSubmodule A ≤ LinearMap.ker b.hom.toLinearMap := by
    intro v hv
    change l v • z.1 = 0
    rw [show l v = 0 from haug hv, zero_smul]
  refine ⟨b, ?_, ran, killed, fun a => killed (hsoc (ran ⟨a,rfl⟩)), fun c g => killed (hz c g)⟩
  intro h
  obtain ⟨a,ha⟩ := hl 1
  have hw := LinearMap.congr_fun h a
  change l a • z.1 = 0 at hw
  rw [ha, one_smul] at hw
  exact hne hw

end MannOdd.SquareZero

namespace MannOdd.DegreeTwoDetection
open CategoryTheory Module groupCohomology MannOdd.Restriction
universe u
variable {k G : Type u} [Field k] [Group G]

theorem cofree_two_boundaries {V : Type u} [AddCommGroup V] [Module k V]
    (z : cocycles₂ (cofree k G V)) : z.val ∈ coboundaries₂ (cofree k G V) := by
  let y : G → cofree k G V := fun g x => z (x, g) 1
  refine ⟨y, funext fun ⟨g, h⟩ => funext fun x => ?_⟩
  have hz := congrFun ((mem_cocycles₂_iff _).mp z.property x g h) (1 : G)
  change z (x * g, h) 1 + z (x, g) 1 = z (g, h) (1 * x) + z (x, g * h) 1 at hz
  rw [one_mul] at hz
  change z (x * g, h) 1 - z (x, g * h) 1 + z (x, g) 1 = z (g, h) x
  rw [sub_add_eq_add_sub, hz, add_sub_cancel_right]

private def restrictedIdentity (A : Rep k G) (D : Subgroup G) :
    Rep.res D.subtype A ⟶ restrictRep D.subtype A where
  hom'.toLinearMap := LinearMap.id
  hom'.isIntertwining' _ := by ext; rfl

noncomputable abbrev H2restriction (A : Rep k G) (D : Subgroup G) :
    H2 A ⟶ H2 (restrictRep D.subtype A) := groupCohomology.map D.subtype (restrictedIdentity A D) 2

theorem H2restriction_π_eq_zero_of_coboundary (A : Rep k G) (D : Subgroup G)
    (z : cocycles₂ A) (h : (fun q : D × D => z.val (q.1.val, q.2.val)) ∈
      coboundaries₂ (restrictRep D.subtype A)) : H2restriction A D (H2π A z) = 0 := by
  exact (H2π_comp_map_apply D.subtype (restrictedIdentity A D) z).trans
    ((H2π_eq_zero_iff _).mpr h)

private theorem H2restriction_injective_of_detects (A : Rep k G) (D : Subgroup G)
    (hd : ∀ z : cocycles₂ A,
      (fun x : D × D => z.val (x.1.val, x.2.val)) ∈ coboundaries₂ (restrictRep D.subtype A) →
      z.val ∈ coboundaries₂ A) : Function.Injective (H2restriction A D) := by
  apply (injective_iff_map_eq_zero (H2restriction A D).hom).mpr
  intro x hx
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (H2π A)).mp inferInstance x
  apply (H2π_eq_zero_iff _).mpr
  apply hd
  have he := H2π_comp_map_apply D.subtype (restrictedIdentity A D) z
  have hz := (H2π_eq_zero_iff _).mp (he.symm.trans hx)
  exact hz

theorem first_detected {B E : Rep k G} (D : Subgroup G) (j : B ⟶ E)
    (hj : Function.Injective j.hom) (hE : Function.Surjective (principal E))
    (hfix : ∀ y : E, (∀ d : D, E.ρ d.val y = y) → y ∈ LinearMap.range j.hom.toLinearMap)
    (z : cocycles₁ B) (w : B) (hw : ∀ d : D, B.ρ d.val w - w = z d.val) :
    ∃ b : B, ∀ g, B.ρ g b - b = z g := by
  obtain ⟨y, hy⟩ := hE (mapCocycles j z)
  have hy' (g : G) : E.ρ g y - y = j.hom (z g) :=
    congrArg (fun u : cocycles₁ E => u g) hy
  have hfix' (d : D) : E.ρ d.val (y - j.hom w) = y - j.hom w := by
    rw [map_sub, ← Rep.hom_comm_apply]
    have h := hy' d.val
    rw [← hw, map_sub] at h
    rw [eq_add_of_sub_eq h]
    abel
  obtain ⟨v, hv⟩ := hfix _ hfix'
  refine ⟨v + w, fun g => hj ?_⟩
  have hs : j.hom (v + w) = y := by erw [map_add, hv, sub_add_cancel]
  rw [map_sub, Rep.hom_comm_apply, hs]
  exact hy' g

private theorem map_dOne (A B : Rep k G) (i : A ⟶ B) (s : G → A) (g h : G) :
    i.hom (d₁₂ A s (g, h)) = d₁₂ B (fun x => i.hom (s x)) (g, h) := by
  simp only [d₁₂_hom_apply, map_add, map_sub, Rep.hom_comm_apply]

private def mapTwo {A B : Rep k G} (i : A ⟶ B) (z : cocycles₂ A) : cocycles₂ B :=
  ⟨fun x => i.hom (z x), (mem_cocycles₂_iff _).2 (fun g h ℓ => by
    have he := congrArg i.hom ((mem_cocycles₂_iff _).1 z.property g h ℓ)
    simpa only [map_add, Rep.hom_comm_apply] using! he)⟩

theorem second_detected_of_first {A F B : Rep k G} (D : Subgroup G)
    (i : A ⟶ F) (q : F ⟶ B) (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    (hF2 : ∀ v : cocycles₂ F, v.val ∈ coboundaries₂ F)
    (hF1 : Function.Surjective (principal (restrictRep D.subtype F)))
    (hB : ∀ (z : cocycles₁ B) (u : B), (∀ d : D, B.ρ d.val u - u = z d.val) →
      ∃ b : B, ∀ g, B.ρ g b - b = z g) : Function.Injective (H2restriction A D) := by
  apply H2restriction_injective_of_detects
  intro z hz
  obtain ⟨s, hs⟩ := hF2 (mapTwo i z)
  have hiq (a : A) : q.hom (i.hom a) = 0 := by
    change i.hom a ∈ LinearMap.ker q.hom.toLinearMap
    rw [← hex]
    exact ⟨a, rfl⟩
  have hp (g h : G) : d₁₂ F s (g, h) = i.hom (z (g, h)) := congrFun hs (g, h)
  let y : cocycles₁ B := ⟨fun g => q.hom (s g), (mem_cocycles₁_def _).2 (fun g h => by
    have he := congrArg q.hom (hp g h)
    rw [hiq] at he
    simpa only [d₁₂_hom_apply, map_add, map_sub, Rep.hom_comm_apply] using! he)⟩
  obtain ⟨t, ht⟩ := hz
  let FD := restrictRep D.subtype F
  let u : cocycles₁ FD := ⟨fun d => s d.val - i.hom (t d), (mem_cocycles₁_def _).2 (fun d l => by
    change F.ρ d.val (s l.val - i.hom (t l)) - (s (d.val * l.val) - i.hom (t (d * l))) +
      (s d.val - i.hom (t d)) = 0
    rw [map_sub, ← Rep.hom_comm_apply]
    have h1 := hp d.val l.val
    have h2 := congrArg i.hom (congrFun ht (d, l))
    change i.hom (A.ρ d.val (t l) - t (d * l) + t d) = i.hom (z (d.val, l.val)) at h2
    simp only [map_sub, map_add] at h2
    change F.ρ d.val (s l.val) - s (d.val * l.val) + s d.val = i.hom (z (d.val, l.val)) at h1
    rw [← sub_eq_zero] at h1 h2
    calc
      _ = (F.ρ d.val (s l.val) - s (d.val * l.val) + s d.val - i.hom (z (d.val, l.val))) -
        (i.hom (A.ρ d.val (t l)) - i.hom (t (d * l)) + i.hom (t d) -
          i.hom (z (d.val, l.val))) := by abel
      _ = 0 := by rw [h1, h2, sub_zero])⟩
  obtain ⟨w, hw⟩ := hF1 u
  have hy (d : D) : B.ρ d.val (q.hom w) - q.hom w = y d.val := by
    have hd : F.ρ d.val w - w = s d.val - i.hom (t d) :=
      congrArg (fun v : cocycles₁ FD => v d) hw
    have he := congrArg q.hom hd
    simpa only [map_sub, Rep.hom_comm_apply, hiq, sub_zero] using! he
  obtain ⟨b, hb⟩ := hB y (q.hom w) hy
  obtain ⟨w', hw'⟩ := hq b
  have hmem (g : G) : s g - (F.ρ g w' - w') ∈ LinearMap.range i.hom.toLinearMap := by
    rw [hex, LinearMap.mem_ker]
    change q.hom (s g - (F.ρ g w' - w')) = 0
    rw [map_sub, map_sub, Rep.hom_comm_apply, hw', hb]
    exact sub_self _
  choose a ha using hmem
  refine ⟨a, funext fun ⟨g, h⟩ => hi ?_⟩
  rw [map_dOne A F i]
  change F.ρ g (i.hom (a h)) - i.hom (a (g * h)) + i.hom (a g) = i.hom (z (g, h))
  simp only [show ∀ x, i.hom (a x) = s x - (F.ρ x w' - w') from ha,
    map_sub, map_mul, mul_apply_eq_comp]
  rw [← hp]
  change _ = F.ρ g (s h) - s (g * h) + s g
  abel

theorem cyclic_H2restriction_injective {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [Finite P]
    (hp : IsPGroup p P) (A : Rep (ZMod p) P) [FiniteDimensional (ZMod p) A]
    (hbound : finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants)
    (g : P) (hz : cyclicNorm A g = 0) :
    Function.Injective (H2restriction A (Subgroup.zpowers g)) := by
  classical
  let k := ZMod p
  let D := Subgroup.zpowers g
  letI := Fintype.ofFinite P
  letI := Fintype.ofFinite D
  have heq : finrank k (H1 A) = finrank k A.ρ.invariants :=
    le_antisymm hbound (le_of_not_gt fun h => (cyclicNorm_ne_zero_of_positive_defect hp A h g) hz)
  let F := cofree k P A.ρ.invariants
  haveI : FiniteDimensional k F := by
    change FiniteDimensional k (P → A.ρ.invariants)
    infer_instance
  obtain ⟨i, hi⟩ := exists_cofree_embedding hp A
  let B := quotientRange i
  haveI : FiniteDimensional k B := by
    change FiniteDimensional k (F ⧸ LinearMap.range i.hom.toLinearMap)
    infer_instance
  let q : F ⟶ B := quotientRangeMap i
  have hq : Function.Surjective q.hom := quotientRangeMap_surjective i
  have hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap := quotientRangeMap_exact i
  have hB : finrank k B.ρ.invariants = finrank k A.ρ.invariants := by
    have h := fixedEuler (B := F) (C := B) i q hi hq hex cofree_acyclic
    rw [(cofreeFixed (k := k) (Q := P) (X := A.ρ.invariants)).finrank_eq, ← heq] at h
    omega
  let E := cofree k P B.ρ.invariants
  haveI : FiniteDimensional k E := by
    change FiniteDimensional k (P → B.ρ.invariants)
    infer_instance
  obtain ⟨j, hj⟩ := exists_cofree_embedding hp B
  let AD := restrictRep D.subtype A
  let FD := restrictRep D.subtype F
  let BD := restrictRep D.subtype B
  let ED := restrictRep D.subtype E
  haveI : FiniteDimensional k AD := inferInstanceAs (FiniteDimensional k A)
  haveI : FiniteDimensional k FD := inferInstanceAs (FiniteDimensional k F)
  haveI : FiniteDimensional k BD := inferInstanceAs (FiniteDimensional k B)
  haveI : FiniteDimensional k ED := inferInstanceAs (FiniteDimensional k E)
  let d : D := ⟨g, Subgroup.mem_zpowers g⟩
  have hd (x : D) : x ∈ Subgroup.zpowers d := by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext hn⟩
  have hnorm : cyclicNorm AD d = 0 := by
    rw [← hz]
    unfold cyclicNorm
    rw [← Subgroup.orderOf_coe d]
    rfl
  have hfixdim : finrank k (H1 AD) = finrank k AD.ρ.invariants := by
    have h := cyclicNorm_rank AD d hd
    change finrank k (LinearMap.range (cyclicNorm AD d)) + finrank k (H1 AD) =
      finrank k AD.ρ.invariants at h
    rw [hnorm, LinearMap.range_zero, finrank_bot, zero_add] at h
    exact h
  have hsame : finrank k BD.ρ.invariants = finrank k ED.ρ.invariants := by
    have h := fixedEuler (A := AD) (B := FD) (C := BD)
      (restrictHom D.subtype i) (restrictHom D.subtype q) hi hq hex (restrictedCofree_acyclic D)
    rw [hfixdim] at h
    have hFE : finrank k FD.ρ.invariants = finrank k ED.ρ.invariants := by
      rw [restrictedCofreeFixed_finrank (k := k) (X := A.ρ.invariants) D,
        restrictedCofreeFixed_finrank (k := k) (X := B.ρ.invariants) D, hB]
    exact (Nat.add_left_cancel h).symm.trans hFE
  let jD := restrictHom D.subtype j
  let jFixed : BD.ρ.invariants →ₗ[k] ED.ρ.invariants := ((Rep.invariantsFunctor k D).map jD).hom
  have hjf : Function.Injective jFixed := fun _ _ h => Subtype.ext (hj (congrArg Subtype.val h))
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hsame).mp hjf
  apply second_detected_of_first (B := B) D i q hi hq hex cofree_two_boundaries (restrictedCofree_acyclic D)
  apply first_detected (E := E) D j hj cofree_acyclic
  intro y hy
  obtain ⟨b, hb⟩ := hsurj ⟨y, hy⟩
  exact ⟨b.val, congrArg Subtype.val hb⟩

theorem prime_H2restriction_injective_of_trivial {p : ℕ} [Fact p.Prime]
    {P : Type} [Group P] [Finite P] (hp : IsPGroup p P)
    (A : Rep (ZMod p) P) [FiniteDimensional (ZMod p) A]
    (hbound : finrank (ZMod p) (H1 A) ≤ finrank (ZMod p) A.ρ.invariants)
    (g : P) (horder : orderOf g = p) (htriv : A.ρ g = 1) :
    Function.Injective (H2restriction A (Subgroup.zpowers g)) := by
  apply cyclic_H2restriction_injective hp A hbound
  apply LinearMap.ext
  intro x
  unfold cyclicNorm normSum
  rw [horder, LinearMap.sum_apply]
  simp only [map_pow, htriv, one_pow, one_apply_eq_self, Finset.sum_const, Finset.card_range]
  change p • x = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

end MannOdd.DegreeTwoDetection

namespace MannOdd.ExtensionFactors
open CategoryTheory groupCohomology
universe u
variable {k Q E : Type u} [Field k] [Group Q] [Group E] {A : Rep k Q}
    (S : GroupExtension (Multiplicative A) E Q)

abbrev inlA (w : A) : E := S.inl (Multiplicative.ofAdd w)

theorem inlA_add (u v : A) : inlA S (u + v) = inlA S u * inlA S v :=
  S.inl.map_mul _ _

def CompatibleAction : Prop :=
  ∀ x : E, ∀ w : A, inlA S (A.ρ (S.rightHom x) w) = x * inlA S w * x⁻¹

noncomputable def normalizedSection : S.Section := by
  classical
  refine ⟨fun g => if g = 1 then 1 else S.surjInvRightHom g, ?_⟩
  intro g
  change S.rightHom (if g = 1 then 1 else S.surjInvRightHom g) = g
  split_ifs with hg
  · rw [map_one, hg]
  · exact S.surjInvRightHom.rightHom_section g

@[simp] theorem normalizedSection_one : normalizedSection S 1 = 1 := by
  classical
  change (if (1 : Q) = 1 then (1 : E) else S.surjInvRightHom 1) = 1
  simp

noncomputable def factor (s : S.Section) (g h : Q) : A :=
  (s.mul_mul_mul_inv_mem_range_inl g h).choose.toAdd

theorem inl_factor (s : S.Section) (g h : Q) :
    inlA S (factor S s g h) = s g * s h * (s (g * h))⁻¹ :=
  (s.mul_mul_mul_inv_mem_range_inl g h).choose_spec

noncomputable def factorCocycle (act : CompatibleAction S) (s : S.Section) : cocycles₂ A :=
  ⟨fun gh => factor S s gh.1 gh.2, (mem_cocycles₂_iff _).mpr (fun g h t => by
    apply S.inl_injective
    change inlA S (factor S s (g * h) t + factor S s g h) =
      inlA S (A.ρ g (factor S s h t) + factor S s g (h * t))
    rw [add_comm (factor S s (g * h) t), inlA_add, inlA_add]
    have he := act (s g) (factor S s h t)
    rw [s.rightHom_section] at he
    rw [he]
    simp only [inl_factor, mul_assoc]
    group)⟩

@[simp] theorem factorCocycle_apply (act : CompatibleAction S) (s : S.Section) (g h : Q) :
    factorCocycle S act s (g, h) = factor S s g h := rfl

noncomputable def pushFactor (act : CompatibleAction S) (s : S.Section) (b : A ⟶ A) :
    cocycles₂ A :=
  ⟨fun x => b.hom (factorCocycle S act s x), (mem_cocycles₂_iff _).mpr (fun g h t => by
    have h := congrArg b.hom ((mem_cocycles₂_iff _).mp (factorCocycle S act s).property g h t)
    simpa only [map_add, Rep.hom_comm_apply] using! h)⟩

private theorem coordinate_mem (s : S.Section) (x : E) :
    x * (s (S.rightHom x))⁻¹ ∈ S.inl.range := by
  rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, s.rightHom_section,
    mul_inv_cancel]

noncomputable def coordinate (s : S.Section) (x : E) : A := (coordinate_mem S s x).choose.toAdd

theorem inl_coordinate (s : S.Section) (x : E) :
    inlA S (coordinate S s x) = x * (s (S.rightHom x))⁻¹ := (coordinate_mem S s x).choose_spec

theorem coordinate_mul (act : CompatibleAction S) (s : S.Section) (x y : E) :
    coordinate S s (x * y) = coordinate S s x + A.ρ (S.rightHom x) (coordinate S s y) +
      factor S s (S.rightHom x) (S.rightHom y) := by
  apply S.inl_injective
  change inlA S (coordinate S s (x * y)) = inlA S
    (coordinate S s x + A.ρ (S.rightHom x) (coordinate S s y) + factor S s (S.rightHom x) (S.rightHom y))
  have he := act (s (S.rightHom x)) (coordinate S s y)
  rw [s.rightHom_section] at he
  rw [inlA_add, inlA_add, he, inl_factor, inl_coordinate, inl_coordinate, inl_coordinate, map_mul]
  group

theorem coordinate_inl (s : S.Section) (hs : s 1 = 1) (w : A) :
    coordinate S s (inlA S w) = w := by
  apply S.inl_injective
  change inlA S (coordinate S s (inlA S w)) = inlA S w
  have hq : S.rightHom (inlA S w) = 1 := by
    change inlA S w ∈ S.rightHom.ker
    rw [← S.range_inl_eq_ker_rightHom]
    exact ⟨Multiplicative.ofAdd w, rfl⟩
  rw [inl_coordinate, hq, hs, inv_one, mul_one]

theorem lift_of_zero_factor_class (act : CompatibleAction S) (s : S.Section) (hs : s 1 = 1)
    (b : A ⟶ A) (hz : H2π A (pushFactor S act s b) = 0)
    (hbij : Function.Bijective (fun w : A => w + b.hom w)) :
    ∃ β : MulAut E, (∀ x : E, S.rightHom (β x) = S.rightHom x) ∧
      ∀ w : A, β (inlA S w) = inlA S (w + b.hom w) := by
  obtain ⟨t, ht⟩ := (H2π_eq_zero_iff _).mp hz
  have hclass (g h : Q) : A.ρ g (t h) - t (g * h) + t g = b.hom (factor S s g h) :=
    congrFun ht (g, h)
  have hf0 : factor S s 1 1 = 0 := by
    apply S.inl_injective
    change inlA S (factor S s 1 1) = S.inl 1
    simp only [inl_factor, hs, inv_one, mul_one, map_one]
  have ht0 : t 1 = 0 := by
    simpa only [one_mul, map_one, one_apply_eq_self, sub_self, zero_add, hf0, map_zero]
      using hclass 1 1
  let d : E → A := fun x => b.hom (coordinate S s x) + t (S.rightHom x)
  have hd (x y : E) : d (x * y) = d x + A.ρ (S.rightHom x) (d y) := by
    dsimp only [d]
    rw [coordinate_mul S act s, map_mul, map_add, map_add, map_add, Rep.hom_comm_apply,
      ← hclass (S.rightHom x) (S.rightHom y)]
    abel
  let f : E →* E := MonoidHom.mk' (fun x => inlA S (d x) * x) (by
    intro x y
    rw [hd, inlA_add, act]
    group)
  have hπ (x : E) : S.rightHom (f x) = S.rightHom x := by
    change S.rightHom (inlA S (d x) * x) = S.rightHom x
    rw [map_mul, S.rightHom_inl, one_mul]
  have hw (w : A) : f (inlA S w) = inlA S (w + b.hom w) := by
    change inlA S (b.hom (coordinate S s (inlA S w)) + t (S.rightHom (inlA S w))) *
      inlA S w = inlA S (w + b.hom w)
    rw [coordinate_inl S s hs, S.rightHom_inl, ht0, add_zero, ← inlA_add, add_comm]
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro x hx
    have hker : x ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← hπ, hx, map_one]
    obtain ⟨w, rfl⟩ := hker
    have he : w.toAdd + b.hom w.toAdd = (0 : A) := by
      apply S.inl_injective
      change inlA S (w.toAdd + b.hom w.toAdd) = S.inl 1
      rw [← hw, map_one]
      exact hx
    have hz' : w.toAdd = 0 := hbij.1 (he.trans (by simp))
    change S.inl (Multiplicative.ofAdd w.toAdd) = 1
    rw [hz']
    exact map_one S.inl
  have hsur : Function.Surjective f := by
    intro x
    obtain ⟨w, he⟩ := hbij.2 (-d x)
    change w + b.hom w = -d x at he
    refine ⟨inlA S w * x, ?_⟩
    rw [map_mul, hw, he]
    change inlA S (-d x) * (inlA S (d x) * x) = x
    rw [← mul_assoc, ← inlA_add, neg_add_cancel]
    change S.inl 1 * x = x
    rw [map_one, one_mul]
  exact ⟨MulEquiv.ofBijective f ⟨hi, hsur⟩, hπ, hw⟩

end MannOdd.ExtensionFactors

namespace MannOdd.Cayley
variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

theorem exists_transform (hodd : 2 < p) (σ : V ≃ₗ[ZMod p] V)
    (n : ℕ) (ht : σ.toLinearMap ^ p ^ n = 1) :
    ∃ D : Module.End (ZMod p) V, IsNilpotent D ∧
      (∀ v, D v = 0 ↔ σ v = v) ∧
      ∀ S : V ≃ₗ[ZMod p] V, (∀ v, S (D v) = -(D (S v))) →
        ∀ v, S (σ v) = σ.symm (S v) := by
  let R := Module.End (ZMod p) V
  let t : Module.End (ZMod p) V := σ.toLinearMap
  have hnil := CyclicOuterNorm.displacement_nilpotent p t n ht
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hodd)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have hunit : IsUnit (2 : R) := by
    simpa only [map_ofNat] using! (isUnit_iff_ne_zero.mpr h2).map (algebraMap (ZMod p) R)
  have hu : IsUnit (t + 1) := by
    have hN : IsNilpotent (t - 1) := ⟨p ^ n, hnil⟩
    have h := hN.isUnit_add_left_of_commute hunit (by change (t - 1) * 2 = 2 * (t - 1); noncomm_ring)
    rwa [show (2 : R) + (t-1) = t+1 by rw [← one_add_one_eq_two]; abel] at h
  obtain ⟨a, ha⟩ := hu
  have hcomm : Commute (t - 1) (a : R) := by
    rw [ha]
    change (t - 1) * (t + 1) = (t + 1) * (t - 1)
    noncomm_ring
  let D : Module.End (ZMod p) V := (↑a⁻¹ : R) * (t - 1)
  have hleft : (t+1) * D = t-1 := by
    change (t+1) * ((↑a⁻¹ : R) * _) = _
    rw [← ha, ← mul_assoc, Units.mul_inv, one_mul]
  have hright : D * (t+1) = t-1 := by
    change (↑a⁻¹ : R) * (t - 1) * (t+1) = _
    rw [← ha, mul_assoc, hcomm.eq, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨D, ⟨p ^ n, ?_⟩, ?_, ?_⟩
  · change ((↑a⁻¹ : R) * (t - 1)) ^ p ^ n = 0
    rw [hcomm.units_inv_right.symm.mul_pow, hnil, mul_zero]
  · intro v
    constructor
    · intro hv
      have h := LinearMap.congr_fun hleft v
      change (t+1) (D v) = t v - v at h
      rw [hv, map_zero] at h
      exact sub_eq_zero.mp h.symm
    · intro hv
      change (↑a⁻¹ : Module.End (ZMod p) V) (σ v - v) = 0
      rw [hv, sub_self, map_zero]
  · intro S hS
    let s : Module.End (ZMod p) V := S.toLinearMap
    have hanti : s * D = -(D*s) := LinearMap.ext hS
    have hsum : (t+1)*s*(t-1) + (t-1)*s*(t+1) = 0 := by
      calc
        _ = (t+1)*s*(D*(t+1)) + ((t+1)*D)*s*(t+1) := by rw [hright,hleft]
        _ = (t+1) * ((s*D) + (D*s)) * (t+1) := by
          simp only [mul_add, add_mul, mul_assoc]
          abel
        _ = 0 := by rw [hanti, neg_add_cancel, mul_zero, zero_mul]
    have he : t*s*t = s := by
      apply hunit.mul_left_cancel
      apply sub_eq_zero.mp
      calc
        _ = (t+1)*s*(t-1) + (t-1)*s*(t+1) := by noncomm_ring
        _ = 0 := hsum
    intro v
    apply σ.injective
    exact (LinearMap.congr_fun he v).trans (σ.apply_symm_apply (S v)).symm

end MannOdd.Cayley

namespace MannOdd.NilpotentReflection
noncomputable section
open Polynomial Submodule
open scoped Polynomial
variable {k : Type*} [Field k]

private abbrev modulus (k : Type*) [Field k] (n : ℕ) : Ideal k[X] :=
  Ideal.span {X ^ n}

private abbrev Block (k : Type*) [Field k] (n : ℕ) := k[X] ⧸ modulus k n

private def flip (n : ℕ) : Block k n →ₐ[k] Block k n :=
  Ideal.Quotient.liftₐ (modulus k n)
    ((Ideal.Quotient.mkₐ k (modulus k n)).comp (Polynomial.aeval (-X : k[X]))) (by
      intro f hf
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hf
      change Ideal.Quotient.mk (modulus k n) (aeval (-X : k[X]) (X ^ n * a)) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      rw [map_mul, map_pow, aeval_X, neg_eq_neg_one_mul (X : k[X]), mul_pow]
      refine ⟨(-1 : k[X]) ^ n * aeval (-X : k[X]) a, ?_⟩
      simp only [neg_one_mul]
      ac_rfl)

private theorem flip_mk (n : ℕ) (f : k[X]) :
    flip n (Ideal.Quotient.mk (modulus k n) f) =
      Ideal.Quotient.mk (modulus k n) (f.comp (-X)) := rfl

private theorem flip_involutive (n : ℕ) : Function.Involutive (flip (k := k) n) := by
  intro u
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [flip_mk, flip_mk, comp_neg_X_comp_neg_X]

private theorem flip_X (n : ℕ) (u : Block k n) :
    flip n ((X : k[X]) • u) = -((X : k[X]) • flip n u) := by
  change flip n (Ideal.Quotient.mk (modulus k n) X * u) =
    -(Ideal.Quotient.mk (modulus k n) X * flip n u)
  rw [map_mul, flip_mk, X_comp, map_neg]
  exact _root_.neg_mul (Ideal.Quotient.mk (modulus k n) X) (flip n u)

private theorem socle_repr (n : ℕ) (u : Block k (n + 1)) (hu : (X : k[X]) • u = 0) :
    ∃ a : k, u = Ideal.Quotient.mk (modulus k (n + 1)) (X ^ n * C a) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  change Ideal.Quotient.mk (modulus k (n + 1)) (X * f) = 0 at hu
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hu)
  rw [pow_succ'] at hd
  obtain ⟨h, rfl⟩ := (mul_dvd_mul_iff_left (X_ne_zero : (X : k[X]) ≠ 0)).mp hd
  refine ⟨h.coeff 0, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ?_)⟩
  rw [← mul_sub, pow_succ]
  apply mul_dvd_mul_left
  apply X_dvd_iff.mpr
  simp

private def normalized (n : ℕ) : Block k n →ₗ[k] Block k n :=
  (-1 : k) ^ n • (flip n).toLinearMap

private theorem sign_square (n : ℕ) : (-1 : k) ^ n * (-1 : k) ^ n = 1 := by
  rw [← mul_pow]
  simp

private theorem normalized_involutive (n : ℕ) : Function.Involutive (normalized (k := k) n) := by
  intro u
  change (-1 : k) ^ n • flip n ((-1 : k) ^ n • flip n u) = u
  rw [map_smul, flip_involutive n u, smul_smul, sign_square, one_smul]

private theorem normalized_X (n : ℕ) (u : Block k n) :
    normalized n ((X : k[X]) • u) = -((X : k[X]) • normalized n u) := by
  change (-1 : k) ^ n • flip n ((X : k[X]) • u) =
    -((X : k[X]) • ((-1 : k) ^ n • flip n u))
  rw [flip_X, smul_neg, smul_comm]

private theorem normalized_fixed (n : ℕ) (u : Block k n) (h : (X : k[X]) • u = 0) :
    normalized n u = -u := by
  cases n with
  | zero =>
      have ho : Ideal.Quotient.mk (modulus k 0) (1 : k[X]) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton.mpr (by simp)
      have hu : u = 0 := by
        simpa using! congrArg (fun z : Block k 0 ↦ z * u) ho
      simp [hu]
  | succ n =>
      obtain ⟨a, rfl⟩ := socle_repr n u h
      change (-1 : k) ^ (n+1) • flip (n+1) (Ideal.Quotient.mk (modulus k (n+1)) (X ^ n * C a)) = _
      rw [flip_mk, mul_comp, pow_comp, X_comp, C_comp, neg_eq_neg_one_mul (X : k[X]), mul_pow]
      rw [show (-1 : k[X]) ^ n * X ^ n * C a = (-1 : k) ^ n • (X ^ n * C a) by
        rw [smul_eq_C_mul, map_pow, map_neg, map_one, mul_assoc]]
      change (-1 : k) ^ (n+1) • ((Ideal.Quotient.mkₐ k (modulus k (n+1)))
          ((-1 : k) ^ n • (X ^ n * C a))) = -_
      rw [map_smul, smul_smul, pow_succ', mul_assoc, sign_square, mul_one, neg_one_smul]
      rfl

private def blockReflection (n : ℕ) : Block k n ≃ₗ[k] Block k n :=
  { normalized n with
    invFun := normalized n
    left_inv := normalized_involutive n
    right_inv := normalized_involutive n }

theorem exists_reflection {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (D : Module.End k V) (hD : IsNilpotent D) :
    ∃ S : V ≃ₗ[k] V, Function.Involutive S ∧ (∀ v, S (D v) = -(D (S v))) ∧
      ∀ v, D v = 0 → S v = -v := by
  classical
  obtain ⟨N, hN⟩ := hD
  let M := Module.AEval' D
  let ofV := Module.AEval'.of D
  have htor : Module.IsTorsion' M (Submonoid.powers (X : k[X])) := by
    intro v
    refine ⟨⟨X ^ N, ⟨N, rfl⟩⟩, ?_⟩
    change (X ^ N : k[X]) • v = 0
    apply ofV.symm.injective
    change (Module.AEval.of k V D).symm ((X ^ N : k[X]) • v) = _
    rw [Module.AEval.of_symm_smul, map_pow, aeval_X, hN, zero_smul, map_zero]
  obtain ⟨d, j, ⟨primary⟩⟩ := Module.torsion_by_prime_power_decomposition irreducible_X htor
  let coord : M ≃ₗ[k[X]] ((i : Fin d) → Block k (j i)) :=
    primary.trans (DirectSum.linearEquivFunOnFintype _ _ _)
  let e := ofV.trans (coord.restrictScalars k)
  have he (v : V) : e (D v) = (X : k[X]) • e v := by
    change coord (Module.AEval'.of D (D v)) = (X : k[X]) • coord (Module.AEval'.of D v)
    rw [← Module.AEval'.X_smul_of, coord.map_smul]
  let S₀ := LinearEquiv.piCongrRight fun i : Fin d ↦ blockReflection (k := k) (j i)
  let S := (e.trans S₀).trans e.symm
  have hs (v : V) (i : Fin d) : e (S v) i = normalized (j i) (e v i) := by
    change e (e.symm (S₀ (e v))) i = _
    rw [e.apply_symm_apply]
    rfl
  refine ⟨S, ?_, ?_, ?_⟩
  · intro v
    apply e.injective
    funext i
    rw [hs, hs]
    exact normalized_involutive _ _
  · intro v
    apply e.injective
    funext i
    rw [hs, he, map_neg, he]
    change normalized (j i) ((X : k[X]) • e v i) = -((X : k[X]) • e (S v) i)
    rw [hs, normalized_X]
  · intro v hv
    have hzero := (he v).symm.trans (by rw [hv, map_zero])
    apply e.injective
    funext i
    rw [hs, map_neg]
    exact normalized_fixed _ _ (congrFun hzero i)

end
end MannOdd.NilpotentReflection

namespace MannOdd.CyclicExtension
open Subgroup
variable {G : Type*} [Group G]

theorem exists_normal_forms (W : Subgroup G) [W.Normal] [hQ : IsCyclic (G ⧸ W)] :
    ∃ x : G, ∀ g : G, ∃ w : W, ∃ n : ℤ, w.val * x ^ n = g := by
  obtain ⟨q, hq⟩ := hQ
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective W q
  refine ⟨x, fun g ↦ ?_⟩
  obtain ⟨n, hn⟩ := hq ((QuotientGroup.mk' W) g)
  change (QuotientGroup.mk' W) x ^ n = (QuotientGroup.mk' W) g at hn
  have hw : g * (x ^ n)⁻¹ ∈ W := by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' W) (g * (x ^ n)⁻¹) = 1
    rw [map_mul, map_inv, map_zpow, hn, mul_inv_cancel]
  exact ⟨⟨_, hw⟩, n, by simp [mul_assoc]⟩

theorem lift_reflection (W : Subgroup G) [W.Normal] (x : G)
    (hgen : ∀ g : G, ∃ w : W, ∃ n : ℤ, w.val * x ^ n = g)
    (S : MulAut W) (hS : Function.Involutive S)
    (hrev : SemiconjBy S (MulAut.conjNormal (H := W) x) (MulAut.conjNormal (H := W) x⁻¹))
    (hfix : ∀ w : W, Commute x w.val → S w = w⁻¹) :
    ∃ a : MulAut G, a ^ 2 = 1 ∧ a x = x⁻¹ ∧ ∀ w : W, a w.val = (S w).val := by
  classical
  let φ : Multiplicative ℤ →* MulAut W :=
    (MulAut.conjNormal (H := W)).comp (zpowersHom G x)
  let K := SemidirectProduct W (Multiplicative ℤ) φ
  let F : K →* G := SemidirectProduct.lift W.subtype (zpowersHom G x)
    (by intro z; ext w; rfl)
  let R : K →* G := SemidirectProduct.lift (W.subtype.comp S.toMonoidHom) (zpowersHom G x⁻¹)
    (by
      intro z
      apply MonoidHom.ext
      intro w
      have h := hrev.zpow_right z.toAdd
      rw [← map_zpow, ← map_zpow] at h
      exact congrArg Subtype.val (DFunLike.congr_fun h w))
  have hf : Function.Surjective F := by
    intro g
    obtain ⟨w, n, hn⟩ := hgen g
    exact ⟨⟨w, Multiplicative.ofAdd n⟩, hn⟩
  have hk : F.ker ≤ R.ker := by
    rintro ⟨w, i⟩ h
    change w.val * x ^ i.toAdd = 1 at h
    change (S w).val * x⁻¹ ^ i.toAdd = 1
    have hw := eq_inv_of_mul_eq_one_left h
    have hc : Commute x w.val := by
      rw [hw]
      exact (Commute.self_zpow x i.toAdd).inv_right
    rw [hfix w hc, Subgroup.coe_inv, hw, inv_inv, inv_zpow, mul_inv_cancel]
  let iso := QuotientGroup.quotientKerEquivOfSurjective F hf
  let f := (QuotientGroup.lift F.ker R hk).comp iso.symm.toMonoidHom
  have hF (a : K) : f (F a) = R a := by
    have he : iso ((QuotientGroup.mk' F.ker) a) = F a := rfl
    change (QuotientGroup.lift F.ker R hk) (iso.symm (F a)) = R a
    rw [← he, iso.symm_apply_apply]
    rfl
  have hword (w : W) (i : ℤ) : f (w.val * x ^ i) = (S w).val * x⁻¹ ^ i :=
    hF ⟨w, Multiplicative.ofAdd i⟩
  have hW (w : W) : f w.val = (S w).val := by simpa using! hword w 0
  have hx : f x = x⁻¹ := by simpa using! hword 1 1
  have hff : Function.Involutive f := by
    intro g
    obtain ⟨w, n, rfl⟩ := hgen g
    rw [hword, map_mul, hW, hS, map_zpow, map_inv, hx, inv_inv]
  let a : MulAut G :=
    { toFun := f, invFun := f, left_inv := hff, right_inv := hff, map_mul' := f.map_mul }
  refine ⟨a, ?_, hx, hW⟩
  apply DFunLike.ext
  intro g
  exact (show a (a g) = g from hff g)

end MannOdd.CyclicExtension

namespace MannOdd.CyclicKernel
open Transport
variable {G : Type*} [Group G]

private theorem coefficient_reflection {B : Type*} [CommGroup B] [Finite B] (p : ℕ)
    [Fact p.Prime] (hodd : 2 < p) [Module (ZMod p) (Additive B)]
    (a : G →* MulAut B) (x : G) (n : ℕ) (hn : x ^ p ^ n = 1) :
    ∃ T : MulAut B, Function.Involutive T ∧ SemiconjBy T (a x) (a x⁻¹) ∧
      ∀ w : B, a x w = w → T w = w⁻¹ := by
  classical
  let action : G →* Module.End (ZMod p) (Additive B) :=
    { toFun := fun g ↦ (a g).toAdditive.toAddMonoidHom.toZModLinearMap p
      map_one' := by
        apply LinearMap.ext
        intro v
        change a 1 v.toMul = v.toMul
        rw [map_one, MulAut.one_apply]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro v
        change a (g * h) v.toMul = a g (a h v.toMul)
        rw [map_mul, MulAut.mul_apply] }
  let σ := LinearEquiv.ofBijective (action x) (a x).toAdditive.bijective
  have ht : σ.toLinearMap ^ p ^ n = 1 := by
    change (action x) ^ p ^ n = 1
    exact (action.map_pow x (p^n)).symm.trans ((congrArg action hn).trans action.map_one)
  obtain ⟨D, hd, hker, hcay⟩ := Cayley.exists_transform hodd σ n ht
  obtain ⟨S, hS, hanti, hneg⟩ := NilpotentReflection.exists_reflection D hd
  let T : MulAut B :=
    { toFun := fun w ↦ (S (Additive.ofMul w)).toMul
      invFun := fun w ↦ (S (Additive.ofMul w)).toMul
      map_mul' := fun a b ↦ S.map_add (Additive.ofMul a) (Additive.ofMul b)
      left_inv := fun w ↦ hS (Additive.ofMul w)
      right_inv := fun w ↦ hS (Additive.ofMul w) }
  have hT : Function.Involutive T := fun w ↦ hS (Additive.ofMul w)
  have hrev : SemiconjBy T (a x) (a x⁻¹) := by
    apply DFunLike.ext
    intro w
    have hi (v : Additive B) : σ.symm v = action x⁻¹ v := by
      apply σ.injective
      rw [σ.apply_symm_apply]
      change v = (action x * action x⁻¹) v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    exact (hcay S hanti (Additive.ofMul w)).trans (hi _)
  exact ⟨T, hT, hrev, fun w hw ↦ hneg (Additive.ofMul w) ((hker _).mpr hw)⟩

theorem exists_involution_of_cyclic_quotient [Finite G] [Nontrivial G]
    (p : ℕ) [Fact p.Prime] (hodd : 2 < p) (hG : IsPGroup p G)
    (W : Subgroup G) [W.Normal] (hW : IsElementaryAt p W) [IsCyclic (G ⧸ W)] :
    ∃ a : MulAut G, orderOf a = 2 := by
  classical
  obtain ⟨x, hgen⟩ := CyclicExtension.exists_normal_forms W
  letI : CommGroup W :=
    { (inferInstance : Group W) with
      mul_comm := fun a b ↦ Subtype.ext (hW.2 a.val a.property b.val b.property) }
  letI : Module (ZMod p) (Additive W) := AddCommGroup.zmodModule
    (fun w ↦ show w.toMul ^ p = 1 from Subtype.ext (hW.1 _ w.toMul.2))
  obtain ⟨n, hn⟩ := hG x
  obtain ⟨T, hT, hrev, hneg⟩ :=
    coefficient_reflection p hodd (MulAut.conjNormal (H := W)) x n hn
  have hfix (w : W) (hw : Commute x w.val) : T w = w⁻¹ := by
    apply hneg
    change (MulAut.conjNormal (H := W) x) w = w
    apply Subtype.ext
    change x * w.val * x⁻¹ = w.val
    rw [hw.eq]
    simp [mul_assoc]
  obtain ⟨a, ha, hx, hres⟩ := CyclicExtension.lift_reflection W x hgen T hT hrev hfix
  refine ⟨a, orderOf_eq_prime ha ?_⟩
  intro h1
  rw [h1, MulAut.one_apply] at hx
  have hodd' : p ≠ 2 := by omega
  have hxx : x = 1 := eq_one_of_sq_eq_one hodd' hG
    ((pow_two x).trans ((congrArg (fun y ↦ x * y) hx).trans (mul_inv_cancel x)))
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨w, i, rfl⟩ := hgen g
  have hw := hres w
  rw [h1, MulAut.one_apply, hfix w (by rw [hxx]; exact Commute.one_left _)] at hw
  have hww : w.val = 1 := eq_one_of_sq_eq_one hodd' hG
    ((pow_two w.val).trans ((congrArg (fun y : G ↦ w.val * y) hw).trans (mul_inv_cancel w.val)))
  exact hg (by simp [hxx, hww])

end MannOdd.CyclicKernel

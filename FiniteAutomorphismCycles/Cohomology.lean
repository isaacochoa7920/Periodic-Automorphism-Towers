import FiniteAutomorphismCycles.Imports

noncomputable section
open CategoryTheory Module groupCohomology
namespace MannOdd.Restriction
universe u
variable {k G : Type u} [Field k] [Group G]

def principal (A : Rep k G) : A →ₗ[k] cocycles₁ A :=
  (d₀₁ A).hom.codRestrict (cocycles₁ A) (fun a => d₀₁_apply_mem_cocycles₁ a)

@[simp] theorem principal_apply (A : Rep k G) (a : A) (g : G) :
    principal A a g = A.ρ g a - a := rfl

theorem ker_principal (A : Rep k G) : LinearMap.ker (principal A) = A.ρ.invariants := by
  unfold principal
  rw [LinearMap.ker_codRestrict, d₀₁_ker_eq_invariants]

/-- The quotient description supplies the same dimension formula at every phase. -/
theorem principal_surjective_of_finrank_zero (A : Rep k G) [Fintype G] [FiniteDimensional k A]
    (h : finrank k (H1 A) = 0) : Function.Surjective (principal A) := by
  rw [(H1Iso A).toLinearEquiv.finrank_eq] at h
  change finrank k (cocycles₁ A ⧸ LinearMap.range (principal A)) = 0 at h
  have hs := Module.finrank_zero_iff.mp h
  intro z
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (hs.elim ((LinearMap.range (principal A)).mkQ z) 0)

theorem cocycleDimension (A : Rep k G) [Fintype G] [FiniteDimensional k A] :
    finrank k (cocycles₁ A) + finrank k A.ρ.invariants =
      finrank k A + finrank k (H1 A) := by
  have hq : finrank k (H1 A) + finrank k (LinearMap.range (principal A)) =
      finrank k (cocycles₁ A) :=
    by
      rw [(H1Iso A).toLinearEquiv.finrank_eq]
      exact Submodule.finrank_quotient_add_finrank (LinearMap.range (principal A))
  have hn := (principal A).finrank_range_add_finrank_ker
  rw [ker_principal] at hn
  omega

def mapCocycles {A B : Rep k G} (f : A ⟶ B) :
    cocycles₁ A →ₗ[k] cocycles₁ B where
  toFun z := ⟨fun g => f.hom (z g), by
    apply (mem_cocycles₁_iff _).2
    intro g h
    have hz : z (g * h) = A.ρ g (z h) + z g := (mem_cocycles₁_iff _).1 z.2 g h
    rw [hz, map_add, Rep.hom_comm_apply]⟩
  map_add' x y := by
    apply cocycles₁_ext
    intro g
    exact map_add f.hom.toLinearMap (x g) (y g)
  map_smul' s x := by
    apply cocycles₁_ext
    intro g
    exact map_smul f.hom.toLinearMap s (x g)

@[simp] theorem mapCocycles_apply {A B : Rep k G} (f : A ⟶ B)
    (z : cocycles₁ A) (g : G) : mapCocycles f z g = f.hom (z g) := rfl

theorem mapCocycles_principal {A B : Rep k G} (f : A ⟶ B) (a : A) :
    mapCocycles f (principal A a) = principal B (f.hom a) := by
  apply cocycles₁_ext
  intro g
  simp only [mapCocycles_apply, principal_apply, map_sub, Rep.hom_comm_apply]

theorem mapCocycles_injective {A B : Rep k G} (f : A ⟶ B)
    (hi : Function.Injective f.hom) : Function.Injective (mapCocycles f) := by
  intro x y h
  apply cocycles₁_ext
  intro g
  exact hi (congrArg (fun z : cocycles₁ B => z g) h)

theorem mapCocycles_exact {A B C : Rep k G} (i : A ⟶ B) (q : B ⟶ C)
    (hi : Function.Injective i.hom) (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap) :
    LinearMap.range (mapCocycles i) = LinearMap.ker (mapCocycles q) := by
  classical
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply cocycles₁_ext
    intro g
    have hz : i.hom (x g) ∈ LinearMap.ker q.hom.toLinearMap :=
      hex ▸ (show i.hom (x g) ∈ LinearMap.range i.hom.toLinearMap from ⟨x g, rfl⟩)
    exact hz
  · intro hz
    have hzero := LinearMap.mem_ker.mp hz
    have vals (g : G) : ∃ a : A, i.hom a = z g := by
      have zker : z g ∈ LinearMap.ker q.hom.toLinearMap :=
        congrArg (fun y : cocycles₁ C => y g) hzero
      rw [← hex] at zker
      exact zker
    choose a ha using vals
    have za : a ∈ cocycles₁ A := by
      apply (mem_cocycles₁_iff _).2
      intro g h
      apply hi
      rw [map_add, Rep.hom_comm_apply, ha, ha, ha]
      exact (mem_cocycles₁_iff _).1 z.2 g h
    exact ⟨⟨a, za⟩, cocycles₁_ext ha⟩

theorem mapCocycles_range_of_acyclic {B C : Rep k G} (q : B ⟶ C)
    (hq : Function.Surjective q.hom) (hB : Function.Surjective (principal B)) :
    LinearMap.range (mapCocycles q) = LinearMap.range (principal C) := by
  ext z
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨x, rfl⟩ := hB b
    exact ⟨q.hom x, (mapCocycles_principal q x).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨b, rfl⟩ := hq c
    exact ⟨principal B b, mapCocycles_principal q b⟩

theorem fixedEuler [Fintype G] {A B C : Rep k G}
    [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]
    (i : A ⟶ B) (q : B ⟶ C) (hi : Function.Injective i.hom)
    (hq : Function.Surjective q.hom) (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    (hB : Function.Surjective (principal B)) :
    finrank k (H1 A) + finrank k B.ρ.invariants =
      finrank k A.ρ.invariants + finrank k C.ρ.invariants := by
  have hspaces := q.hom.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq, finrank_top, ← hex, LinearMap.finrank_range_of_inj hi] at hspaces
  have hz := (mapCocycles q).finrank_range_add_finrank_ker
  rw [← mapCocycles_exact i q hi hex,
    LinearMap.finrank_range_of_inj (mapCocycles_injective i hi),
    mapCocycles_range_of_acyclic q hq hB] at hz
  have hb := (principal B).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hB, finrank_top, ker_principal] at hb
  have hc := (principal C).finrank_range_add_finrank_ker
  rw [ker_principal] at hc
  have ha := cocycleDimension A
  omega

theorem restrictionBound [Fintype G] {A B C E : Rep k G}
    [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]
    [FiniteDimensional k E] (i : A ⟶ B) (q : B ⟶ C) (j : C ⟶ E)
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap) (hj : Function.Injective j.hom)
    (hB : Function.Surjective (principal B)) (index generators relations : ℕ)
    (bFixed : finrank k B.ρ.invariants = index * generators)
    (eFixed : finrank k E.ρ.invariants = index * relations) :
    finrank k (H1 A) + index * generators ≤ finrank k A.ρ.invariants + index * relations := by
  let jFixed : C.ρ.invariants →ₗ[k] E.ρ.invariants :=
    ((Rep.invariantsFunctor k G).map j).hom
  have hjFixed : Function.Injective jFixed := by
    intro x y h
    apply Subtype.ext
    exact hj (congrArg (fun z : E.ρ.invariants => (z : E)) h)
  have hle := LinearMap.finrank_le_finrank_of_injective hjFixed
  rw [← bFixed, ← eFixed, fixedEuler i q hi hq hex hB]
  exact Nat.add_le_add_left hle _

def cofree (k Q X : Type u) [Field k] [Group Q] [AddCommGroup X] [Module k X] : Rep k Q :=
  Rep.of (X := Q → X) {
    toFun := fun g => {
      toFun := fun f x => f (x * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    map_one' := by
      ext f x
      change f (x * 1) = f x
      rw [mul_one]
    map_mul' := by
      intro g h
      ext f x
      change f (x * (g * h)) = f ((x * g) * h)
      rw [mul_assoc] }

abbrev restrictRep {Q D : Type u} [Group Q] [Group D] (φ : D →* Q) (A : Rep k Q) : Rep k D :=
  Rep.of (A.ρ.comp φ)

private def homOfLinear {A B : Rep k G} (f : A →ₗ[k] B)
    (h : ∀ g a, f (A.ρ g a) = B.ρ g (f a)) : A ⟶ B where
  hom'.toLinearMap := f
  hom'.isIntertwining' g := by ext x; exact h g x

def restrictHom {Q D : Type u} [Group Q] [Group D] (φ : D →* Q)
    {A B : Rep k Q} (f : A ⟶ B) : restrictRep φ A ⟶ restrictRep φ B :=
  homOfLinear f.hom.toLinearMap fun g a => Rep.hom_comm_apply f (φ g) a

variable {Q X : Type u} [Group Q] [AddCommGroup X] [Module k X]

private def representative (D : Subgroup Q) (x : Q) : Q := (x : Q ⧸ D).out

private theorem representative_mul (D : Subgroup Q) (x : Q) (g : D) :
    representative D (x * g) = representative D x :=
  congrArg Quotient.out (QuotientGroup.mk_mul_of_mem x g.2)

private def coordinate (D : Subgroup Q) (x : Q) : D :=
  ⟨(representative D x)⁻¹ * x, QuotientGroup.eq.mp (Quotient.out_eq' _)⟩

private theorem representative_coordinate (D : Subgroup Q) (x : Q) :
    representative D x * (coordinate D x : Q) = x := by
  change representative D x * ((representative D x)⁻¹ * x) = x
  simp

private theorem coordinate_mul (D : Subgroup Q) (x : Q) (g : D) :
    coordinate D (x * g) = coordinate D x * g := by
  apply Subtype.ext
  change (representative D (x * g))⁻¹ * (x * g) = ((representative D x)⁻¹ * x) * g
  rw [representative_mul, mul_assoc]

def restrictedCofreeFixed (D : Subgroup Q) :
    (restrictRep D.subtype (cofree k Q X)).ρ.invariants ≃ₗ[k] ((Q ⧸ D) → X) where
  toFun f c := f.1 c.out
  invFun w := ⟨fun x => w (x : Q ⧸ D), fun g => by
    funext x
    exact congrArg w (QuotientGroup.mk_mul_of_mem x g.2)⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change f.1 (representative D x) = f.1 x
    have heq := congrFun (f.2 (coordinate D x)) (representative D x)
    change f.1 (representative D x * (coordinate D x : Q)) = f.1 (representative D x) at heq
    rw [representative_coordinate] at heq
    exact heq.symm
  right_inv w := by
    funext c
    exact congrArg w (Quotient.out_eq' c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictedCofreeFixed_finrank [Finite Q] [FiniteDimensional k X] (D : Subgroup Q) :
    finrank k (restrictRep D.subtype (cofree k Q X)).ρ.invariants = D.index * finrank k X := by
  classical
  letI := Fintype.ofFinite (Q ⧸ D)
  rw [(restrictedCofreeFixed D).finrank_eq, Module.finrank_pi_fintype]
  simp [Subgroup.index, Nat.card_eq_fintype_card]

theorem restrictedCofree_acyclic (D : Subgroup Q) :
    Function.Surjective (principal (restrictRep D.subtype (cofree k Q X))) := by
  intro z
  let w : Q → X := fun x => z (coordinate D x) (representative D x)
  refine ⟨w, cocycles₁_ext fun g => ?_⟩
  funext x
  change w (x * g) - w x = z g x
  have h := (mem_cocycles₁_iff _).1 z.2 (coordinate D x) g
  have hp := congrFun h (representative D x)
  change z (coordinate D x * g) (representative D x) =
    z g (representative D x * (coordinate D x : Q)) + z (coordinate D x) (representative D x) at hp
  rw [representative_coordinate] at hp
  simp only [w, representative_mul, coordinate_mul, hp, add_sub_cancel_right]

def cofreeFixed : (cofree k Q X).ρ.invariants ≃ₗ[k] X where
  toFun f := f.1 1
  invFun x := ⟨fun _ => x, fun _ => rfl⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    have h := congrFun (f.2 x) (1 : Q)
    change f.1 (1 * x) = f.1 1 at h
    simpa using h.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cofree_acyclic : Function.Surjective (principal (cofree k Q X)) := by
  intro z
  refine ⟨fun x => z x 1, cocycles₁_ext fun g => ?_⟩
  funext x
  change z (x * g) 1 - z x 1 = z g x
  have h := congrFun ((mem_cocycles₁_iff _).1 z.2 x g) (1 : Q)
  change z (x * g) 1 = z g (1 * x) + z x 1 at h
  rw [one_mul] at h
  rw [h, add_sub_cancel_right]

def quotientRange {A B : Rep k G} (i : A ⟶ B) : Rep k G :=
  let S := LinearMap.range i.hom.toLinearMap
  let stable (g : G) : S ≤ S.comap (B.ρ g) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨A.ρ g a, Rep.hom_comm_apply i g a⟩
  Rep.of (X := B ⧸ S) {
    toFun := fun g => S.mapQ S (B.ρ g) (stable g)
    map_one' := by
      apply LinearMap.ext
      intro x
      obtain ⟨b, rfl⟩ := S.mkQ_surjective x
      change S.mkQ (B.ρ 1 b) = S.mkQ b
      rw [map_one]
      rfl
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro x
      obtain ⟨b, rfl⟩ := S.mkQ_surjective x
      change S.mkQ (B.ρ (g * h) b) = S.mkQ (B.ρ g (B.ρ h b))
      rw [map_mul]
      rfl }

def quotientRangeMap {A B : Rep k G} (i : A ⟶ B) : B ⟶ quotientRange i :=
  homOfLinear (LinearMap.range i.hom.toLinearMap).mkQ fun _ _ => rfl

theorem quotientRangeMap_surjective {A B : Rep k G} (i : A ⟶ B) :
    Function.Surjective (quotientRangeMap i).hom :=
  (LinearMap.range i.hom.toLinearMap).mkQ_surjective

theorem quotientRangeMap_exact {A B : Rep k G} (i : A ⟶ B) :
    LinearMap.range i.hom.toLinearMap = LinearMap.ker (quotientRangeMap i).hom.toLinearMap :=
  (LinearMap.range i.hom.toLinearMap).ker_mkQ.symm

variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P]

theorem injective_of_trivial_fixed_kernel (hp : IsPGroup p P)
    {A B : Rep (ZMod p) P} [FiniteDimensional (ZMod p) A] (i : A ⟶ B)
    (hinv : ∀ a : A.ρ.invariants, i.hom a.1 = 0 → a.1 = 0) :
    Function.Injective i.hom := by
  apply LinearMap.ker_eq_bot.mp
  let K := LinearMap.ker i.hom.toLinearMap
  change K = ⊥
  by_contra hK
  haveI : Nontrivial K := Submodule.nontrivial_iff_ne_bot.2 hK
  letI : MulAction P K := {
    smul := fun g a => ⟨A.ρ g a.1, by
      change i.hom (A.ρ g a.1) = 0
      rw [Rep.hom_comm_apply, show i.hom a.1 = 0 from a.2, map_zero]⟩
    one_smul := fun a => Subtype.ext (by
      change A.ρ 1 a.1 = a.1
      rw [map_one]
      rfl)
    mul_smul := fun g h a => Subtype.ext (by
      change A.ρ (g * h) a.1 = A.ρ g (A.ρ h a.1)
      rw [map_mul]
      rfl) }
  have hcard : p ∣ Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
    exact dvd_pow_self _ (ne_of_gt (Module.finrank_pos_iff.mpr inferInstance))
  have hzero : (0 : K) ∈ MulAction.fixedPoints P K := by
    intro g
    exact Subtype.ext (map_zero (A.ρ g))
  haveI : Finite K := Module.finite_of_finite (ZMod p)
  obtain ⟨b, hb, hb'⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hcard hzero
  apply hb'
  apply Subtype.ext
  exact (hinv ⟨b.1, fun g => congrArg Subtype.val (hb g)⟩ b.2).symm

theorem exists_cofree_embedding (hp : IsPGroup p P) (A : Rep (ZMod p) P)
    [FiniteDimensional (ZMod p) A] :
    ∃ i : A ⟶ cofree (ZMod p) P A.ρ.invariants, Function.Injective i.hom := by
  obtain ⟨l, hl⟩ := A.ρ.invariants.subtype.exists_leftInverse_of_injective A.ρ.invariants.ker_subtype
  let f : A →ₗ[ZMod p] (P → A.ρ.invariants) := LinearMap.pi fun g => l.comp (A.ρ g)
  let i : A ⟶ cofree (ZMod p) P A.ρ.invariants := homOfLinear f (by
    intro g a
    funext x
    change l (A.ρ x (A.ρ g a)) = l (A.ρ (x * g) a)
    rw [map_mul]
    rfl)
  refine ⟨i, injective_of_trivial_fixed_kernel hp i ?_⟩
  intro a ha
  have h := congrFun ha (1 : P)
  change l (A.ρ 1 a.1) = 0 at h
  rw [a.2 1] at h
  have hh : l a.1 = a := LinearMap.congr_fun hl a
  rw [hh] at h
  exact congrArg Subtype.val h

theorem subgroupRestrictionInequality [Finite P] (hp : IsPGroup p P)
    (D : Subgroup P) (A : Rep (ZMod p) P) [FiniteDimensional (ZMod p) A] :
    finrank (ZMod p) (H1 (restrictRep D.subtype A)) + D.index * finrank (ZMod p) A.ρ.invariants ≤
      finrank (ZMod p) (restrictRep D.subtype A).ρ.invariants + D.index * finrank (ZMod p) (H1 A) := by
  classical
  letI := Fintype.ofFinite P
  letI := Fintype.ofFinite D
  let B := cofree (ZMod p) P A.ρ.invariants
  haveI : FiniteDimensional (ZMod p) B := by
    change FiniteDimensional (ZMod p) (P → A.ρ.invariants)
    infer_instance
  obtain ⟨i, hi⟩ := exists_cofree_embedding hp A
  let C := quotientRange i
  haveI : FiniteDimensional (ZMod p) C := by
    change FiniteDimensional (ZMod p) (B ⧸ LinearMap.range i.hom.toLinearMap)
    infer_instance
  let q : B ⟶ C := quotientRangeMap i
  have hq : Function.Surjective q.hom := quotientRangeMap_surjective i
  have hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap := quotientRangeMap_exact i
  have hC : finrank (ZMod p) C.ρ.invariants = finrank (ZMod p) (H1 A) := by
    have e := fixedEuler (B := B) (C := C) i q hi hq hex cofree_acyclic
    rw [(cofreeFixed (k := ZMod p) (Q := P) (X := A.ρ.invariants)).finrank_eq] at e
    omega
  let E := cofree (ZMod p) P C.ρ.invariants
  haveI : FiniteDimensional (ZMod p) E := by
    change FiniteDimensional (ZMod p) (P → C.ρ.invariants)
    infer_instance
  obtain ⟨j, hj⟩ := exists_cofree_embedding hp C
  haveI : FiniteDimensional (ZMod p) (restrictRep D.subtype A) := ‹FiniteDimensional (ZMod p) A›
  haveI : FiniteDimensional (ZMod p) (restrictRep D.subtype B) := ‹FiniteDimensional (ZMod p) B›
  haveI : FiniteDimensional (ZMod p) (restrictRep D.subtype C) := ‹FiniteDimensional (ZMod p) C›
  haveI : FiniteDimensional (ZMod p) (restrictRep D.subtype E) := ‹FiniteDimensional (ZMod p) E›
  apply restrictionBound (B := restrictRep D.subtype B) (C := restrictRep D.subtype C)
    (E := restrictRep D.subtype E) (restrictHom D.subtype i) (restrictHom D.subtype q)
    (restrictHom D.subtype j) hi hq hex hj (restrictedCofree_acyclic D)
  · exact restrictedCofreeFixed_finrank D
  · rw [← hC]
    exact restrictedCofreeFixed_finrank D

def normSum (A : Rep k G) (g : G) (n : ℕ) : A →ₗ[k] A :=
  ∑ t ∈ Finset.range n, A.ρ (g ^ t)

private theorem normSum_succ (A : Rep k G) (g : G) (n : ℕ) :
    normSum A g (n + 1) = normSum A g n + A.ρ (g ^ n) :=
  Finset.sum_range_succ _ _

private theorem normSum_add (A : Rep k G) (g : G) (m n : ℕ) (v : A) :
    normSum A g (m + n) v = A.ρ (g ^ m) (normSum A g n v) + normSum A g m v := by
  induction n with
  | zero => simp [normSum]
  | succ n ih =>
    rw [Nat.add_succ, normSum_succ, normSum_succ A g n, LinearMap.add_apply,
      LinearMap.add_apply, map_add, ih, pow_add, map_mul]
    change (_ + _) + A.ρ (g ^ m) (A.ρ (g ^ n) v) = (_ + _) + _
    abel

theorem cocycle_pow (A : Rep k G) (z : cocycles₁ A) (g : G) (n : ℕ) :
    z (g ^ n) = normSum A g n (z g) := by
  induction n with
  | zero => simp [normSum]
  | succ n ih =>
    have h : z (g ^ n * g) = A.ρ (g ^ n) (z g) + z (g ^ n) := (mem_cocycles₁_iff _).1 z.2 _ _
    rw [pow_succ, h, ih, normSum_succ, LinearMap.add_apply, add_comm]

def cyclicNorm (A : Rep k G) (g : G) : A →ₗ[k] A := normSum A g (orderOf g)

private theorem normSum_eq_of_pow_eq (A : Rep k G) (g : G) {v : A}
    (hv : cyclicNorm A g v = 0) {a b : ℕ} (he : g ^ a = g ^ b) :
    normSum A g a v = normSum A g b v := by
  have hper : Function.Periodic (fun n => normSum A g n v) (orderOf g) := by
    intro n
    change normSum A g (n + orderOf g) v = normSum A g n v
    rw [normSum_add, show normSum A g (orderOf g) v = 0 from hv, map_zero, zero_add]
  exact (hper.map_mod_nat a).symm.trans ((congrArg (fun c => normSum A g c v)
    (pow_inj_mod.mp he)).trans (hper.map_mod_nat b))

def cyclicCocycleEquiv [Finite G] (A : Rep k G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) : cocycles₁ A ≃ₗ[k] LinearMap.ker (cyclicNorm A g) := by
  classical
  have powers (x : G) : ∃ n : ℕ, g ^ n = x := mem_powers_iff_mem_zpowers.2 (hg x)
  choose idx hidx using powers
  let ev : cocycles₁ A →ₗ[k] LinearMap.ker (cyclicNorm A g) := {
    toFun := fun z => ⟨z g, by
      change normSum A g (orderOf g) (z g) = 0
      rw [← cocycle_pow, pow_orderOf_eq_one, cocycles₁_map_one]⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective ev ⟨?_, ?_⟩
  · intro a b he
    have he' : a g = b g := congrArg Subtype.val he
    apply cocycles₁_ext
    intro x
    rw [← hidx x, cocycle_pow, cocycle_pow, he']
  · rintro ⟨v, hv⟩
    let z : G → A := fun x => normSum A g (idx x) v
    have hz : z ∈ cocycles₁ A := by
      apply (mem_cocycles₁_iff _).2
      intro x y
      change normSum A g (idx (x * y)) v = A.ρ x (normSum A g (idx y) v) + normSum A g (idx x) v
      calc
        _ = normSum A g (idx x + idx y) v :=
          normSum_eq_of_pow_eq A g hv (by rw [pow_add, hidx, hidx, hidx])
        _ = _ := by rw [normSum_add, hidx]
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    change normSum A g (idx g) v = v
    calc
      _ = normSum A g 1 v := normSum_eq_of_pow_eq A g hv ((hidx g).trans (pow_one g).symm)
      _ = _ := by simp [normSum]

theorem cyclicNorm_rank [Finite G] (A : Rep k G) [FiniteDimensional k A] (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    finrank k (LinearMap.range (cyclicNorm A g)) + finrank k (H1 A) =
      finrank k A.ρ.invariants := by
  classical
  letI := Fintype.ofFinite G
  have h := cocycleDimension A
  have he := (cyclicCocycleEquiv A g hg).finrank_eq
  have hr := (cyclicNorm A g).finrank_range_add_finrank_ker
  omega

theorem cyclicSubgroup_normRank [Finite P] (hp : IsPGroup p P) (A : Rep (ZMod p) P)
    [FiniteDimensional (ZMod p) A] (g : P) :
    (Subgroup.zpowers g).index * finrank (ZMod p) A.ρ.invariants ≤
      finrank (ZMod p) (LinearMap.range (cyclicNorm A g)) +
        (Subgroup.zpowers g).index * finrank (ZMod p) (H1 A) := by
  let D := Subgroup.zpowers g
  let d : D := ⟨g, Subgroup.mem_zpowers g⟩
  have hd (x : D) : x ∈ Subgroup.zpowers d := by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.2
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext hn⟩
  haveI : FiniteDimensional (ZMod p) (restrictRep D.subtype A) := ‹FiniteDimensional (ZMod p) A›
  have h := subgroupRestrictionInequality hp D A
  have he := cyclicNorm_rank (restrictRep D.subtype A) d hd
  have heq : cyclicNorm (restrictRep D.subtype A) d = cyclicNorm A g := by
    unfold cyclicNorm
    rw [← Subgroup.orderOf_coe d]
    rfl
  rw [heq] at he
  have he' : finrank (ZMod p) (LinearMap.range (cyclicNorm A g)) +
      finrank (ZMod p) (H1 (restrictRep D.subtype A)) =
      finrank (ZMod p) (restrictRep D.subtype A).ρ.invariants := he
  rw [← he'] at h
  change D.index * _ ≤ _ + D.index * _
  omega

theorem cyclicNorm_ne_zero_of_positive_defect [Finite P] (hp : IsPGroup p P)
    (A : Rep (ZMod p) P) [FiniteDimensional (ZMod p) A]
    (hpos : finrank (ZMod p) (H1 A) < finrank (ZMod p) A.ρ.invariants) (g : P) :
    cyclicNorm A g ≠ 0 := by
  intro h
  have hle := cyclicSubgroup_normRank hp A g
  rw [h, LinearMap.range_zero, finrank_bot, zero_add] at hle
  have hindex : 0 < (Subgroup.zpowers g).index :=
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hpos hindex)) hle

theorem normSum_eq_zero_of_quadratic (hodd : 2 < p) (A : Rep (ZMod p) P) (g : P)
    (hsq : (A.ρ g - 1) ^ 2 = 0) : normSum A g p = 0 := by
  have htri : p ∣ ∑ i ∈ Finset.range p, i := by
    have hd : p ∣ (∑ i ∈ Finset.range p, i) * 2 := by
      rw [Finset.sum_range_id_mul_two]
      exact dvd_mul_right p _
    exact ((Fact.out : p.Prime).dvd_mul.mp hd).resolve_right
      (fun h => (not_le_of_gt hodd) (Nat.le_of_dvd (by decide : 0 < 2) h))
  have hcast : (∑ i ∈ Finset.range p, (i : ZMod p)) = 0 := by
    rw [← Nat.cast_sum]
    exact (CharP.cast_eq_zero_iff (ZMod p) p _).2 htri
  have hdelta (w : A) : A.ρ g (A.ρ g w - w) = A.ρ g w - w := by
    have h := LinearMap.congr_fun hsq w
    change A.ρ g (A.ρ g w - w) - (A.ρ g w - w) = 0 at h
    exact sub_eq_zero.mp h
  have hpows (w : A) (n : ℕ) : A.ρ (g ^ n) w = w + (n : ZMod p) • (A.ρ g w - w) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul]
      change A.ρ g (A.ρ (g ^ n) w) = _
      rw [ih, map_add, map_smul, hdelta, Nat.cast_succ, add_smul, one_smul]
      abel
  apply LinearMap.ext
  intro w
  unfold normSum
  rw [LinearMap.sum_apply]
  simp only [hpows, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    ← Finset.sum_smul, hcast, zero_smul, add_zero, LinearMap.zero_apply]
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

theorem nonquadratic_of_positive_defect [Finite P] (hp : IsPGroup p P) (hodd : 2 < p)
    (A : Rep (ZMod p) P) [FiniteDimensional (ZMod p) A]
    (hpos : finrank (ZMod p) (H1 A) < finrank (ZMod p) A.ρ.invariants)
    (g : P) (hg : orderOf g = p) : (A.ρ g - 1) ^ 2 ≠ 0 := by
  intro hs
  apply cyclicNorm_ne_zero_of_positive_defect hp A hpos g
  simpa only [cyclicNorm, hg] using normSum_eq_zero_of_quadratic hodd A g hs

end MannOdd.Restriction
end

import FiniteAutomorphismCycles.RootGrowth

/-! Separate automorphisms of the two factors from central characters between them. -/

open scoped IsMulCommutative

namespace PeriodicAutomorphismSequences.AutCompleteProduct
open Subgroup HypercenterCertificates
variable {N K : Type*} [Group N] [Group K]

def centralInto : center N →* N × K := (center N).subtype.prod 1

theorem centralInto_mem_center (z : center N) : centralInto (K := K) z ∈ center (N × K) := by
  apply mem_center_iff.mpr
  intro x
  apply Prod.ext
  · exact mem_center_iff.mp z.property x.1
  · simp only [Prod.snd_mul, centralInto, MonoidHom.prod_apply, MonoidHom.one_apply,
      mul_one, one_mul]

def quotientInput : N × K →* Group.Abelianization K :=
  (Group.Abelianization.of : K →* Group.Abelianization K).comp (MonoidHom.snd N K)

theorem quotientInput_centralInto (z : center N) :
    quotientInput (centralInto (K := K) z) = 1 := map_one Group.Abelianization.of

theorem abelianization_conj (a k : K) :
    Group.Abelianization.of (MulAut.conj a k) = Group.Abelianization.of k := by
  simp only [MulAut.conj_apply, map_mul, map_inv]
  rw [mul_comm (Group.Abelianization.of a), mul_inv_cancel_right]

def ofParameters (χ : Group.Abelianization K →* center N) (β : MulAut N) (a : K) :
    MulAut (N × K) :=
  StableCentralCharacters.shear centralInto quotientInput centralInto_mem_center
    quotientInput_centralInto χ * MulEquiv.prodCongr β (MulAut.conj a)

@[simp] theorem ofParameters_apply (χ : Group.Abelianization K →* center N)
    (β : MulAut N) (a : K) (x : N × K) :
    ofParameters χ β a x = ((χ (Group.Abelianization.of x.2) : N) * β x.1, MulAut.conj a x.2) := by
  change ((χ (Group.Abelianization.of (MulAut.conj a x.2)) : N) * β x.1,
    1 * MulAut.conj a x.2) = _
  rw [abelianization_conj, one_mul]

def parameterHom : ((Group.Abelianization K →* center N) ⋊[postAction] MulAut N) × K →*
    MulAut (N × K) where
  toFun x := ofParameters x.1.left x.1.right x.2
  map_one' := by
    apply MulEquiv.ext
    intro x
    simp only [ofParameters_apply, Prod.fst_one, Prod.snd_one, SemidirectProduct.one_left,
      SemidirectProduct.one_right, MonoidHom.one_apply, Subgroup.coe_one, MulAut.one_apply,
      map_one, one_mul]
  map_mul' x y := by
    apply MulEquiv.ext
    intro z
    simp only [MulAut.mul_apply, ofParameters_apply, postAction]
    apply Prod.ext
    · change ((x.1.left (Group.Abelianization.of z.2) : N) *
          x.1.right (y.1.left (Group.Abelianization.of z.2))) * x.1.right (y.1.right z.1) =
        (x.1.left (Group.Abelianization.of (MulAut.conj y.2 z.2)) : N) *
          x.1.right ((y.1.left (Group.Abelianization.of z.2) : N) * y.1.right z.1)
      rw [abelianization_conj, map_mul, mul_assoc]
    · exact DFunLike.congr_fun (map_mul MulAut.conj x.2 y.2) z.2

theorem parameterHom_injective
    (hc : Function.Injective (MulAut.conj : K →* MulAut K)) :
    Function.Injective (parameterHom (N := N) (K := K)) := by
  intro x y hxy
  have hpoint (z : N × K) := DFunLike.congr_fun hxy z
  have hβ : x.1.right = y.1.right := by
    apply MulEquiv.ext
    intro n
    have he := congrArg Prod.fst (hpoint (n, 1))
    simpa only [parameterHom, MonoidHom.coe_mk, OneHom.coe_mk, ofParameters_apply,
      map_one, Subgroup.coe_one, one_mul] using he
  have hχ : x.1.left = y.1.left := by
    apply MonoidHom.ext
    intro k
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective (commutator K) k
    apply Subtype.ext
    have he := congrArg Prod.fst (hpoint (1, k))
    simpa only [parameterHom, MonoidHom.coe_mk, OneHom.coe_mk, ofParameters_apply,
      map_one, mul_one] using! he
  have ha : x.2 = y.2 := by
    apply hc
    apply MulEquiv.ext
    intro k
    simpa only [parameterHom, MonoidHom.coe_mk, OneHom.coe_mk, ofParameters_apply]
      using congrArg Prod.snd (hpoint (1, k))
  exact Prod.ext (SemidirectProduct.ext hχ hβ) ha

variable [Group.IsNilpotent N]

theorem aut_inl_snd (hc : center K = ⊥) (φ : MulAut (N × K)) (n : N) :
    (φ (n, 1)).2 = 1 := by
  apply (mem_hypercenter_nilpotent_prod_centerless hc _).mp
  apply (equiv_mem_hypercenter φ (n, 1)).mpr
  exact (mem_hypercenter_nilpotent_prod_centerless hc _).mpr rfl

theorem aut_prod_apply (hc : center K = ⊥) (φ : MulAut (N × K)) (z : N × K) :
    φ z = ((φ (z.1, 1)).1 * (φ (1, z.2)).1, (φ (1, z.2)).2) := by
  calc
    φ z = φ (z.1, 1) * φ (1, z.2) := by rw [← map_mul]; simp
    _ = _ := by
      apply Prod.ext
      · rfl
      · simp only [Prod.snd_mul, aut_inl_snd hc, one_mul]

def leftHom (φ : MulAut (N × K)) : N →* N :=
  (MonoidHom.fst N K).comp (φ.toMonoidHom.comp (MonoidHom.inl N K))

def rightHom (φ : MulAut (N × K)) : K →* K :=
  (MonoidHom.snd N K).comp (φ.toMonoidHom.comp (MonoidHom.inr N K))

variable [Finite N] [Finite K]

omit [Finite K] in
theorem leftHom_bijective (hc : center K = ⊥) (φ : MulAut (N × K)) :
    Function.Bijective (leftHom φ) := by
  have hi : Function.Injective (leftHom φ) := by
    intro x y h
    have he : φ (x, 1) = φ (y, 1) := Prod.ext h
      ((aut_inl_snd hc φ x).trans (aut_inl_snd hc φ y).symm)
    exact congrArg Prod.fst (φ.injective he)
  exact ⟨hi, Finite.surjective_of_injective hi⟩

omit [Finite N] in
theorem rightHom_bijective (hc : center K = ⊥) (φ : MulAut (N × K)) :
    Function.Bijective (rightHom φ) := by
  have hs : Function.Surjective (rightHom φ) := by
    intro k
    obtain ⟨z, hz⟩ := φ.surjective (1, k)
    refine ⟨z.2, ?_⟩
    have he := congrArg Prod.snd hz
    rw [aut_prod_apply hc] at he
    exact he
  exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩

noncomputable def leftAut (hc : center K = ⊥) (φ : MulAut (N × K)) : MulAut N :=
  MulEquiv.ofBijective (leftHom φ) (leftHom_bijective hc φ)

noncomputable def rightAut (hc : center K = ⊥) (φ : MulAut (N × K)) : MulAut K :=
  MulEquiv.ofBijective (rightHom φ) (rightHom_bijective hc φ)

omit [Finite K] in
theorem cross_central (hc : center K = ⊥) (φ : MulAut (N × K)) (k : K) :
    (φ (1, k)).1 ∈ center N := by
  apply mem_center_iff.mpr
  intro n
  obtain ⟨x, hx⟩ := (leftHom_bijective hc φ).2 n
  have he : φ (x, 1) * φ (1, k) = φ (1, k) * φ (x, 1) := by
    rw [← map_mul, ← map_mul]
    congr 1
    simp
  have he' := congrArg Prod.fst he
  change leftHom φ x * (φ (1, k)).1 = (φ (1, k)).1 * leftHom φ x at he'
  rwa [hx] at he'

def crossHom (hc : center K = ⊥) (φ : MulAut (N × K)) : K →* center N :=
  ((MonoidHom.fst N K).comp (φ.toMonoidHom.comp (MonoidHom.inr N K))).codRestrict
    (center N) (cross_central hc φ)

theorem parameterHom_surjective
    (hc : Function.Bijective (MulAut.conj : K →* MulAut K)) :
    Function.Surjective (parameterHom (N := N) (K := K)) := by
  intro φ
  have hK : center K = ⊥ := center_eq_bot_of_conj_injective hc.1
  obtain ⟨a, ha⟩ := hc.2 (rightAut hK φ)
  let χ := Group.Abelianization.lift (crossHom hK φ)
  refine ⟨(⟨χ, leftAut hK φ⟩, a), ?_⟩
  apply MulEquiv.ext
  intro z
  change ofParameters χ (leftAut hK φ) a z = φ z
  rw [ofParameters_apply, aut_prod_apply hK]
  apply Prod.ext
  · change (φ (1, z.2)).1 * (φ (z.1, 1)).1 = (φ (z.1, 1)).1 * (φ (1, z.2)).1
    exact (mem_center_iff.mp (cross_central hK φ z.2) _).symm
  · exact DFunLike.congr_fun ha z.2

noncomputable def autEquiv
    (hc : Function.Bijective (MulAut.conj : K →* MulAut K)) :
    MulAut (N × K) ≃* ((Group.Abelianization K →* center N) ⋊[postAction] MulAut N) × K :=
  (MulEquiv.ofBijective parameterHom
    ⟨parameterHom_injective hc.1, parameterHom_surjective hc⟩).symm

end PeriodicAutomorphismSequences.AutCompleteProduct

namespace PeriodicAutomorphismSequences
variable {A : Type*} [CommGroup A] [Finite A]

theorem card_le_two_of_subsingleton_aut [Subsingleton (MulAut A)] :
    Nat.card A ≤ 2 := by
  classical
  by_contra h
  have hlarge : 2 < Nat.card A := lt_of_not_ge h
  letI : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hInv : (MulEquiv.inv A : MulAut A) = 1 := Subsingleton.elim _ _
  have hpow (a : A) : a ^ 2 = 1 := by
    have ha : a⁻¹ = a := congrArg (fun f : MulAut A => f a) hInv
    rw [pow_two]
    calc
      a * a = a⁻¹ * a := congrArg (fun b => b * a) ha.symm
      _ = 1 := inv_mul_cancel a
  have hA : IsPGroup 2 A := fun a => ⟨1, by simpa using! hpow a⟩
  obtain ⟨χ, hχ⟩ := exists_surjective_character_of_dvd 2
    (hA.card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card))
  have hk : χ.ker ≠ ⊥ := by
    intro hb
    have hi := (MonoidHom.ker_eq_bot_iff χ).mp hb
    have hle : Nat.card A ≤ Nat.card (Multiplicative (ZMod 2)) :=
      Nat.card_le_card_of_injective χ hi
    change Nat.card A ≤ Nat.card (ZMod 2) at hle
    rw [Nat.card_zmod] at hle
    omega
  letI : Nontrivial χ.ker := (Subgroup.nontrivial_iff_ne_bot χ.ker).mpr hk
  obtain ⟨z, hz⟩ := exists_ne (1 : χ.ker)
  obtain ⟨a, ha⟩ := hχ (Multiplicative.ofAdd (1 : ZMod 2))
  have hp (x : χ.ker) : x ^ 2 = 1 := Subtype.ext (hpow x)
  let τ := StableCentralCharacters.shear χ.ker.subtype χ
    (fun x => by simp [CommGroup.center_eq_top]) (fun x => x.property)
    (TwoCentralShears.cyclicCharacter 2 hp z)
  have ht : τ = 1 := Subsingleton.elim _ _
  have he := congrArg (fun f : MulAut A => f a) ht
  change (((TwoCentralShears.cyclicCharacter 2 hp z) (χ a) : χ.ker) : A) * a = a at he
  rw [ha, TwoCentralShears.cyclicCharacter_gen] at he
  apply hz
  exact Subtype.ext (mul_right_cancel (he.trans (one_mul a).symm))

end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup TwoRoots
variable {A : Type*} [Group A] [Finite A]

theorem rootsCard_target_le_hom (p : ℕ) {Z : Type*} [CommGroup Z] [Finite Z]
    (q : A →* Multiplicative (ZMod p)) (hq : Function.Surjective q) :
    rootsCard Z p ≤ rootsCard (A →* Z) p := by
  let D := (powMonoidHom p : Z →* Z).ker
  have hD (d : D) : d ^ p = 1 := Subtype.ext d.property
  let f : Roots Z p → Roots (A →* Z) p := fun d =>
    ⟨D.subtype.comp ((TwoCentralShears.cyclicCharacter p hD (show D from d)).comp q), by
      ext a
      change ((TwoCentralShears.cyclicCharacter p hD (show D from d) (q a) : D) : Z) ^ p = 1
      exact (TwoCentralShears.cyclicCharacter p hD (show D from d) (q a)).property⟩
  apply Nat.card_le_card_of_injective f
  intro x y he
  obtain ⟨a, ha⟩ := hq (Multiplicative.ofAdd (1 : ZMod p))
  have h := congrArg (fun g : Roots (A →* Z) p => g.val a) he
  change ((TwoCentralShears.cyclicCharacter p hD (show D from x) (q a) : D) : Z) =
    ((TwoCentralShears.cyclicCharacter p hD (show D from y) (q a) : D) : Z) at h
  rw [ha, TwoCentralShears.cyclicCharacter_gen, TwoCentralShears.cyclicCharacter_gen] at h
  exact Subtype.ext h

theorem rootsCard_center_product_lower (p : ℕ)
    {X Y : Type*} [CommGroup X] [Group Y] [Finite X] [Finite Y] :
    rootsCard X p * rootsCard (center Y) p ≤ rootsCard (center (X × Y)) p := by
  let f : Roots X p × Roots (center Y) p → Roots (center (X × Y)) p := fun (x,y) =>
    ⟨⟨(x.1, y.1.1), Subgroup.mem_center_iff.mpr (fun w =>
        Prod.ext (mul_comm w.1 x.1) (Subgroup.mem_center_iff.mp y.1.property w.2))⟩, by
      apply Subtype.ext
      exact Prod.ext x.2 (congrArg Subtype.val y.2)⟩
  rw [rootsCard, rootsCard, rootsCard, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  intro x y he
  have h : (x.1.1, x.2.1.1) = (y.1.1, y.2.1.1) := congrArg
    (fun w : Roots (center (X × Y)) p => w.1.1) he
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Subtype.ext (Subtype.ext (congrArg Prod.snd h)))

omit [Finite A] in

theorem coprime_character_coordinate {H X B : Type*} [Group H] [Group X] [Group B]
    [Finite B] (d : H ≃* X × B) (hc : (Nat.card A).Coprime (Nat.card B))
    (f : A →* center H) (a : A) : (d (f a).val).2 = 1 := by
  let g : A →* B := (MonoidHom.snd _ _).comp
    (d.toMonoidHom.comp ((center H).subtype.comp f))
  change g a = 1
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes hc
    ((orderOf_map_dvd g a).trans (orderOf_dvd_natCard a)) (orderOf_dvd_natCard (g a))

omit [Finite A] in

theorem fixed_characters_square_eq_one {H X B : Type*}
    [Group H] [CommGroup X] [Group B] [Finite B]
    (d : H ≃* X × B) (hc : (Nat.card A).Coprime (Nat.card B))
    (hfix : ∀ (β : MulAut H) (f : A →* center H) (a : A), β (f a).val = (f a).val)
    (f : A →* center H) : f ^ 2 = 1 := by
  let inv : MulAut H := (d.trans (MulEquiv.prodCongr (MulEquiv.inv X) (MulEquiv.refl B))).trans d.symm
  apply MonoidHom.ext
  intro a
  apply Subtype.ext
  change (f a).val ^ 2 = 1
  apply d.injective
  rw [map_pow, map_one]
  apply Prod.ext
  · have hi := congrArg (fun x => (d x).1) (hfix inv f a)
    change (d (d.symm (((d (f a).val).1)⁻¹, (d (f a).val).2))).1 = _ at hi
    rw [MulEquiv.apply_symm_apply] at hi
    change (d (f a).val).1 ^ 2 = 1
    change (d (f a).val).1⁻¹ = (d (f a).val).1 at hi
    rw [pow_two]
    calc
      _ = (d (f a).val).1⁻¹ * (d (f a).val).1 := congrArg (fun x => x * (d (f a).val).1) hi.symm
      _ = 1 := inv_mul_cancel _
  · change (d (f a).val).2 ^ 2 = 1
    rw [coprime_character_coordinate d hc f a, one_pow]

omit [Finite A] in

theorem two_torsion_factor_card_le_two {H X B : Type*}
    [Group H] [CommGroup X] [Group B] [Finite X]
    (d : H ≃* X × B) (hpX : ∀ x : X, x ^ 2 = 1)
    (χ : A →* Multiplicative (ZMod 2)) (hs : Function.Surjective χ)
    (hfix : ∀ (β : MulAut H) (f : A →* center H) (a : A), β (f a).val = (f a).val) :
    Nat.card X ≤ 2 := by
  obtain ⟨a, ha⟩ := hs (Multiplicative.ofAdd (1 : ZMod 2))
  let j : X →* center H := (centerCongr d.symm).toMonoidHom.comp
    ((MonoidHom.inl X B).codRestrict (center (X × B)) (fun m =>
      Subgroup.mem_center_iff.mpr (fun y => Prod.ext (mul_comm y.1 m) (by simp))))
  have hj (m : X) : d (j m).val = (m, 1) := d.apply_symm_apply _
  have hauto (β : MulAut X) : β = 1 := by
    let β' : MulAut H := (d.trans (MulEquiv.prodCongr β (MulEquiv.refl B))).trans d.symm
    ext m
    let ψ : A →* center H := j.comp ((TwoCentralShears.cyclicCharacter 2 hpX m).comp χ)
    have he : ψ a = j m := by
      change j (TwoCentralShears.cyclicCharacter 2 hpX m (χ a)) = _
      rw [ha, TwoCentralShears.cyclicCharacter_gen]
    have hh := congrArg (fun y => (d y).1) (hfix β' ψ a)
    rw [he] at hh
    change (d (d.symm (β ((d (j m).val).1), (d (j m).val).2))).1 = (d (j m).val).1 at hh
    rw [MulEquiv.apply_symm_apply, hj] at hh
    exact hh
  letI : Subsingleton (MulAut X) := ⟨fun β γ => (hauto β).trans (hauto γ).symm⟩
  exact card_le_two_of_subsingleton_aut

section Cycle
variable {I : Type*} [Fintype I] (s : Equiv.Perm I)
    (A : Type*) [CommGroup A] [Finite A]
    (N : I → Type*) [∀ i, Group (N i)] [∀ i, Finite (N i)]
    [∀ i, Group.IsNilpotent (N i)]
    (α : ∀ i, N (s i) ≃* ((A →* center (N i)) ⋊[postAction] MulAut (N i)))
include α

theorem hom_cycle_character_fixed (i : I) (β : MulAut (N i))
    (f : A →* center (N i)) (a : A) : β (f a).val = (f a).val :=
  congrArg (fun ρ : MulAut (N i) →* MulAut (A →* center (N i)) => ((ρ β f) a).val)
    (postAction_trivial_on_cycle s A N α i)

theorem hom_cycle_actor_coprime (i : I) :
    (Nat.card A).Coprime (Nat.card (MulAut (N i))) := by
  classical
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hn
  letI : Fact p.Prime := ⟨hp⟩
  have hpA := hd.trans (Nat.gcd_dvd_left _ _)
  have hpB := hd.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨χ, hs⟩ := exists_surjective_character_of_dvd p hpA
  let c (j : I) := rootsCard (center (N j)) p
  have hmul (j : I) : c j * rootsCard (center (MulAut (N j))) p ≤ c (s j) := by
    calc
      _ ≤ rootsCard (A →* center (N j)) p * rootsCard (center (MulAut (N j))) p :=
        Nat.mul_le_mul_right _ (rootsCard_target_le_hom p χ hs)
      _ ≤ rootsCard (center ((A →* center (N j)) × MulAut (N j))) p :=
        rootsCard_center_product_lower p
      _ = _ := (rootsCard_congr p (centerCongr (homCycleProduct s A N α j))).symm
  have hmono (j : I) : c j ≤ c (s j) :=
    (Nat.le_mul_of_pos_right _ (rootsCard_pos (center (MulAut (N j))) p)).trans (hmul j)
  have he := stationary_of_le_successor s c hmono i
  have hb1 : rootsCard (center (MulAut (N i))) p = 1 := by
    have ht := hmul i
    rw [← he] at ht
    exact le_antisymm (Nat.le_of_mul_le_mul_left
      (by simpa only [mul_one] using! ht) (rootsCard_pos (center (N i)) p))
      (rootsCard_pos _ p)
  let d := homCycleProduct s A N α i
  let proj := (MonoidHom.snd _ _).comp d.toMonoidHom
  letI : Group.IsNilpotent (MulAut (N i)) := Group.nilpotent_of_surjective proj
    (fun b => ⟨d.symm (1,b), by simp [proj]⟩)
  exact ((rootsCard_eq_one_iff_not_dvd_card p).mp hb1)
    (dvd_card_center_of_nilpotent p hpB)

theorem hom_cycle_square_eq_one (i : I) (f : A →* center (N i)) : f ^ 2 = 1 := by
  obtain ⟨j, rfl⟩ := s.surjective i
  exact fixed_characters_square_eq_one (homCycleProduct s A N α j)
    (hom_cycle_actor_coprime s A N α j)
    (hom_cycle_character_fixed s A N α (s j)) f

theorem hom_cycle_card_le_two (i : I) : Nat.card (A →* center (N i)) ≤ 2 := by
  classical
  by_cases hM : Subsingleton (A →* center (N i))
  · letI := hM
    rw [Nat.card_unique]
    decide
  letI : Nontrivial (A →* center (N i)) := not_subsingleton_iff_nontrivial.mp hM
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htwo : 2 ∣ Nat.card A := by
    obtain ⟨f, hf⟩ := exists_ne (1 : A →* center (N i))
    have hex : ∃ a, f a ≠ 1 := by
      by_contra hn
      push Not at hn
      exact hf (MonoidHom.ext hn)
    obtain ⟨a, ha⟩ := hex
    have ht : (f a) ^ 2 = 1 := DFunLike.congr_fun (hom_cycle_square_eq_one s A N α i f) a
    exact (orderOf_eq_prime ht ha) ▸ (orderOf_map_dvd f a).trans (orderOf_dvd_natCard a)
  obtain ⟨χ, hs⟩ := exists_surjective_character_of_dvd 2 htwo
  exact two_torsion_factor_card_le_two (homCycleProduct s A N α i)
    (hom_cycle_square_eq_one s A N α i) χ hs
    (hom_cycle_character_fixed s A N α (s i))

theorem hom_cycle_interacting (i : I) [Nontrivial (A →* center (N i))] :
    Nat.card (A →* center (N i)) = 2 ∧ Odd (Nat.card (MulAut (N i))) ∧
      Nonempty (N (s i) ≃* Multiplicative (ZMod 2) × MulAut (N i)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (A →* center (N i)) = 2 :=
    le_antisymm (hom_cycle_card_le_two s A N α i) Finite.one_lt_card
  have hpA : 2 ∣ Nat.card A :=
    ((prime_dvd_centralHom_iff (A := A) (N := N i) 2).mp (by rw [hcard])).1
  have hodd : Odd (Nat.card (MulAut (N i))) :=
    Nat.coprime_two_left.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (by
        intro h
        have hd := Nat.dvd_gcd hpA h
        rw [(hom_cycle_actor_coprime s A N α i).gcd_eq_one] at hd
        have := Nat.le_of_dvd (by decide : 0 < 1) hd
        omega))
  let e : (A →* center (N i)) ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq hcard (Nat.card_zmod 2)
  exact ⟨hcard, hodd, ⟨(homCycleProduct s A N α i).trans
    (MulEquiv.prodCongr e (MulEquiv.refl _))⟩⟩

end Cycle
end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup

abbrev C2 := Multiplicative (ZMod 2)

theorem abelian_sylow_surjection {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} [Fact p.Prime] (P : Sylow p A) :
    ∃ r : A →* (P : Subgroup A), Function.Surjective r := by
  let n := (P : Subgroup A).index
  let r : A →* (P : Subgroup A) := (powMonoidHom n : A →* A).codRestrict P
    (fun a => (P : Subgroup A).pow_index_mem a)
  refine ⟨r, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := (P.isPGroup.powEquiv' P.not_dvd_index).surjective x
  exact ⟨(y : A), Subtype.ext (congrArg Subtype.val hy)⟩

theorem cyclic_of_binary_characters {P : Type*} [CommGroup P] [Finite P]
    (hP : IsPGroup 2 P) (hcard : Nat.card (P →* C2) ≤ 2) : IsCyclic P := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases ht : Subsingleton P
  · letI := ht
    exact ⟨1, fun x => ⟨0, by simp [Subsingleton.elim x 1]⟩⟩
  letI : Nontrivial P := not_subsingleton_iff_nontrivial.mp ht
  letI : Group.IsNilpotent P := hP.isNilpotent
  obtain ⟨χ, hs⟩ := exists_surjective_character_of_dvd 2
    (hP.card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card))
  obtain ⟨g, hg⟩ := hs (Multiplicative.ofAdd (1 : ZMod 2))
  have hχ : χ ≠ 1 := by
    intro h
    have := hg
    rw [h] at this
    exact (by decide : (0 : ZMod 2) ≠ 1) this
  letI : Nontrivial (P →* C2) := ⟨⟨χ, 1, hχ⟩⟩
  have hc : Nat.card (P →* C2) = 2 := le_antisymm hcard Finite.one_lt_card
  obtain ⟨z, _, hz⟩ := (Nat.card_eq_two_iff' (1 : P →* C2)).mp hc
  have heq (ψ : P →* C2) (hψ : ψ ≠ 1) : ψ = χ := (hz ψ hψ).trans (hz χ hχ).symm
  have hgen : zpowers g = ⊤ := by
    by_contra hn
    obtain ⟨q, ψ, hq, hψ, hk⟩ :=
      TwoInvariantCharacter.exists_surjective_prime_character (zpowers g) hn
    letI : NeZero q := ⟨hq.ne_zero⟩
    have htarget := hP.of_surjective ψ hψ
    obtain ⟨n, hn⟩ := htarget.exists_card_eq
    have hqpow : q ∣ 2 ^ n := by
      rw [← hn]
      change q ∣ Nat.card (ZMod q)
      rw [Nat.card_zmod]
    have hq2 : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_two hqpow
    subst q
    have hψne : ψ ≠ 1 := by
      intro he
      obtain ⟨a, ha⟩ := hψ (Multiplicative.ofAdd (1 : ZMod 2))
      rw [he] at ha
      exact (by decide : (0 : ZMod 2) ≠ 1) ha
    have hψg : ψ g = 1 := hk (mem_zpowers g)
    rw [heq ψ hψne, hg] at hψg
    exact (by decide : (1 : ZMod 2) ≠ 0) hψg
  exact ⟨g, fun x => mem_zpowers_iff.mp (hgen ▸ mem_top x)⟩

theorem sylow_two_cyclic_of_binary_characters {A : Type*} [CommGroup A] [Finite A]
    (hcard : Nat.card (A →* C2) ≤ 2) (P : Sylow 2 A) : IsCyclic P := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨r, hr⟩ := abelian_sylow_surjection P
  apply cyclic_of_binary_characters P.isPGroup
  refine le_trans ?_ hcard
  apply Nat.card_le_card_of_injective (fun f : (P : Subgroup A) →* C2 => f.comp r)
  intro f g he
  ext x
  obtain ⟨a, rfl⟩ := hr x
  exact DFunLike.congr_fun he a

section Cycle
variable {I : Type*} [Fintype I] (s : Equiv.Perm I)
    (A : Type*) [CommGroup A] [Finite A]
    (N : I → Type*) [∀ i, Group (N i)] [∀ i, Finite (N i)]
    [∀ i, Group.IsNilpotent (N i)]
    (α : ∀ i, N (s i) ≃* ((A →* center (N i)) ⋊[postAction] MulAut (N i)))
include α

theorem hom_cycle_interacting_source (i : I) [Nontrivial (A →* center (N i))]
    (P : Sylow 2 A) : Nontrivial P ∧ IsCyclic P := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hM, _, _⟩ := hom_cycle_interacting s A N α i
  have hpA : 2 ∣ Nat.card A :=
    ((prime_dvd_centralHom_iff (A := A) (N := N i) 2).mp (by rw [hM])).1
  have hpP : 2 ∣ Nat.card (P : Subgroup A) := by
    rw [← Subgroup.index_mul_card (P : Subgroup A)] at hpA
    exact (Nat.prime_two.dvd_mul.mp hpA).resolve_left P.not_dvd_index
  have hP : Nontrivial (P : Subgroup A) := by
    by_contra hn
    letI : Subsingleton (P : Subgroup A) := not_nontrivial_iff_subsingleton.mp hn
    rw [Nat.card_unique] at hpP
    omega
  refine ⟨hP, sylow_two_cyclic_of_binary_characters ?_ P⟩
  let M := A →* center (N i)
  let c : C2 ≃* M := mulEquivOfPrimeCardEq (Nat.card_zmod 2) hM
  let d := homCycleProduct s A N α i
  let j : C2 →* center (N (s i)) := (centerCongr d.symm).toMonoidHom.comp
    (((MonoidHom.inl M (MulAut (N i))).codRestrict _ (fun m =>
      Subgroup.mem_center_iff.mpr (fun y => Prod.ext (mul_comm y.1 m) (by simp)))).comp c.toMonoidHom)
  have hj : Function.Injective j := by
    intro x y h
    apply c.injective
    exact congrArg (fun z : center (M × MulAut (N i)) => z.val.1)
      ((centerCongr d.symm).injective h)
  refine le_trans ?_ (hom_cycle_card_le_two s A N α (s i))
  apply Nat.card_le_card_of_injective (fun f : A →* C2 => j.comp f)
  intro f g he
  ext a
  exact hj (DFunLike.congr_fun he a)

end Cycle
end PeriodicAutomorphismSequences

namespace HypercenterActorProduct
open Subgroup
variable {A B : Type*} [Group A] [Group B]

lemma hom_eq_one_of_coprime (hc : (Nat.card A).Coprime (Nat.card B))
    (f : A →* B) (x : A) : f x=1 := by
  have hr : Nat.card f.range=1 := Nat.eq_one_of_dvd_coprimes hc
    (Subgroup.card_range_dvd f) f.range.card_subgroup_dvd_card
  letI : Subsingleton f.range := (Nat.card_eq_one_iff_unique.mp hr).1
  exact congrArg (fun z : f.range => (z:B))
    (Subsingleton.elim (⟨f x,⟨x,rfl⟩⟩ : f.range) 1)

def inl : A →* A × B where
  toFun x := (x,1)
  map_one' := rfl
  map_mul' _ _ := by simp

def inr : B →* A × B where
  toFun y := (1,y)
  map_one' := rfl
  map_mul' _ _ := by simp

lemma aut_inl_snd (hc : (Nat.card A).Coprime (Nat.card B))
    (a : MulAut (A×B)) (x : A) : (a (x,1)).2=1 :=
  hom_eq_one_of_coprime hc ((MonoidHom.snd A B).comp (a.toMonoidHom.comp inl)) x

lemma aut_inr_fst (hc : (Nat.card A).Coprime (Nat.card B))
    (a : MulAut (A×B)) (y : B) : (a (1,y)).1=1 :=
  hom_eq_one_of_coprime hc.symm ((MonoidHom.fst A B).comp (a.toMonoidHom.comp inr)) y

lemma aut_prod_apply (hc : (Nat.card A).Coprime (Nat.card B))
    (a : MulAut (A×B)) (z : A×B) :
    a z=((a (z.1,1)).1,(a (1,z.2)).2) := by
  calc
    a z=a (z.1,1)*a (1,z.2) := by rw [← map_mul]; simp
    _ = _ := by
      apply Prod.ext
      · simp [aut_inr_fst hc]
      · simp [aut_inl_snd hc]

def leftHom (a : MulAut (A×B)) : A →* A :=
  (MonoidHom.fst A B).comp (a.toMonoidHom.comp inl)

def rightHom (a : MulAut (A×B)) : B →* B :=
  (MonoidHom.snd A B).comp (a.toMonoidHom.comp inr)

lemma leftHom_bijective (hc : (Nat.card A).Coprime (Nat.card B))
    (a : MulAut (A×B)) : Function.Bijective (leftHom a) := by
  constructor
  · intro x y h
    have he : a (x,1)=a (y,1) := Prod.ext h
      ((aut_inl_snd hc a x).trans (aut_inl_snd hc a y).symm)
    exact congrArg Prod.fst (a.injective he)
  · intro x
    refine ⟨(a.symm (x,1)).1, ?_⟩
    have he := congrArg Prod.fst (a.apply_symm_apply (x,1))
    rw [aut_prod_apply hc] at he
    exact he

lemma rightHom_bijective (hc : (Nat.card A).Coprime (Nat.card B))
    (a : MulAut (A×B)) : Function.Bijective (rightHom a) := by
  constructor
  · intro x y h
    have he : a (1,x)=a (1,y) := Prod.ext
      ((aut_inr_fst hc a x).trans (aut_inr_fst hc a y).symm) h
    exact congrArg Prod.snd (a.injective he)
  · intro y
    refine ⟨(a.symm (1,y)).2, ?_⟩
    have he := congrArg Prod.snd (a.apply_symm_apply (1,y))
    rw [aut_prod_apply hc] at he
    exact he

noncomputable def leftAut (hc : (Nat.card A).Coprime (Nat.card B))
    (a : MulAut (A×B)) : MulAut A := MulEquiv.ofBijective (leftHom a) (leftHom_bijective hc a)

noncomputable def rightAut (hc : (Nat.card A).Coprime (Nat.card B))
    (a : MulAut (A×B)) : MulAut B := MulEquiv.ofBijective (rightHom a) (rightHom_bijective hc a)

noncomputable def autProdHom (hc : (Nat.card A).Coprime (Nat.card B)) :
    MulAut (A×B) →* MulAut A × MulAut B where
  toFun a := (leftAut hc a,rightAut hc a)
  map_one' := by apply Prod.ext <;> apply MulEquiv.ext <;> intro x <;> rfl
  map_mul' a b := by
    apply Prod.ext
    · apply MulEquiv.ext
      intro x
      change (a (b (x,1))).1=(a ((b (x,1)).1,1)).1
      have hb : b (x,1)=((b (x,1)).1,1) := Prod.ext rfl (aut_inl_snd hc b x)
      rw [hb]
    · apply MulEquiv.ext
      intro y
      change (a (b (1,y))).2=(a (1,(b (1,y)).2)).2
      have hb : b (1,y)=(1,(b (1,y)).2) := Prod.ext (aut_inr_fst hc b y) rfl
      rw [hb]

noncomputable def autProdEquiv (hc : (Nat.card A).Coprime (Nat.card B)) :
    MulAut (A×B) ≃* MulAut A × MulAut B :=
  MulEquiv.ofBijective (autProdHom hc) (by
    constructor
    · intro a b h
      apply MulEquiv.ext
      intro z
      have hL := congrArg (fun u : MulAut A × MulAut B => u.1 z.1) h
      have hR := congrArg (fun u : MulAut A × MulAut B => u.2 z.2) h
      rw [aut_prod_apply hc a,aut_prod_apply hc b]
      exact Prod.ext hL hR
    · intro u
      refine ⟨u.1.prodCongr u.2, ?_⟩
      apply Prod.ext <;> apply MulEquiv.ext <;> intro x <;> rfl)

end HypercenterActorProduct

namespace PeriodicAutomorphismSequences
open Subgroup

def dropTrivialLeft (X B : Type*) [Group X] [Group B] [Subsingleton X] : X × B ≃* B where
  toFun := Prod.snd
  invFun b := (1, b)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem aut_eq_one_of_card_le_two {P : Type*} [Group P] [Finite P]
    (hc : Nat.card P ≤ 2) (a : MulAut P) : a = 1 := by
  classical
  by_cases hn : Nontrivial P
  · letI := hn
    have hcard : Nat.card P = 2 := le_antisymm hc Finite.one_lt_card
    obtain ⟨_, _, hu⟩ := (Nat.card_eq_two_iff' (1 : P)).mp hcard
    ext x
    by_cases hx : x = 1
    · simp [hx]
    · have hax : a x ≠ 1 := by simpa using! hx
      exact (hu (a x) hax).trans (hu x hx).symm
  · letI : Subsingleton P := not_nontrivial_iff_subsingleton.mp hn
    ext x
    exact Subsingleton.elim _ _

section Cycle
variable {I : Type*} [Fintype I] (s : Equiv.Perm I)
    (A : Type*) [CommGroup A] [Finite A]
    (N : I → Type*) [∀ i, Group (N i)] [∀ i, Finite (N i)]
    [∀ i, Group.IsNilpotent (N i)]
    (α : ∀ i, N (s i) ≃* ((A →* center (N i)) ⋊[postAction] MulAut (N i)))
include α

theorem hom_cycle_inactive (i : I) (hM : Nat.card (A →* center (N i)) = 1) :
    (Nat.card A).Coprime (Nat.card (N i)) ∧ Nonempty (N (s i) ≃* MulAut (N i)) := by
  have hc : (Nat.card A).Coprime (Nat.card (N i)) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hn
    obtain ⟨p, hp, hd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hn
    letI : Fact p.Prime := ⟨hp⟩
    have hm := (prime_dvd_centralHom_iff (A := A) (N := N i) p).mpr
      ⟨hd.trans (Nat.gcd_dvd_left _ _), hd.trans (Nat.gcd_dvd_right _ _)⟩
    rw [hM] at hm
    exact hp.ne_one (Nat.eq_one_of_dvd_one hm)
  letI : Subsingleton (A →* center (N i)) := Finite.card_le_one_iff_subsingleton.mp hM.le
  exact ⟨hc, ⟨(homCycleProduct s A N α i).trans (dropTrivialLeft _ _)⟩⟩

theorem hom_cycle_odd_successor (i : I) [Nontrivial (A →* center (N i))] :
    Group.IsNilpotent (MulAut (N i)) ∧
      Nonempty (MulAut (N (s i)) ≃* MulAut (MulAut (N i))) := by
  obtain ⟨_, ho, ⟨d⟩⟩ := hom_cycle_interacting s A N α i
  let proj := (MonoidHom.snd _ _).comp d.toMonoidHom
  have hn : Group.IsNilpotent (MulAut (N i)) := Group.nilpotent_of_surjective proj
    (fun b => ⟨d.symm (1,b), by simp [proj]⟩)
  have hc : (Nat.card C2).Coprime (Nat.card (MulAut (N i))) := by
    rw [show Nat.card C2 = 2 from Nat.card_zmod 2]
    exact Nat.coprime_two_left.mpr ho
  letI : Subsingleton (MulAut C2) := ⟨fun a b =>
    (aut_eq_one_of_card_le_two (by rw [show Nat.card C2 = 2 from Nat.card_zmod 2]) a).trans
    (aut_eq_one_of_card_le_two (by rw [show Nat.card C2 = 2 from Nat.card_zmod 2]) b).symm⟩
  exact ⟨hn, ⟨((MulAut.congr d).trans (HypercenterActorProduct.autProdEquiv hc)).trans
    (dropTrivialLeft _ _)⟩⟩

theorem hom_cycle_dichotomy
    (htrans : ∀ i j : I, ∃ n : ℕ, (s^[n]) i = j) :
    (∀ i, Nat.card (A →* center (N i)) = 1 ∧
      (Nat.card A).Coprime (Nat.card (N i)) ∧ Nonempty (N (s i) ≃* MulAut (N i))) ∨
    ((∀ P : Sylow 2 A, Nontrivial P ∧ IsCyclic P) ∧
      ∀ i, Nat.card (A →* center (N i)) = 2 ∧
        Odd (Nat.card (MulAut (N i))) ∧
        (Nat.card A).Coprime (Nat.card (MulAut (N i))) ∧
        Group.IsNilpotent (MulAut (N i)) ∧
        Nonempty (N (s i) ≃* C2 × MulAut (N i)) ∧
        Nonempty (MulAut (N (s i)) ≃* MulAut (MulAut (N i)))) := by
  classical
  by_cases hnone : ∀ i, Nat.card (A →* center (N i)) = 1
  · exact Or.inl (fun i => ⟨hnone i, hom_cycle_inactive s A N α i (hnone i)⟩)
  push Not at hnone
  obtain ⟨i₀, hi₀⟩ := hnone
  have htwo₀ : Nat.card (A →* center (N i₀)) = 2 := by
    have := hom_cycle_card_le_two s A N α i₀
    have := Nat.card_pos (α := A →* center (N i₀))
    omega
  have hstep (i : I) (hi : Nat.card (A →* center (N i)) = 2) :
      Nat.card (A →* center (N (s i))) = 2 := by
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hpA := ((prime_dvd_centralHom_iff (A := A) (N := N i) 2).mp (by rw [hi])).1
    let d := homCycleProduct s A N α i
    have hd : 2 ∣ Nat.card (N (s i)) := by
      rw [Nat.card_congr d.toEquiv, Nat.card_prod, hi]
      exact dvd_mul_right 2 _
    have hdM := (prime_dvd_centralHom_iff (A := A) (N := N (s i)) 2).mpr ⟨hpA, hd⟩
    exact le_antisymm (hom_cycle_card_le_two s A N α (s i)) (Nat.le_of_dvd Nat.card_pos hdM)
  have hall (i : I) : Nat.card (A →* center (N i)) = 2 := by
    obtain ⟨n, rfl⟩ := htrans i₀ i
    induction n with
    | zero => exact htwo₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  letI (i : I) : Nontrivial (A →* center (N i)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hall i]; decide)
  refine Or.inr ⟨hom_cycle_interacting_source s A N α i₀, fun i => ?_⟩
  obtain ⟨hc, ho, he⟩ := hom_cycle_interacting s A N α i
  obtain ⟨hn, hr⟩ := hom_cycle_odd_successor s A N α i
  exact ⟨hc, ho, hom_cycle_actor_coprime s A N α i, hn, he, hr⟩

end Cycle
end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates

def hypercenterProdCenterlessEquiv {N K : Type*} [Group N] [Group K]
    (hc : center K = ⊥) : hypercenter (N × K) ≃* hypercenter N where
  toFun x := ⟨x.val.1, ((mem_hypercenter_prod x.val).mp x.property).1⟩
  invFun x := ⟨(x, 1), (mem_hypercenter_prod _).mpr ⟨x.property, (hypercenter K).one_mem⟩⟩
  left_inv x := by
    apply Subtype.ext
    change (x.val.1, 1) = x.val
    apply Prod.ext
    · rfl
    · have hx := ((mem_hypercenter_prod x.val).mp x.property).2
      rw [hypercenter_eq_bot_of_center_eq_bot hc] at hx
      exact hx.symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

def nilpotentHypercenterEquiv (N : Type*) [Group N] [Group.IsNilpotent N] :
    hypercenter N ≃* N where
  toFun := Subtype.val
  invFun x := ⟨x, by rw [hypercenter_eq_top_of_nilpotent]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

noncomputable def nilpotentFactorEquivOfProdEquiv {N S K : Type*}
    [Group N] [Group S] [Group K] [Finite N] [Finite S] [Finite K]
    [Group.IsNilpotent N] (hc : center K = ⊥) (e : N × K ≃* S × K) : N ≃* S := by
  let d : N ≃* hypercenter S :=
    (((nilpotentHypercenterEquiv N).symm.trans (hypercenterProdCenterlessEquiv hc).symm).trans
      (hypercenterCongr e)).trans (hypercenterProdCenterlessEquiv hc)
  let f : N →* S := (hypercenter S).subtype.comp d.toMonoidHom
  have hi : Function.Injective f := Subtype.val_injective.comp d.injective
  have hcard : Nat.card N = Nat.card S := by
    have he := Nat.card_congr e.toEquiv
    rw [Nat.card_prod, Nat.card_prod] at he
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos he
  exact MulEquiv.ofBijective f (hi.bijective_of_nat_card_le hcard.ge)

variable {I : Type*} [Fintype I] (s : Equiv.Perm I)
    (X : I → Type*) [∀ i, Group (X i)] [∀ i, Finite (X i)]
    (α : ∀ i, X (s i) ≃* MulAut (X i))

noncomputable def cycleHypercenterHomModel
    (htrans : ∀ i j, ∃ n : ℕ, s^[n] i = j) (i₀ i : I) :
    hypercenter (X (s i)) ≃*
      ((Group.Abelianization (X i₀ ⧸ hypercenter (X i₀)) →* center (hypercenter (X i)))
        ⋊[postAction] MulAut (hypercenter (X i))) := by
  let K := X i₀ ⧸ hypercenter (X i₀)
  have hs := cycle_complete_splitting s X α htrans i₀
  let d := fun j => (hs.2 j).some
  let e := ((((d (s i)).symm.trans (α i)).trans (MulAut.congr (d i))).trans
    (AutCompleteProduct.autEquiv hs.1))
  let S := ((Group.Abelianization K →* center (hypercenter (X i)))
    ⋊[postAction] MulAut (hypercenter (X i)))
  letI : Finite S := Finite.of_injective SemidirectProduct.equivProd
    SemidirectProduct.equivProd.injective
  exact nilpotentFactorEquivOfProdEquiv (center_eq_bot_of_conj_injective hs.1.1) e

include α in

theorem ambient_cycle_dichotomy
    (htrans : ∀ i j, ∃ n : ℕ, s^[n] i = j) (i₀ : I) :
    let A := Group.Abelianization (X i₀ ⧸ hypercenter (X i₀))
    let N := fun i => hypercenter (X i)
    (∀ i, Nat.card (A →* center (N i)) = 1 ∧
      (Nat.card A).Coprime (Nat.card (N i)) ∧ Nonempty (N (s i) ≃* MulAut (N i))) ∨
    ((∀ P : Sylow 2 A, Nontrivial P ∧ IsCyclic P) ∧
      ∀ i, Nat.card (A →* center (N i)) = 2 ∧
        Odd (Nat.card (MulAut (N i))) ∧
        (Nat.card A).Coprime (Nat.card (MulAut (N i))) ∧
        Group.IsNilpotent (MulAut (N i)) ∧
        Nonempty (N (s i) ≃* C2 × MulAut (N i)) ∧
        Nonempty (MulAut (N (s i)) ≃* MulAut (MulAut (N i)))) := by
  exact hom_cycle_dichotomy s (Group.Abelianization (X i₀ ⧸ hypercenter (X i₀)))
    (fun i => hypercenter (X i)) (cycleHypercenterHomModel s X α htrans i₀) htrans

end PeriodicAutomorphismSequences

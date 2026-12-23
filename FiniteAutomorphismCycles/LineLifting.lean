import FiniteAutomorphismCycles.ElementaryQuotients

/-! Cofree embeddings and lifting cocycles along a cyclic direct factor. -/

open scoped IsMulCommutative

noncomputable section
open CategoryTheory groupCohomology Module
open MannOdd.Restriction
namespace MannOdd.LineLifting
variable {k G : Type} [Field k] [Group G]

def correctedCocycle (B : Rep k G) (a μ : G → k) (r : k) (b u t : B)
    (ha : ∀ x y, a (x * y) = a x + a y) (hμ : ∀ x y, μ (x * y) = μ x + μ y)
    (hb : ∀ x, B.ρ x b = b + a x • u) (hu : ∀ x, B.ρ x u = u)
    (ht : ∀ x, B.ρ x t = t + μ x • u) : cocycles₁ B :=
  ⟨fun x => ((2 * r) * a x + μ x) • b + (r * a x ^ 2 + a x * μ x) • u + a x • t, by
    apply (mem_cocycles₁_iff _).2
    intro x y
    simp only [ha, hμ, map_add, map_smul, hb, hu, ht]
    module⟩

private theorem additive_primeField {p : ℕ} [Fact p.Prime] {Y : Type}
    [AddCommGroup Y] [Module (ZMod p) Y] (f : ZMod p → Y)
    (hadd : ∀ x y, f (x + y) = f x + f y) (x : ZMod p) : f x = x • f 1 := by
  let l : ZMod p →+ Y := {
    toFun := f
    map_zero' := by simpa using! (add_left_cancel (show f 0 + f 0 = f 0 + 0 by
      rw [← hadd, zero_add, add_zero]) : f 0 = 0)
    map_add' := hadd }
  have he := map_nsmul l x.val (1 : ZMod p)
  change f (x.val • (1 : ZMod p)) = x.val • f 1 at he
  simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ← Nat.cast_smul_eq_nsmul (ZMod p), smul_eq_mul] using! he

theorem exists_fixed_lift {A B C : Rep k G} (i : A ⟶ B) (q : B ⟶ C)
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    (hA : Function.Surjective (principal A)) (v : C.ρ.invariants) :
    ∃ b : B.ρ.invariants, q.hom b.1 = v.1 := by
  obtain ⟨b, hb⟩ := hq v.1
  have hz : principal B b ∈ LinearMap.ker (mapCocycles q) := by
    rw [LinearMap.mem_ker, mapCocycles_principal, hb]
    apply cocycles₁_ext
    intro g
    change C.ρ g v.1 - v.1 = 0
    rw [v.2 g, sub_self]
  rw [← mapCocycles_exact i q hi hex] at hz
  obtain ⟨z, hz⟩ := hz
  obtain ⟨a, rfl⟩ := hA z
  rw [mapCocycles_principal] at hz
  have h0 : q.hom (i.hom a) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← hex]
    exact ⟨a, rfl⟩
  refine ⟨⟨b - i.hom a, fun g => ?_⟩, ?_⟩
  · have hg := congrArg (fun c : cocycles₁ B => c g) hz
    change B.ρ g (i.hom a) - i.hom a = B.ρ g b - b at hg
    rw [map_sub]
    calc
      _ = (B.ρ g b - b) - (B.ρ g (i.hom a) - i.hom a) + (b - i.hom a) := by abel
      _ = _ := by rw [← hg]; abel
  · rw [map_sub, hb, h0, sub_zero]

variable {p : ℕ} [Fact p.Prime] {S U : Type} [Group S] [AddCommGroup U] [Module (ZMod p) U]

abbrev Line (p : ℕ) := Multiplicative (ZMod p)

abbrev lineKernel (p : ℕ) [Fact p.Prime] (S U : Type) [Group S]
    [AddCommGroup U] [Module (ZMod p) U] : Rep (ZMod p) (Line p × S) :=
  restrictRep (MonoidHom.snd (Line p) S) (cofree (ZMod p) S U)

private theorem factor_commute {L : Type} [Group L] (B : Rep k (L × S)) (a : L) (s : S) (b : B) :
    B.ρ (1, s) (B.ρ (a, 1) b) = B.ρ (a, 1) (B.ρ (1, s) b) := by
  have he : ((1, s) : L × S) * (a, 1) = (a, 1) * (1, s) := by simp
  exact LinearMap.congr_fun (by simpa only [map_mul] using! congrArg B.ρ he) b

private theorem factor_action {L : Type} [Group L] (B : Rep k (L × S)) (x : L × S) (b : B) :
    B.ρ x b = B.ρ (x.1, 1) (B.ρ (1, x.2) b) := by
  have h : x = (x.1, 1) * (1, x.2) := by simp
  exact LinearMap.congr_fun ((congrArg B.ρ h).trans (map_mul _ _ _)) b

theorem lift_character_of_double
    (B : Rep (ZMod p) (Line p × S)) (i : lineKernel p S U ⟶ B)
    (q : B ⟶ Rep.trivial (ZMod p) (Line p × S) (ZMod p))
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    (χ : cocycles₁ (Rep.trivial (ZMod p) (Line p × S) (ZMod p)))
    (r : ZMod p) (hrc : 2 * r = χ (Multiplicative.ofAdd 1,1)) :
    χ ∈ LinearMap.range (mapCocycles q) := by
  let V := Line p × S
  let C := Rep.trivial (ZMod p) V (ZMod p)
  let W := lineKernel p S U
  let jS := MonoidHom.inr (Line p) S
  let iS := restrictHom jS i
  let qS := restrictHom jS q
  let unitFixed : (restrictRep jS C).ρ.invariants := ⟨(1 : ZMod p), fun _ => rfl⟩
  have hW : Function.Surjective (principal (restrictRep jS W)) :=
    cofree_acyclic (k := ZMod p) (Q := S) (X := U)
  obtain ⟨bb, hbb⟩ := exists_fixed_lift iS qS hi hq hex hW unitFixed
  let b : B := bb.1
  have qb : q.hom b = 1 := hbb
  have sfix (s : S) : B.ρ (1, s) b = b := bb.2 s
  let ℓ (r : ZMod p) : V := (Multiplicative.ofAdd r, 1)
  let δ (r : ZMod p) : B := B.ρ (ℓ r) b - b
  have δker (r : ZMod p) : δ r ∈ LinearMap.range i.hom.toLinearMap := by
    rw [hex, LinearMap.mem_ker]
    change q.hom (B.ρ (ℓ r) b - b) = 0
    rw [map_sub, Rep.hom_comm_apply]
    exact sub_self _
  have δline (r s : ZMod p) : B.ρ (ℓ r) (δ s) = δ s := by
    obtain ⟨w, hw⟩ := δker s
    change i.hom w = δ s at hw
    rw [← hw, ← Rep.hom_comm_apply]
    congr 1
    funext y
    change w (y * 1) = w y
    rw [mul_one]
  have δadd (r s : ZMod p) : δ (r + s) = δ r + δ s := by
    have hl : ℓ (r + s) = ℓ r * ℓ s := Prod.ext rfl (one_mul (1 : S)).symm
    have act := δline r s
    change B.ρ (ℓ r) (B.ρ (ℓ s) b - b) = B.ρ (ℓ s) b - b at act
    rw [map_sub] at act
    change B.ρ (ℓ (r+s)) b - b = _ + _
    rw [hl, map_mul]
    change B.ρ (ℓ r) (B.ρ (ℓ s) b) - b = (B.ρ (ℓ r) b - b) + (B.ρ (ℓ s) b - b)
    calc
      _ = (B.ρ (ℓ r) (B.ρ (ℓ s) b) - B.ρ (ℓ r) b) + (B.ρ (ℓ r) b - b) := by abel
      _ = _ := by rw [act, add_comm]
  let u := δ 1
  have bu (x : V) : B.ρ x b = b + x.1.toAdd • u := by
    rw [factor_action, sfix]
    have he := additive_primeField δ δadd x.1.toAdd
    change B.ρ (x.1, 1) b - b = x.1.toAdd • u at he
    exact sub_eq_iff_eq_add.mp he |>.trans (add_comm _ _)
  have sfixu (s : S) : B.ρ (1,s) u = u := by
    change B.ρ (1,s) (B.ρ (Multiplicative.ofAdd 1, 1) b - b) = _
    rw [map_sub, factor_commute, sfix]
  have fixu (x : V) : B.ρ x u = u := by
    rw [factor_action, sfixu]
    exact δline _ 1
  obtain ⟨w, hw⟩ := δker 1
  change i.hom w = u at hw
  have wfix (s y : S) : w (y * s) = w y := by
    have h : W.ρ (1,s) w = w := hi (by rw [Rep.hom_comm_apply, hw, sfixu])
    exact congrFun h y
  have χadd (x y : V) : χ (x * y) = χ x + χ y := by
    have h : χ (x * y) = C.ρ x (χ y) + χ x := (mem_cocycles₁_iff _).1 χ.2 x y
    exact h.trans (add_comm _ _)
  have pairS (s y : S) : ((1,s) : V) * (1,y) = (1, s*y) := Prod.ext (one_mul _) rfl
  let μ (x : V) : ZMod p := χ (1,x.2)
  have μadd (x y : V) : μ (x * y) = μ x + μ y := by
    have he := χadd (1,x.2) (1,y.2)
    rw [pairS] at he
    exact he
  let tW : W := fun s => (χ (1,s) : ZMod p) • w s
  let t := i.hom tW
  have wt (x : V) : W.ρ x tW = tW + μ x • w := by
    funext y
    change (χ (1,y * x.2) : ZMod p) • w (y * x.2) = χ (1,y) • w y + μ x • w y
    have hμ : χ (1,y*x.2) = χ (1,y) + χ (1,x.2) := by
      have he := χadd (1,y) (1,x.2)
      rw [pairS] at he
      exact he
    rw [hμ, add_smul, wfix]
  have liftT (x : V) : B.ρ x t = t + μ x • u := by
    change B.ρ x (i.hom tW) = i.hom tW + μ x • u
    rw [← Rep.hom_comm_apply, wt, map_add, map_smul, hw]
  have χdecomp (x : V) : χ x = (2 * r) * x.1.toAdd + μ x := by
    have hl (a a' : ZMod p) : χ (ℓ (a+a')) = χ (ℓ a) + χ (ℓ a') := by
      have h : ℓ (a+a') = ℓ a * ℓ a' := Prod.ext rfl (one_mul (1 : S)).symm
      rw [h, χadd]
    have he := additive_primeField (fun a => χ (ℓ a)) hl x.1.toAdd
    have hsplit : x = ℓ x.1.toAdd * (1,x.2) :=
      Prod.ext (mul_one x.1).symm (one_mul x.2).symm
    calc
      _ = χ (ℓ x.1.toAdd) + μ x := by conv_lhs => rw [hsplit, χadd]
      _ = _ := by rw [he, hrc]; exact congrArg (· + _) (mul_comm _ _)
  let z := correctedCocycle B (fun x : V => x.1.toAdd) μ r b u t
    (fun _ _ => rfl) μadd bu fixu liftT
  refine ⟨z, cocycles₁_ext fun x => ?_⟩
  have qi (y : W) : q.hom (i.hom y) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← hex]
    exact ⟨y, rfl⟩
  have qu : q.hom u = 0 := hw ▸ qi w
  change q.hom (((2*r)*x.1.toAdd + μ x) • b +
    (r*x.1.toAdd^2 + x.1.toAdd * μ x) • u + x.1.toAdd • i.hom tW) = χ x
  rw [map_add, map_add, map_smul, map_smul, map_smul, qb, qu, qi, smul_zero, smul_zero,
    add_zero, add_zero, χdecomp]
  exact mul_one _

theorem lift_characters_of_cofree_complement (hodd : 2 < p)
    (B : Rep (ZMod p) (Line p × S)) (i : lineKernel p S U ⟶ B)
    (q : B ⟶ Rep.trivial (ZMod p) (Line p × S) (ZMod p))
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap) :
    Function.Surjective (mapCocycles q) := by
  intro χ
  let c : ZMod p := χ (Multiplicative.ofAdd 1,1)
  let r := c / 2
  have htwo : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p)]
    exact fun h => not_le_of_gt hodd (Nat.le_of_dvd (by decide : 0 < 2)
      ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h))
  have hrc : 2 * r = c := by rw [mul_comm]; exact div_mul_cancel₀ c htwo
  exact lift_character_of_double B i q hi hq hex χ r hrc

theorem lineKernel_H1_finrank [Finite S] [FiniteDimensional (ZMod p) U] :
    finrank (ZMod p) (H1 (lineKernel p S U)) = finrank (ZMod p) U := by
  classical
  letI := Fintype.ofFinite S
  let V := Line p × S
  let W := lineKernel p S U
  haveI : FiniteDimensional (ZMod p) W := inferInstanceAs (FiniteDimensional (ZMod p) (S → U))
  let ℓ (a : ZMod p) : V := (Multiplicative.ofAdd a, 1)
  let ev : cocycles₁ W →ₗ[ZMod p] U := {
    toFun := fun z => z (ℓ 1) 1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have evSurj : Function.Surjective ev := by
    intro v
    let z : V → W := fun x _ => x.1.toAdd • v
    have hz : z ∈ cocycles₁ W := by
      apply (mem_cocycles₁_iff _).2
      intro x y
      funext s
      change (x.1.toAdd + y.1.toAdd) • v = y.1.toAdd • v + x.1.toAdd • v
      rw [add_smul, add_comm]
    exact ⟨⟨z, hz⟩, one_smul (ZMod p) v⟩
  have exacte : LinearMap.ker ev = LinearMap.range (principal W) := by
    ext z
    constructor
    · intro hz
      have hz0 : z (ℓ 1) 1 = 0 := hz
      have c (x y : V) : z (x*y) = W.ρ x (z y) + z x := (mem_cocycles₁_iff _).1 z.2 x y
      have pairS (s t : S) : ((1,s) : V) * (1,t) = (1,s*t) := Prod.ext (one_mul _) rfl
      have η (s : S) : z (ℓ 1) s = 0 := by
        have hcomm : ((1,s) : V) * ℓ 1 = ℓ 1 * (1,s) :=
          Prod.ext ((one_mul _).trans (mul_one _).symm) ((mul_one _).trans (one_mul _).symm)
        have h := congrFun ((c (1,s) (ℓ 1)).symm.trans ((congrArg z hcomm).trans
          (c (ℓ 1) (1,s)))) 1
        change z (ℓ 1) (1 * s) + z (1,s) 1 = z (1,s) (1 * 1) + z (ℓ 1) 1 at h
        simpa only [one_mul, hz0, add_zero, add_eq_right] using! h
      have hline (a : ZMod p) : z (ℓ a) = 0 := by
        have ha (x y : ZMod p) : z (ℓ (x+y)) = z (ℓ x) + z (ℓ y) := by
          have hm : ℓ (x+y) = ℓ x * ℓ y := Prod.ext rfl (one_mul (1 : S)).symm
          rw [hm, c]
          funext s
          change z (ℓ y) (s*1) + z (ℓ x) s = z (ℓ x) s + z (ℓ y) s
          rw [mul_one, add_comm]
        have hh := additive_primeField (fun t => z (ℓ t)) ha a
        rw [show z (ℓ 1) = 0 from funext η, smul_zero] at hh
        exact hh
      let zS : cocycles₁ (cofree (ZMod p) S U) := ⟨fun s => z (1,s), by
        apply (mem_cocycles₁_iff _).2
        intro s t
        have he := c (1,s) (1,t)
        rw [pairS] at he
        exact he⟩
      obtain ⟨t, ht⟩ := cofree_acyclic zS
      refine ⟨t, cocycles₁_ext fun x => ?_⟩
      have split : x = ℓ x.1.toAdd * (1,x.2) := Prod.ext (mul_one _).symm (one_mul _).symm
      have hzx : z x = z (1,x.2) := by
        calc
          _ = W.ρ (ℓ x.1.toAdd) (z (1,x.2)) + z (ℓ x.1.toAdd) :=
            (congrArg z split).trans (c _ _)
          _ = _ := by
            rw [hline, add_zero]
            funext t
            change z (1,x.2) (t*1) = z (1,x.2) t
            rw [mul_one]
      rw [hzx]
      exact congrArg (fun zz : cocycles₁ (cofree (ZMod p) S U) => zz x.2) ht
    · rintro ⟨t, rfl⟩
      change t (1 * 1) - t 1 = 0
      rw [one_mul, sub_self]
  have h := ev.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr evSurj, finrank_top, exacte] at h
  have hh : finrank (ZMod p) (H1 W) + finrank (ZMod p) (LinearMap.range (principal W)) =
      finrank (ZMod p) (cocycles₁ W) :=
    by
      rw [(H1Iso W).toLinearEquiv.finrank_eq]
      exact (LinearMap.range (principal W)).finrank_quotient_add_finrank
  change finrank (ZMod p) (H1 W) = _
  omega

theorem lineExtension_H1_range [Finite S] [FiniteDimensional (ZMod p) U]
    (B : Rep (ZMod p) (Line p × S)) [FiniteDimensional (ZMod p) B]
    (i : lineKernel p S U ⟶ B) (q : B ⟶ Rep.trivial (ZMod p) (Line p × S) (ZMod p))
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    (hfixed : finrank (ZMod p) B.ρ.invariants = finrank (ZMod p) (lineKernel p S U).ρ.invariants) :
    finrank (ZMod p) (H1 B) + 1 =
      finrank (ZMod p) U + finrank (ZMod p) (LinearMap.range (mapCocycles q)) := by
  classical
  letI := Fintype.ofFinite S
  let W := lineKernel p S U
  let C := Rep.trivial (ZMod p) (Line p × S) (ZMod p)
  haveI : FiniteDimensional (ZMod p) W := inferInstanceAs (FiniteDimensional (ZMod p) (S → U))
  have hd := q.hom.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq, finrank_top, ← hex, LinearMap.finrank_range_of_inj hi] at hd
  have hz := (mapCocycles q).finrank_range_add_finrank_ker
  rw [← mapCocycles_exact i q hi hex,
    LinearMap.finrank_range_of_inj (mapCocycles_injective i hi)] at hz
  have hw := cocycleDimension W
  have hb := cocycleDimension B
  have hW : finrank (ZMod p) (H1 W) = finrank (ZMod p) U := lineKernel_H1_finrank
  have hcdim : finrank (ZMod p) C = 1 := finrank_self _
  change finrank (ZMod p) C + finrank (ZMod p) W = finrank (ZMod p) B at hd
  change finrank (ZMod p) (LinearMap.range (mapCocycles q)) + finrank (ZMod p) (cocycles₁ W) =
    finrank (ZMod p) (cocycles₁ B) at hz
  change finrank (ZMod p) B.ρ.invariants = finrank (ZMod p) W.ρ.invariants at hfixed
  change finrank (ZMod p) (H1 B) + 1 = finrank (ZMod p) U + finrank (ZMod p) (LinearMap.range (mapCocycles q))
  omega

theorem lineExtension_H1 [Finite S] [FiniteDimensional (ZMod p) U] (hodd : 2 < p)
    (B : Rep (ZMod p) (Line p × S)) [FiniteDimensional (ZMod p) B]
    (i : lineKernel p S U ⟶ B) (q : B ⟶ Rep.trivial (ZMod p) (Line p × S) (ZMod p))
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    (hfixed : finrank (ZMod p) B.ρ.invariants = finrank (ZMod p) (lineKernel p S U).ρ.invariants) :
    finrank (ZMod p) (H1 B) + 1 =
      finrank (ZMod p) U + finrank (ZMod p) (cocycles₁ (Rep.trivial (ZMod p) (Line p × S) (ZMod p))) := by
  have he := lineExtension_H1_range B i q hi hq hex hfixed
  rwa [LinearMap.range_eq_top.mpr (lift_characters_of_cofree_complement hodd B i q hi hq hex),
    finrank_top] at he

variable {E : Type} [AddCommGroup E] [Module (ZMod p) E]

def elementaryCharacters :
    cocycles₁ (Rep.trivial (ZMod p) (Line p × Multiplicative E) (ZMod p)) ≃ₗ[ZMod p]
      ((ZMod p × E) →ₗ[ZMod p] ZMod p) where
  toFun z :=
    let f : (ZMod p × E) →+ ZMod p := {
      toFun := fun x => z (Multiplicative.ofAdd x.1, Multiplicative.ofAdd x.2)
      map_zero' := cocycles₁_map_one z
      map_add' := fun x y => cocycles₁_map_mul_of_isTrivial z
        (Multiplicative.ofAdd x.1, Multiplicative.ofAdd x.2)
        (Multiplicative.ofAdd y.1, Multiplicative.ofAdd y.2) }
    f.toZModLinearMap p
  invFun f := ⟨fun x => f (x.1.toAdd, x.2.toAdd), by
    apply (mem_cocycles₁_iff _).2
    intro x y
    change f ((x.1.toAdd, x.2.toAdd) + (y.1.toAdd, y.2.toAdd)) = _ + _
    rw [map_add, add_comm]
    rfl⟩
  left_inv z := cocycles₁_ext fun _ => rfl
  right_inv _ := LinearMap.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

theorem elementaryCharacters_finrank [FiniteDimensional (ZMod p) E] :
    finrank (ZMod p) (cocycles₁ (Rep.trivial (ZMod p) (Line p × Multiplicative E) (ZMod p))) =
      1 + finrank (ZMod p) E := by
  rw [(elementaryCharacters (p := p) (E := E)).finrank_eq, Module.finrank_linearMap_self,
    Module.finrank_prod, finrank_self]

theorem fixed_finrank_eq_of_line_nontrivial
    (B : Rep (ZMod p) (Line p × S)) (i : lineKernel p S U ⟶ B)
    (q : B ⟶ Rep.trivial (ZMod p) (Line p × S) (ZMod p))
    (hi : Function.Injective i.hom) (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    {r : Line p} {v : B} (hact : B.ρ (r,1) v ≠ v) :
    finrank (ZMod p) B.ρ.invariants = finrank (ZMod p) (lineKernel p S U).ρ.invariants := by
  let W := lineKernel p S U
  let iFixed : W.ρ.invariants →ₗ[ZMod p] B.ρ.invariants := ((Rep.invariantsFunctor _ _).map i).hom
  have hzero (b : B.ρ.invariants) : q.hom b.1 = 0 := by
    by_contra hb
    let t : ZMod p := q.hom v / q.hom b.1
    have hk : v - t • b.1 ∈ LinearMap.range i.hom.toLinearMap := by
      rw [hex, LinearMap.mem_ker]
      change q.hom (v - t • b.1) = 0
      rw [map_sub, map_smul]
      change q.hom v - (q.hom v / q.hom b.1) * q.hom b.1 = 0
      rw [div_mul_cancel₀ _ hb, sub_self]
    obtain ⟨w, hw⟩ := hk
    change i.hom w = v - t • b.1 at hw
    have hrw : W.ρ (r,1) w = w := by
      funext y
      change w (y*1) = w y
      rw [mul_one]
    have he : B.ρ (r,1) v - t • b.1 = v - t • b.1 := by
      calc
        _ = B.ρ (r,1) (v - t • b.1) := by rw [map_sub, map_smul, b.2]
        _ = v - t • b.1 := by rw [← hw, ← Rep.hom_comm_apply i, hrw]
    exact hact (sub_left_inj.mp he)
  have hinj : Function.Injective iFixed := fun a b hab => Subtype.ext (hi (congrArg Subtype.val hab))
  have hsurj : Function.Surjective iFixed := by
    intro b
    have hmem : b.1 ∈ LinearMap.range i.hom.toLinearMap := by rw [hex]; exact hzero b
    obtain ⟨w, hw⟩ := hmem
    change i.hom w = b.1 at hw
    refine ⟨⟨w, fun g => hi ?_⟩, Subtype.ext hw⟩
    rw [Rep.hom_comm_apply, hw, b.2]
  exact (LinearEquiv.ofBijective iFixed ⟨hinj,hsurj⟩).finrank_eq.symm

theorem line_fixes_of_H1_bound [Nontrivial E] [FiniteDimensional (ZMod p) E]
    [FiniteDimensional (ZMod p) U] (hodd : 2 < p)
    (B : Rep (ZMod p) (Line p × Multiplicative E)) [FiniteDimensional (ZMod p) B]
    (i : lineKernel p (Multiplicative E) U ⟶ B)
    (q : B ⟶ Rep.trivial (ZMod p) (Line p × Multiplicative E) (ZMod p))
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    (hbound : finrank (ZMod p) (H1 B) ≤ finrank (ZMod p) U) :
    ∀ (r : Line p) (v : B), B.ρ (r,1) v = v := by
  intro r v
  by_contra hact
  haveI : Finite (Multiplicative E) := Module.finite_of_finite (ZMod p) (M := E)
  have he := lineExtension_H1 hodd B i q hi hq hex
    (fixed_finrank_eq_of_line_nontrivial B i q hi hex hact)
  rw [elementaryCharacters_finrank] at he
  have hpos : 0 < finrank (ZMod p) E := Module.finrank_pos_iff.mpr inferInstance
  omega

theorem cofree_of_H1_zero {P : Type} [Group P] [Finite P] (hp : IsPGroup p P)
    (A : Rep (ZMod p) P) [FiniteDimensional (ZMod p) A] (hz : finrank (ZMod p) (H1 A) = 0) :
    ∃ i : A ⟶ cofree (ZMod p) P A.ρ.invariants, Function.Bijective i.hom := by
  classical
  letI := Fintype.ofFinite P
  let B := cofree (ZMod p) P A.ρ.invariants
  haveI : FiniteDimensional (ZMod p) B :=
    inferInstanceAs (FiniteDimensional (ZMod p) (P → A.ρ.invariants))
  obtain ⟨i, hi⟩ := exists_cofree_embedding hp A
  let C := quotientRange i
  haveI : FiniteDimensional (ZMod p) C :=
    inferInstanceAs (FiniteDimensional (ZMod p) (B ⧸ LinearMap.range i.hom.toLinearMap))
  let q : B ⟶ C := quotientRangeMap i
  have he := fixedEuler (B := B) (C := C) i q hi (quotientRangeMap_surjective i)
    (quotientRangeMap_exact i) cofree_acyclic
  rw [(cofreeFixed (k := ZMod p) (Q := P) (X := A.ρ.invariants)).finrank_eq, hz] at he
  have h0 : finrank (ZMod p) C.ρ.invariants = 0 := by omega
  haveI : Subsingleton C.ρ.invariants := Module.finrank_zero_iff.mp h0
  obtain ⟨j, hj⟩ := exists_cofree_embedding hp C
  have hs (c : C) : c = 0 := hj (show (j.hom c : P → C.ρ.invariants) = j.hom 0 from funext fun _ => Subsingleton.elim _ _)
  refine ⟨i, hi, fun b => ?_⟩
  change b ∈ LinearMap.range i.hom.toLinearMap
  rw [quotientRangeMap_exact]
  exact hs (q.hom b)

private theorem elementary_isPGroup : IsPGroup p (Multiplicative E) := by
  intro x
  refine ⟨1, ?_⟩
  apply Multiplicative.toAdd.injective
  simp only [pow_one, toAdd_pow, toAdd_one,
    ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

theorem cofree_line_map_of_restricted_H1_zero [FiniteDimensional (ZMod p) E]
    (W : Rep (ZMod p) (Line p × Multiplicative E)) [FiniteDimensional (ZMod p) W]
    (hW : ∀ (r : Line p) (w : W), W.ρ (r,1) w = w)
    (hzero : finrank (ZMod p) (H1 (restrictRep (MonoidHom.inr (Line p) (Multiplicative E)) W)) = 0) :
    ∃ j : lineKernel p (Multiplicative E)
      (restrictRep (MonoidHom.inr (Line p) (Multiplicative E)) W).ρ.invariants ⟶ W,
      Function.Bijective j.hom := by
  let S := Multiplicative E
  let V := Line p × S
  let A := restrictRep (MonoidHom.inr (Line p) S) W
  haveI : Finite S := Module.finite_of_finite (ZMod p) (M := E)
  haveI : FiniteDimensional (ZMod p) A := ‹FiniteDimensional (ZMod p) W›
  obtain ⟨e, he⟩ := cofree_of_H1_zero (elementary_isPGroup (p := p) (E := E)) A hzero
  let φ := LinearEquiv.ofBijective e.hom.toLinearMap he
  let F := lineKernel p S A.ρ.invariants
  let j : F ⟶ W := {
    hom'.toLinearMap := φ.symm.toLinearMap
    hom'.isIntertwining' := fun x => by
      ext f
      apply φ.injective
      change φ (φ.symm (F.ρ x f)) = φ (W.ρ x (φ.symm f))
      rw [LinearEquiv.apply_symm_apply, factor_action W x (φ.symm f), hW]
      change F.ρ x f = e.hom (A.ρ x.2 (φ.symm f))
      rw [Rep.hom_comm_apply e]
      change F.ρ x f = (cofree (ZMod p) S A.ρ.invariants).ρ x.2 (φ (φ.symm f))
      rw [LinearEquiv.apply_symm_apply]
      rfl }
  exact ⟨j, φ.symm.bijective⟩

theorem line_fixes_of_restricted_H1_zero [Nontrivial E] [FiniteDimensional (ZMod p) E]
    (hodd : 2 < p) (W B : Rep (ZMod p) (Line p × Multiplicative E))
    [FiniteDimensional (ZMod p) W] [FiniteDimensional (ZMod p) B]
    (i : W ⟶ B) (q : B ⟶ Rep.trivial (ZMod p) (Line p × Multiplicative E) (ZMod p))
    (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap)
    (hW : ∀ (r : Line p) (w : W), W.ρ (r,1) w = w)
    (hzero : finrank (ZMod p) (H1 (restrictRep (MonoidHom.inr (Line p) (Multiplicative E)) W)) = 0)
    (hbound : finrank (ZMod p) (H1 B) ≤
      finrank (ZMod p) (restrictRep (MonoidHom.inr (Line p) (Multiplicative E)) W).ρ.invariants) :
    ∀ (r : Line p) (v : B), B.ρ (r,1) v = v := by
  obtain ⟨j,hj⟩ := cofree_line_map_of_restricted_H1_zero W hW hzero
  have hcom : LinearMap.range (j ≫ i).hom.toLinearMap = LinearMap.range i.hom.toLinearMap := by
    ext v
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨j.hom f, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨z, hz⟩ := hj.surjective w
      exact ⟨z, congrArg i.hom hz⟩
  exact line_fixes_of_H1_bound hodd B (j ≫ i) q (hi.comp hj.injective) hq
    (hcom.trans hex) hbound

abbrev inflateLine (A : Rep (ZMod p) S) : Rep (ZMod p) (Line p × S) :=
  restrictRep (MonoidHom.snd (Line p) S) A

private def lineComponent (A : Rep (ZMod p) S) (z : cocycles₁ (inflateLine A)) : A.ρ.invariants :=
  ⟨z (Multiplicative.ofAdd 1,1), by
    intro s
    let ℓ : Line p × S := (Multiplicative.ofAdd 1,1)
    have c (x y : Line p × S) : z (x*y) = A.ρ x.2 (z y) + z x := (mem_cocycles₁_iff _).1 z.2 x y
    have comm : (1,s) * ℓ = ℓ * (1,s) :=
      Prod.ext ((one_mul _).trans (mul_one _).symm) ((mul_one _).trans (one_mul _).symm)
    have he := (c (1,s) ℓ).symm.trans ((congrArg z comm).trans (c ℓ (1,s)))
    change A.ρ s (z ℓ) + z (1,s) = A.ρ 1 (z (1,s)) + z ℓ at he
    rw [map_one] at he
    change A.ρ s (z ℓ) + z (1,s) = z (1,s) + z ℓ at he
    rw [add_comm (z (1,s))] at he
    exact add_right_cancel he⟩

private def complementComponent (A : Rep (ZMod p) S) (z : cocycles₁ (inflateLine A)) : cocycles₁ A :=
  ⟨fun s => z (1,s), by
    apply (mem_cocycles₁_iff _).2
    intro s t
    have he : z ((1,s) * (1,t)) = A.ρ s (z (1,t)) + z (1,s) := (mem_cocycles₁_iff _).1 z.2 _ _
    rwa [show ((1,s) : Line p × S) * (1,t) = (1,s*t) from Prod.ext (one_mul _) rfl] at he⟩

def productCocycleEquiv (A : Rep (ZMod p) S) :
    cocycles₁ (inflateLine A) ≃ₗ[ZMod p] (A.ρ.invariants × cocycles₁ A) where
  toFun z := (lineComponent A z, complementComponent A z)
  invFun h := ⟨fun x => x.1.toAdd • h.1.1 + h.2 x.2, by
    apply (mem_cocycles₁_iff _).2
    intro x y
    change (x.1.toAdd + y.1.toAdd) • h.1.1 + h.2 (x.2*y.2) =
      A.ρ x.2 (y.1.toAdd • h.1.1 + h.2 y.2) + (x.1.toAdd • h.1.1 + h.2 x.2)
    have hc : h.2 (x.2*y.2) = A.ρ x.2 (h.2 y.2) + h.2 x.2 :=
      (mem_cocycles₁_iff _).1 h.2.2 _ _
    rw [hc, add_smul, map_add, map_smul, h.1.2]
    abel⟩
  left_inv z := by
    let ℓ (a : ZMod p) : Line p × S := (Multiplicative.ofAdd a,1)
    have c (x y : Line p × S) : z (x*y) = A.ρ x.2 (z y) + z x := (mem_cocycles₁_iff _).1 z.2 x y
    have ha (a d : ZMod p) : z (ℓ (a+d)) = z (ℓ a) + z (ℓ d) := by
      have he : ℓ (a+d) = ℓ a * ℓ d := Prod.ext rfl (one_mul (1:S)).symm
      rw [he, c]
      change A.ρ 1 (z (ℓ d)) + z (ℓ a) = _
      rw [map_one]
      exact add_comm _ _
    apply cocycles₁_ext
    intro x
    have split : x = ℓ x.1.toAdd * (1,x.2) := Prod.ext (mul_one _).symm (one_mul _).symm
    have h := (congrArg z split).trans (c _ _)
    change z x = A.ρ 1 (z (1,x.2)) + z (ℓ x.1.toAdd) at h
    rw [map_one, additive_primeField (fun d => z (ℓ d)) ha] at h
    exact (add_comm _ _).trans h.symm
  right_inv h := by
    apply Prod.ext
    · apply Subtype.ext
      change (1 : ZMod p) • h.1.1 + h.2 1 = h.1.1
      rw [cocycles₁_map_one, one_smul, add_zero]
    · apply cocycles₁_ext
      intro s
      change (0 : ZMod p) • h.1.1 + h.2 s = h.2 s
      rw [zero_smul, zero_add]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inflatedFixed (A : Rep (ZMod p) S) :
    (inflateLine A).ρ.invariants ≃ₗ[ZMod p] A.ρ.invariants where
  toFun a := ⟨a.1, fun s => a.2 (1,s)⟩
  invFun a := ⟨a.1, fun x => a.2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem product_H1_finrank [Finite S] (A : Rep (ZMod p) S) [FiniteDimensional (ZMod p) A] :
    finrank (ZMod p) (H1 (inflateLine A)) =
      finrank (ZMod p) A.ρ.invariants + finrank (ZMod p) (H1 A) := by
  classical
  letI := Fintype.ofFinite S
  haveI : FiniteDimensional (ZMod p) (inflateLine A) := ‹FiniteDimensional (ZMod p) A›
  have he := (productCocycleEquiv A).finrank_eq
  rw [Module.finrank_prod] at he
  have hz := cocycleDimension (inflateLine A)
  rw [(inflatedFixed A).finrank_eq] at hz
  change finrank (ZMod p) (cocycles₁ (inflateLine A)) + finrank (ZMod p) A.ρ.invariants =
    finrank (ZMod p) A + finrank (ZMod p) (H1 (inflateLine A)) at hz
  have ha := cocycleDimension A
  omega

end MannOdd.LineLifting
end

import FiniteAutomorphismCycles.StableImages

/-! Control the image of a maximum elementary subgroup in the Frattini quotient. -/

open scoped IsMulCommutative

section
open MannOdd
namespace MannPeriodic.FrattiniImage
open Subgroup PeriodicAutomorphismSequences.Elementary RelativeCocycles Transport StrictTransport
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

private def rootsEquiv (K : Type*) [Group K] (p : ℕ) (h : ∀ k : K, k ^ p = 1) :
    TwoRoots.Roots K p ≃ K where
  toFun := Subtype.val
  invFun k := ⟨k, h k⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit hp in

theorem detected_characters_le {B : Type*} [Group B] [Finite B] (cap : RankCap p G)
    (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G)
    (χ : G →* B) (hEχ : Function.Surjective (χ.comp E.subtype))
    (hU : elementaryCenter (⊤ : Subgroup G) p ≤ χ.ker) :
    Nat.card (B →* elementaryCenter (⊤ : Subgroup G) p) ≤
      Nat.card (elementaryCenter (⊤ : Subgroup G) p) := by
  let U := elementaryCenter (⊤ : Subgroup G) p
  have hcentral (u : U) : (u : G) ∈ center G :=
    mem_center_iff.mpr fun x => (u.property.2.1 x (mem_top x)).eq.symm
  have hχ (u : U) : χ (u : G) = 1 := hU u.property
  let s := CentralCharacters.shearHom U.subtype χ hcentral hχ
  let D := s.range
  let I := E.map (MulAut.conj : G →* MulAut G)
  have hd (u : U) : u ^ p = 1 := Subtype.ext u.property.2.2
  have heD : IsElementaryAt p D := by
    constructor
    · rintro _ ⟨f, rfl⟩
      exact CentralCharacters.shear_pow_eq_one U.subtype χ hcentral hχ p hd f
    · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
      exact ((Commute.all f g).map s).eq
  have hc : ∀ a ∈ D, ∀ i ∈ I, Commute a i := by
    rintro _ ⟨f,rfl⟩ _ ⟨x,_,rfl⟩
    apply commutes_conj_of_central_displacement
    intro y
    change (f (χ y) : G) * y * y⁻¹ ∈ center G
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using! hcentral (f (χ y))
  have hdis : D ⊓ I = ⊥ := by
    apply eq_bot_iff.mpr
    rintro a ⟨⟨f, hf⟩, ⟨x, hx, hx'⟩⟩
    have hf1 : f = 1 := by
      ext b
      obtain ⟨y, hy⟩ := hEχ b
      have hh := DFunLike.congr_fun (hf.trans hx'.symm) (y : G)
      change (f (χ (y : G)) : G) * y = x * (y : G) * x⁻¹ at hh
      rw [hE.1.2 x hx y y.property, mul_assoc, mul_inv_cancel, mul_one] at hh
      change χ (y : G) = b at hy
      rw [← hy]
      exact mul_right_cancel (hh.trans (one_mul (y : G)).symm)
    change a = 1
    rw [← hf, hf1, map_one]
  have hχs : Function.Surjective χ := by
    intro b
    obtain ⟨x,hx⟩ := hEχ b
    exact ⟨x, hx⟩
  have hinj := CentralCharacters.shear_injective U.subtype χ hcentral hχ Subtype.val_injective hχs
  have hcardD : Nat.card (B →* U) = Nat.card D :=
    Nat.card_congr (MonoidHom.ofInjective (f := s) hinj).toEquiv
  have hprod := card_sup_mul_card_inf D I (le_normalizer_of_commuting hc)
  rw [hdis, show Nat.card (⊥ : Subgroup (MulAut G)) = 1 from Nat.card_unique, mul_one] at hprod
  have heDI := elementary_sup_of_commuting heD (elementary_map MulAut.conj hE.1) hc
  have hle : Nat.card ↥(D ⊔ I) ≤ Nat.card E :=
    cap E hE _ heDI
  have hker := card_innerImage_times_kernel E
  rw [Nat.card_congr (centerPartEquiv E hE)] at hker
  have hc' : Nat.card D * Nat.card I ≤ Nat.card U * Nat.card I := by
    rw [← hprod, Nat.mul_comm (Nat.card U) _, hker]
    exact hle
  exact hcardD ▸ Nat.le_of_mul_le_mul_right hc' Nat.card_pos

private theorem U_nontrivial [Nontrivial G] (hG : IsPGroup p G) :
    Nontrivial (elementaryCenter (⊤ : Subgroup G) p) := by
  letI := hG.center_nontrivial
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p
    ((hG.to_subgroup (center G)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  let a : elementaryCenter (⊤ : Subgroup G) p :=
    ⟨z, mem_top _, fun x _ => (mem_center_iff.mp z.property x).symm,
      congrArg Subtype.val (hz ▸ pow_orderOf_eq_one z)⟩
  refine ⟨⟨a,1,fun h => ?_⟩⟩
  have hz1 : z = 1 := Subtype.ext (congrArg (fun x : elementaryCenter (⊤ : Subgroup G) p => (x : G)) h)
  exact hp.out.ne_one (by simpa [hz1] using! hz.symm)

private theorem exists_retraction (V : Type*) [CommGroup V] [Module (ZMod p) (Additive V)]
    (B : Subgroup V) [Module (ZMod p) (Additive B)] :
    ∃ r : V →* B, ∀ b : B, r (b : V) = b := by
  let inc : Additive B →ₗ[ZMod p] Additive V := (MonoidHom.toAdditive B.subtype).toZModLinearMap p
  have hinc : Function.Injective inc := fun _ _ h => Subtype.ext h
  obtain ⟨l, hl⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinc)
  exact ⟨MonoidHom.toAdditive.symm l.toAddMonoidHom, fun b => LinearMap.congr_fun hl (Additive.ofMul b)⟩

theorem cyclic_modP_image_of_socle_le (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G)
    (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G) :
    IsCyclic (E.map (modPProjection p G)) := by
  let V := modPAbelianization p G
  let q := modPProjection p G
  let B := E.map q
  let U := elementaryCenter (⊤ : Subgroup G) p
  rcases subsingleton_or_nontrivial G with hs | hn
  · haveI : Subsingleton V := Function.Surjective.subsingleton (modPProjection_surjective p G)
    infer_instance
  letI := U_nontrivial hG
  letI : Module (ZMod p) (Additive B) := AddCommGroup.zmodModule
    (fun b => show b.toMul ^ p = 1 from Subtype.ext (modP_pow p G _))
  obtain ⟨r, hr⟩ := exists_retraction (p := p) (modPAbelianization p G) B
  let χ := r.comp q
  have hsur : Function.Surjective (χ.comp E.subtype) := by
    intro b
    obtain ⟨x, hx, he⟩ := b.property
    exact ⟨⟨x,hx⟩, show r (q x) = b from he.symm ▸ hr b⟩
  have hU : U ≤ χ.ker := by
    intro x hx
    have hfr := hSoc hx
    have hk : q x = 1 := frattini_le_modP_ker hfr
    change r (q x) = 1
    rw [hk, map_one]
  have hc := detected_characters_le cap E hE χ hsur hU
  have hu (b : U) : b ^ p = 1 := Subtype.ext b.property.2.2
  have hχpow (b : B →* U) : b ^ p = 1 := MonoidHom.ext fun x => hu (b x)
  have hr1 : TwoRoots.rootsCard U p = Nat.card U := Nat.card_congr (rootsEquiv U p hu)
  have hr2 : TwoRoots.rootsCard (B →* U) p = Nat.card (B →* U) :=
    Nat.card_congr (rootsEquiv (B →* U) p hχpow)
  apply isCyclic_of_modP_finrank_le_one p ((hG.of_surjective q (modPProjection_surjective p G)).to_subgroup B)
  exact finrank_le_one_of_torsion_bound p (C := U) (hr2.trans_le (hc.trans_eq hr1.symm))
    (hr1.symm ▸ Finite.one_lt_card)

theorem card_frattini_image_dvd_prime_of_socle_le (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G) (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G) :
    Nat.card (E.map (QuotientGroup.mk' (frattini G))) ∣ p := by
  let q := QuotientGroup.mk' (frattini G)
  let θ := frattiniQuotientEquiv hG
  have ht : θ.toMonoidHom.comp q = modPProjection p G := by ext; rfl
  have hc := Nat.card_congr (θ.subgroupMap (E.map q)).toEquiv
  rw [Subgroup.map_map] at hc
  change Nat.card (E.map q) = Nat.card (E.map (θ.toMonoidHom.comp q)) at hc
  rw [ht] at hc
  rw [hc]
  obtain ⟨b,hb⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (cyclic_modP_image_of_socle_le hG hSoc cap E hE)
  rw [← hb]
  exact orderOf_dvd_of_pow_eq_one (show b ^ p = 1 from Subtype.ext (modP_pow p G b.val))

theorem card_frattini_image_dvd_prime (hp2 : p ≠ 2) (hG : IsPGroup p G)
    (hAut : IsPGroup p (MulAut G)) (cap : RankCap p G) (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G) :
    Nat.card (E.map (QuotientGroup.mk' (frattini G))) ∣ p :=
  card_frattini_image_dvd_prime_of_socle_le hG (elementaryCenter_le_frattini hp2 hG hAut) cap E hE

end MannPeriodic.FrattiniImage
end

section
open MannOdd
namespace MannPeriodic.LineDetection
open Subgroup RelativeCocycles Transport StrictTransport OuterQuotient
variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

def shearSubgroup (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) :
    Subgroup (MulAut G) :=
  (CentralCharacters.shearHom (elementaryCenter (⊤ : Subgroup G) p).subtype
    (QuotientGroup.mk' (frattini G))
    (fun u => mem_center_iff.mpr fun x => (u.property.2.1 x (mem_top x)).eq.symm)
    (fun u => (QuotientGroup.eq_one_iff _).2 (hSoc u.property))).range

theorem exists_detecting_shears_of_socle_le (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G)
    (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G) (he : ¬ E ≤ frattini G) :
    ∃ D : Subgroup (MulAut G), D ≤ shearSubgroup hSoc ∧ IsElementaryAt p D ∧
      (∀ a ∈ D, ∀ x : G, a x * x⁻¹ ∈ center G) ∧
      (∀ a ∈ D, (∀ x ∈ E, a x = x) → a = 1) ∧
      Nat.card D = Nat.card (elementaryCenter (⊤ : Subgroup G) p) ∧
      ∀ a : MulAut G, (∀ z ∈ elementaryCenter (⊤ : Subgroup G) p, a z = z) →
        (∀ x, a x * x⁻¹ ∈ frattini G) → ∀ d ∈ D, Commute a d := by
  obtain ⟨χ, hχ, hfr⟩ := MannOdd.LineDetection.detecting_character hG E he
  let U := elementaryCenter (⊤ : Subgroup G) p
  let C := Multiplicative (ZMod p)
  have hU : U ≤ χ.ker := hSoc.trans hfr
  have hcen (u : U) : (u : G) ∈ center G :=
    mem_center_iff.mpr fun x => (u.property.2.1 x (mem_top x)).eq.symm
  let s := CentralCharacters.shearHom U.subtype χ hcen (fun u => hU u.property)
  have hs : Function.Injective s := CentralCharacters.shear_injective U.subtype χ hcen
    (fun u => hU u.property) Subtype.val_injective (fun c => by
      obtain ⟨x,hx⟩ := hχ c
      exact ⟨x, hx⟩)
  refine ⟨s.range, ?_, ⟨?_,?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f,rfl⟩
    let t := QuotientGroup.lift (frattini G) χ hfr
    exact ⟨f.comp t, MulEquiv.ext fun _ => rfl⟩
  · rintro _ ⟨f,rfl⟩
    exact CentralCharacters.shear_pow_eq_one U.subtype χ hcen (fun z => hU z.property)
      p (fun u => Subtype.ext u.property.2.2) f
  · rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
    exact ((Commute.all f g).map s).eq
  · rintro _ ⟨f,rfl⟩ x
    change (f (χ x) : G) * x * x⁻¹ ∈ center G
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using! hcen (f (χ x))
  · rintro _ ⟨f,rfl⟩ hfix
    have h1 : f = 1 := by
      ext a
      obtain ⟨x,hx⟩ := hχ a
      have hh := hfix x x.property
      change (f (χ (x : G)) : G) * x = x at hh
      change χ (x : G) = a at hx
      rw [← hx]
      exact mul_right_cancel (hh.trans (one_mul (x : G)).symm)
    rw [h1, map_one]
  · rw [← Nat.card_congr (MonoidHom.ofInjective hs).toEquiv]
    apply le_antisymm (FrattiniImage.detected_characters_le cap E hE χ hχ hU)
    let f (u : U) : C →* U := AddMonoidHom.toMultiplicative
      (LinearMap.toSpanSingleton (ZMod p) (Additive U) (Additive.ofMul u)).toAddMonoidHom
    letI : Finite C := inferInstanceAs (Finite (Multiplicative (ZMod p)))
    letI : Finite (C →* U) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    apply Nat.card_le_card_of_injective f
    intro u v h
    have hh := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod p))
    change (1 : ZMod p) • Additive.ofMul u = (1 : ZMod p) • Additive.ofMul v at hh
    simpa only [one_smul] using! hh
  · rintro a ha hIA _ ⟨f,rfl⟩
    apply MulEquiv.ext
    intro x
    have hk : χ (a x * x⁻¹) = 1 := hfr (hIA x)
    rw [map_mul, map_inv, mul_inv_eq_one] at hk
    change a ((f (χ x) : G) * x) = (f (χ (a x)) : G) * a x
    rw [map_mul, ha _ (f (χ x)).property, hk]

theorem exists_detecting_shears (hp2 : p ≠ 2) (hG : IsPGroup p G) (hAut : IsPGroup p (MulAut G)) (cap : RankCap p G)
    (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G) (he : ¬ E ≤ frattini G) :
    ∃ D : Subgroup (MulAut G), IsElementaryAt p D ∧
      (∀ a ∈ D, ∀ x : G, a x * x⁻¹ ∈ center G) ∧
      (∀ a ∈ D, (∀ x ∈ E, a x = x) → a = 1) ∧
      Nat.card D = Nat.card (elementaryCenter (⊤ : Subgroup G) p) ∧
      ∀ a : MulAut G, (∀ z ∈ elementaryCenter (⊤ : Subgroup G) p, a z = z) →
        (∀ x, a x * x⁻¹ ∈ frattini G) → ∀ d ∈ D, Commute a d := by
  obtain ⟨D, _, hD⟩ := exists_detecting_shears_of_socle_le hG (elementaryCenter_le_frattini hp2 hG hAut) cap E hE he
  exact ⟨D, hD⟩

omit hp in

theorem maximum_product_of_disjoint (cap : RankCap p G)
    (D : Subgroup (MulAut G)) (hd : IsElementaryAt p D)
    (hc : ∀ a ∈ D, ∀ x : G, a x * x⁻¹ ∈ center G)
    (hdc : Nat.card D = Nat.card (elementaryCenter (⊤ : Subgroup G) p))
    (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G)
    (hi : D ⊓ E.map MulAut.conj = ⊥) :
    D ⊔ E.map MulAut.conj ∈ MaximumElementaryAt p (MulAut G) := by
  let I := E.map (MulAut.conj : G →* MulAut G)
  have hc' : ∀ a ∈ D, ∀ b ∈ I, Commute a b := by
    rintro a ha _ ⟨x, _, rfl⟩
    exact commutes_conj_of_central_displacement a (hc a ha) x
  refine ⟨elementary_sup_of_commuting hd (elementary_map MulAut.conj hE.1) hc', ?_⟩
  intro L hL
  have hj := card_sup_mul_card_inf D I (le_normalizer_of_commuting hc')
  change D ⊓ I = ⊥ at hi
  rw [hi, show Nat.card (⊥ : Subgroup (MulAut G)) = 1 from Nat.card_unique, mul_one, hdc] at hj
  have hk := card_innerImage_times_kernel E
  rw [Nat.card_congr (centerPartEquiv E hE)] at hk
  have hEq : Nat.card ↥(D ⊔ I) = Nat.card E := hj.trans ((Nat.mul_comm _ _).trans hk)
  exact (cap E hE L hL).trans_eq hEq.symm

theorem fixing_detected_maximum_is_inner_of_socle_le (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G) (E : Subgroup G) (hE : E ∈ MaximumElementaryAt p G)
    (he : ¬ E ≤ frattini G) (a : MulAut G) (ha : a ^ p = 1)
    (hfix : ∀ x ∈ E, a x = x) (hIA : ∀ x, a x * x⁻¹ ∈ frattini G) :
    a ∈ E.map MulAut.conj := by
  obtain ⟨D,_,hd,hc,hdFix,hdc,hnat⟩ := exists_detecting_shears_of_socle_le hG hSoc cap E hE he
  have hk := maximum_product_of_disjoint cap D hd hc hdc E hE
    (MannOdd.LineDetection.detects_inner_intersection D E hE.1 hdFix)
  have hcomm : ∀ d ∈ D, ∀ b ∈ E.map MulAut.conj, Commute d b := by
    rintro d hD _ ⟨x,_,rfl⟩
    exact commutes_conj_of_central_displacement d (hc d hD) x
  have hset := coe_sup_of_commuting D _ hcomm
  have hin := mem_maximum_of_commuting hk ha (fun z hz => by
    rw [← SetLike.mem_coe, hset] at hz
    obtain ⟨d, hd', _, ⟨x,hx,rfl⟩,rfl⟩ := hz
    exact (hnat a (fun u hu => hfix u (elementaryCenter_le_maximum hE le_top hu))
      hIA d hd').mul_right (commute_inner_of_fixed (hfix x hx)))
  rw [← SetLike.mem_coe, hset] at hin
  obtain ⟨d, hd', _, ⟨x,hx,rfl⟩, heq⟩ := hin
  have hd1 : d = 1 := hdFix _ hd' (fun y hy => by
    have h := DFunLike.congr_fun heq y
    rw [MulAut.mul_apply, MulAut.conj_apply, hE.1.2 x hx y hy, mul_assoc,
      mul_inv_cancel, mul_one, hfix y hy] at h
    exact h)
  change d * MulAut.conj x = a at heq
  rw [hd1, one_mul] at heq
  exact ⟨x,hx,heq⟩

end MannPeriodic.LineDetection
end

namespace MannOdd.LineImplementers
open Subgroup Transport RelativeCocycles
variable {G : Type} [Group G] (X F : Subgroup G) (p : ℕ)

def coefficients : Subgroup G := X ⊓ elementaryCenter F p

instance : IsMulCommutative (coefficients X F p) :=
  ⟨⟨fun a b => Subtype.ext (a.property.2.2.1 b.val b.property.2.1).eq⟩⟩

instance [X.Normal] [F.Normal] : (coefficients X F p).Normal :=
  inferInstanceAs (X ⊓ elementaryCenter F p).Normal

instance : Module (ZMod p) (Additive (coefficients X F p)) :=
  AddCommGroup.zmodModule fun w => Subtype.ext w.toMul.property.2.2.2

def action [X.Normal] [F.Normal] : G ⧸ F →* MulAut (coefficients X F p) :=
  QuotientGroup.lift F (MulAut.conjNormal (H := coefficients X F p)) (by
    intro x hx
    change MulAut.conjNormal (H := coefficients X F p) x = 1
    apply DFunLike.ext
    intro b
    apply Subtype.ext
    change x * b.val * x⁻¹ = b.val
    exact mul_inv_eq_iff_eq_mul.mpr (b.property.2.2.1 x hx).eq.symm)

theorem action_apply [X.Normal] [F.Normal] (g : G) (w : coefficients X F p) :
    ((action X F p (QuotientGroup.mk' F g) w : coefficients X F p) : G) = g * w.val * g⁻¹ := rfl

private theorem killed [F.Normal] (w : coefficients X F p) :
    QuotientGroup.mk' F w.val = 1 := (QuotientGroup.eq_one_iff _).2 w.property.2.1

def integrateLine [X.Normal] [F.Normal] : cocycles (action X F p) →* MulAut G :=
  integrateHom (action X F p) (QuotientGroup.mk' F) (coefficients X F p).subtype
    (killed X F p) (action_apply X F p)

private theorem line_injective [X.Normal] [F.Normal] : Function.Injective (integrateLine X F p) :=
  integrateHom_injective _ _ _ _ _ (QuotientGroup.mk'_surjective _) Subtype.val_injective

private theorem line_fixes [X.Normal] [F.Normal] (d : cocycles (action X F p))
    (x : G) (hx : x ∈ F) : integrateLine X F p d x = x :=
  integrate_fixes_kernel _ _ _ (killed X F p) (action_apply X F p) d x ((QuotientGroup.eq_one_iff _).2 hx)

private theorem line_principal [X.Normal] [F.Normal] (w : coefficients X F p) :
    integrateLine X F p (principalHom (action X F p) w) = MulAut.conj w.val := by
  apply DFunLike.ext
  intro g
  change (w.val * (g * w.val * g⁻¹)⁻¹) * g = w.val * g * w.val⁻¹
  group

theorem card_crossedH1_le_image [Finite G] [X.Normal] [F.Normal] (hXF : X ≤ F)
    (E : Subgroup G) (hE : IsElementaryAt p E)
    (hinner : (integrateLine X F p).range ≤ E.map MulAut.conj) :
    Nat.card (crossedH1 (action X F p)) ≤
      Nat.card ((E ⊓ Subgroup.centralizer (X : Set G)).map (QuotientGroup.mk' X)) := by
  classical
  let ρ := action X F p
  let I := integrateLine X F p
  let J := QuotientGroup.mk' (principalHom ρ).range
  let q := QuotientGroup.mk' X
  have rep (z : crossedH1 ρ) : ∃ (d : cocycles ρ) (x : G),
      x ∈ E ∧ (∀ a ∈ F, Commute x a) ∧ MulAut.conj x = I d ∧ J d = z := by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective (principalHom ρ).range z
    obtain ⟨x, hx, hxd⟩ := hinner (show I d ∈ I.range from ⟨d, rfl⟩)
    refine ⟨d, x, hx, ?_, hxd, rfl⟩
    intro a ha
    apply mul_inv_eq_iff_eq_mul.mp
    exact (DFunLike.congr_fun hxd a).trans (line_fixes X F p d a ha)
  choose d x hE' hCF hI hJ using rep
  let f (z : crossedH1 ρ) : (E ⊓ Subgroup.centralizer (X : Set G)).map q :=
    ⟨q (x z), x z, ⟨hE' z, Subgroup.mem_centralizer_iff.mpr (fun k hk => (hCF z k (hXF hk)).eq.symm)⟩, rfl⟩
  apply Nat.card_le_card_of_injective f
  intro z w h
  have hq : q (x z) = q (x w) := congrArg Subtype.val h
  let t := x z * (x w)⁻¹
  have ht : t ∈ X := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (x z * (x w)⁻¹) = 1
    rw [map_mul, map_inv, hq, mul_inv_cancel]
  let b : coefficients X F p := ⟨t, ht, hXF ht,
    fun a ha => (hCF z a ha).mul_left (hCF w a ha).inv_left,
    hE.1 t (E.mul_mem (hE' z) (E.inv_mem (hE' w)))⟩
  have he : I (d z * (d w)⁻¹) = I (principalHom ρ b) := by
    rw [map_mul, map_inv, ← hI, ← hI]
    exact (by change _ = integrateLine X F p (principalHom (action X F p) b); rw [line_principal, show b.val = x z * (x w)⁻¹ from rfl, map_mul, map_inv])
  have hmem : d z * (d w)⁻¹ ∈ (principalHom ρ).range := ⟨b, (line_injective X F p he).symm⟩
  have hzero : J (d z * (d w)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
  rwa [map_mul, map_inv, hJ, hJ, mul_inv_eq_one] at hzero

theorem centralizers_in_kernel [Finite G] [X.Normal] [Fact p.Prime]
    (E : Subgroup G) (hE : IsElementaryAt p E)
    (hsame : E.map (QuotientGroup.mk' X) = F.map (QuotientGroup.mk' X))
    (hcard : Nat.card (E.map (QuotientGroup.mk' X)) ≤ p)
    (hmove : ¬ elementaryCenter X p ≤ Subgroup.centralizer (F : Set G)) :
    E ⊓ Subgroup.centralizer (X : Set G) ≤ X := by
  intro x hx
  by_contra hnot
  let q := QuotientGroup.mk' X
  have hx1 : q x ≠ 1 := fun h => hnot ((QuotientGroup.eq_one_iff _).1 h)
  have hord : orderOf (q x) = p := orderOf_eq_prime (by rw [← map_pow, hE.1 x hx.1, map_one]) hx1
  have hL : zpowers (q x) = E.map q := by
    apply Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).mpr (Subgroup.mem_map_of_mem q hx.1))
    rwa [Nat.card_zpowers, hord]
  apply hmove
  intro b hb
  apply Subgroup.mem_centralizer_iff.mpr
  intro f hf
  have him : q f ∈ zpowers (q x) := by
    rw [hL, hsame]
    exact Subgroup.mem_map_of_mem q hf
  obtain ⟨n, hn⟩ := him
  change q x ^ n = q f at hn
  have hk : (x ^ n)⁻¹ * f ∈ X := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ((x ^ n)⁻¹ * f) = 1
    rw [map_mul, map_inv, map_zpow, hn, inv_mul_cancel]
  have hbx : Commute b x := Subgroup.mem_centralizer_iff.mp hx.2 b hb.1
  simpa only [mul_inv_cancel_left] using
    ((hbx.zpow_right n).mul_right (hb.2.1 _ hk)).symm.eq

end MannOdd.LineImplementers

section
open MannOdd
namespace MannPeriodic.LineImplementers
open Subgroup Transport RelativeCocycles
open MannOdd.LineImplementers
variable {G : Type} [Group G] (X F : Subgroup G) (p : ℕ)

private theorem killed [F.Normal] (w : coefficients X F p) :
    QuotientGroup.mk' F w.val = 1 := (QuotientGroup.eq_one_iff _).2 w.property.2.1

private theorem line_fixes [X.Normal] [F.Normal] (d : cocycles (action X F p))
    (x : G) (hx : x ∈ F) : integrateLine X F p d x = x :=
  integrate_fixes_kernel _ _ _ (killed X F p) (action_apply X F p) d x ((QuotientGroup.eq_one_iff _).2 hx)

theorem integrated_le_inner_of_socle_le [Finite G] [Fact p.Prime] [F.Normal] (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G) (E : Subgroup G)
    (hE : E ∈ MaximumElementaryAt p G) (hn : ¬ E ≤ frattini G) (hEF : E ≤ F) :
    (integrateLine (frattini G) F p).range ≤ E.map MulAut.conj := by
  rintro _ ⟨d, rfl⟩
  apply LineDetection.fixing_detected_maximum_is_inner_of_socle_le hG hSoc cap E hE hn
  · exact integrate_pow_eq_one _ _ _ (killed _ F p) (action_apply _ F p) d p
      (fun w => Subtype.ext w.property.2.2.2)
  · intro x hx
    exact line_fixes _ F p d x (hEF hx)
  · intro x
    change (d.1 (QuotientGroup.mk' F x)).val * x * x⁻¹ ∈ frattini G
    rw [mul_assoc, mul_inv_cancel, mul_one]
    exact (d.1 _).property.1

theorem frattini_card_bound_of_socle_le [Finite G] [Fact p.Prime] [F.Normal] (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G) (E : Subgroup G)
    (hE : E ∈ MaximumElementaryAt p G) (hn : ¬ E ≤ frattini G)
    (hXF : frattini G ≤ F) (hEF : E ≤ F) :
    Nat.card (crossedH1 (action (frattini G) F p)) ≤
      Nat.card ((E ⊓ Subgroup.centralizer (frattini G : Set G)).map (QuotientGroup.mk' (frattini G))) :=
  card_crossedH1_le_image _ F p hXF E hE.1 (integrated_le_inner_of_socle_le F p hG hSoc cap E hE hn hEF)

theorem frattini_H1_rank_le_one_of_socle_le [Finite G] [hp : Fact p.Prime] [F.Normal] (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G) (E : Subgroup G)
    (hE : E ∈ MaximumElementaryAt p G) (hn : ¬ E ≤ frattini G)
    (hXF : frattini G ≤ F) (hEF : E ≤ F) :
    Module.finrank (ZMod p) (groupCohomology.H1 (modRepresentation (action (frattini G) F p) p)) ≤ 1 := by
  let ρ := action (frattini G) F p
  let A := modRepresentation ρ p
  haveI : Finite (groupCohomology.H1 A) := Finite.of_equiv (crossedH1 ρ) (crossedH1EquivH1 ρ p).toEquiv
  have h := frattini_card_bound_of_socle_le F p hG hSoc cap E hE hn hXF hEF
  have hle := h.trans (Subgroup.card_le_of_le (Subgroup.map_mono (f := QuotientGroup.mk' (frattini G))
    (show E ⊓ Subgroup.centralizer (frattini G : Set G) ≤ E from inf_le_left)))
  have hpE := Nat.le_of_dvd hp.out.pos (FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hG hSoc cap E hE)
  have ht := hle.trans hpE
  rw [card_crossedH1_eq_card_H1 _ p] at ht
  change Nat.card (groupCohomology.H1 A) ≤ p at ht
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at ht
  apply (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
  simpa only [pow_one] using! ht

theorem frattini_H1_zero_of_moves_of_socle_le [Finite G] [hp : Fact p.Prime] [F.Normal] (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G) (E : Subgroup G)
    (hE : E ∈ MaximumElementaryAt p G) (hn : ¬ E ≤ frattini G)
    (hXF : frattini G ≤ F) (hEF : E ≤ F)
    (hsame : E.map (QuotientGroup.mk' (frattini G)) = F.map (QuotientGroup.mk' (frattini G)))
    (hmove : ¬ elementaryCenter (frattini G) p ≤ Subgroup.centralizer (F : Set G)) :
    Module.finrank (ZMod p) (groupCohomology.H1 (modRepresentation (action (frattini G) F p) p)) = 0 := by
  let ρ := action (frattini G) F p
  let A := modRepresentation ρ p
  haveI : Finite (groupCohomology.H1 A) := Finite.of_equiv (crossedH1 ρ) (crossedH1EquivH1 ρ p).toEquiv
  have hc := centralizers_in_kernel (frattini G) F p E hE.1 hsame
    (Nat.le_of_dvd hp.out.pos (FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hG hSoc cap E hE)) hmove
  have hb : (E ⊓ Subgroup.centralizer (frattini G : Set G)).map (QuotientGroup.mk' (frattini G)) = ⊥ :=
    (Subgroup.map_eq_bot_iff _).mpr (by rwa [QuotientGroup.ker_mk'])
  have ht := frattini_card_bound_of_socle_le F p hG hSoc cap E hE hn hXF hEF
  rw [card_crossedH1_eq_card_H1 _ p, hb, show Nat.card (⊥ : Subgroup (G ⧸ frattini G)) = 1 from Nat.card_unique] at ht
  change Nat.card (groupCohomology.H1 A) ≤ 1 at ht
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at ht
  apply Nat.eq_zero_of_le_zero
  apply (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
  simpa only [pow_zero] using! ht

theorem centralizer_image_eq_of_H1_pos_of_socle_le [Finite G] [hp : Fact p.Prime] [F.Normal]
    (hG : IsPGroup p G)
    (hSoc : elementaryCenter (⊤ : Subgroup G) p ≤ frattini G) (cap : RankCap p G) (E : Subgroup G)
    (hE : E ∈ MaximumElementaryAt p G) (hn : ¬ E ≤ frattini G)
    (hXF : frattini G ≤ F) (hEF : E ≤ F)
    (hpos : 0 < Module.finrank (ZMod p) (groupCohomology.H1 (modRepresentation (action (frattini G) F p) p))) :
    (E ⊓ Subgroup.centralizer (frattini G : Set G)).map (QuotientGroup.mk' (frattini G)) =
      E.map (QuotientGroup.mk' (frattini G)) := by
  let q := QuotientGroup.mk' (frattini G)
  let L := (E ⊓ Subgroup.centralizer (frattini G : Set G)).map q
  have hle : L ≤ E.map q := Subgroup.map_mono inf_le_left
  let ρ := action (frattini G) F p
  let A := modRepresentation ρ p
  haveI : Finite (groupCohomology.H1 A) := Finite.of_equiv (crossedH1 ρ) (crossedH1EquivH1 ρ p).toEquiv
  have h := frattini_card_bound_of_socle_le F p hG hSoc cap E hE hn hXF hEF
  rw [card_crossedH1_eq_card_H1 _ p] at h
  change Nat.card (groupCohomology.H1 A) ≤ Nat.card L at h
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h
  have hlarge : 1 < Nat.card L := (Nat.one_lt_pow hpos.ne' hp.out.one_lt).trans_le h
  have hdiv := FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hG hSoc cap E hE
  have hL : Nat.card L = p :=
    ((Nat.dvd_prime hp.out).1 ((Subgroup.card_dvd_of_le hle).trans hdiv)).resolve_left hlarge.ne'
  exact Subgroup.eq_of_le_of_card_ge hle (hL ▸ Nat.le_of_dvd hp.out.pos hdiv)

end MannPeriodic.LineImplementers
end

noncomputable section
open groupCohomology Module
open MannOdd.Restriction MannOdd.RelativeCocycles
namespace MannOdd.AdjustRepresentatives
variable {P : Type} [Group P] {p : ℕ}

theorem inner_mem_relative (X : Subgroup P) [X.Normal] (x : P)
    (hpow : x ^ p = 1) (hcent : ∀ a ∈ X, Commute x a)
    (hquot : ∀ g : P, Commute (QuotientGroup.mk' X x) (QuotientGroup.mk' X g)) :
    MulAut.conj x ∈ relativeGroup X p := by
  apply (mem_relativeGroup_iff X p _).2
  constructor
  · intro y hy
    change x * y * x⁻¹ = y
    rw [(hcent y hy).eq]
    simp [mul_assoc]
  · intro g
    let z := g * x⁻¹ * g⁻¹
    have hfac : (MulAut.conj x) g * g⁻¹ = x * z := by
      change x * g * x⁻¹ * g⁻¹ = x * (g * x⁻¹ * g⁻¹)
      simp [mul_assoc]
    rw [hfac]
    have hxz : x * z ∈ X := by
      apply (QuotientGroup.eq_one_iff _).1
      change (QuotientGroup.mk' X) (x * z) = 1
      simp only [z, map_mul, map_inv, ← mul_assoc]
      rw [(hquot g).eq]
      simp [mul_assoc]
    have hcz (y : P) (hy : y ∈ X) : Commute z y := by
      let t := g⁻¹ * y * g
      have ht : t ∈ X := (inferInstance : X.Normal).conj_mem' y hy g
      have he := ((hcent t ht).inv_left).map (MulAut.conj g).toMonoidHom
      simpa [t, z, MulAut.conj_apply, mul_assoc] using! he
    have hxzc : Commute x z := by
      have he := ((Commute.refl x).inv_right).mul_right (hcent _ hxz)
      simpa [mul_assoc] using! he
    have hzpow : z ^ p = 1 := by
      change (MulAut.conj g (x⁻¹)) ^ p = 1
      rw [← map_pow, inv_pow, hpow, inv_one, map_one]
    exact ⟨hxz, fun y hy => (hcent y hy).mul_left (hcz y hy),
      by rw [hxzc.mul_pow, hpow, hzpow, one_mul]⟩

theorem adjust_of_principal (X : Subgroup P) [X.Normal] [Fact p.Prime]
    (D : Subgroup (P ⧸ X)) (x : P) (hpow : x ^ p = 1)
    (hcent : ∀ a ∈ X, Commute x a)
    (hquot : ∀ g : P, Commute (QuotientGroup.mk' X x) (QuotientGroup.mk' X g))
    (hpr : Function.Surjective (principal (restrictRep D.subtype (relativeRepresentation X p)))) :
    ∃ b : elementaryCenter X p,
      QuotientGroup.mk' X ((b : P) * x) = QuotientGroup.mk' X x ∧
      ((b : P) * x) ^ p = 1 ∧
      ∀ g : P, QuotientGroup.mk' X g ∈ D → Commute ((b : P) * x) g := by
  let q := QuotientGroup.mk' X
  let R := restrictRep D.subtype (relativeRepresentation X p)
  obtain ⟨d, hd⟩ := inner_mem_relative X x hpow hcent hquot
  let z : cocycles₁ R := ⟨fun t => Additive.ofMul (d.val t.val), by
    apply (mem_cocycles₁_iff _).2
    intro a b
    change d.val (a.val*b.val) = quotientAction X p a.val (d.val b.val) * d.val a.val
    rw [d.property, mul_comm]⟩
  obtain ⟨v, hv⟩ := hpr z
  let b : elementaryCenter X p := Additive.toMul v
  refine ⟨b, ?_, ?_, ?_⟩
  · have hb : (QuotientGroup.mk' X) b.val = 1 := (QuotientGroup.eq_one_iff _).2 b.property.1
    rw [map_mul, hb, one_mul]
  · rw [(hcent _ b.property.1).symm.mul_pow, b.property.2.2, hpow, one_mul]
  · intro g hg
    let t : D := ⟨q g,hg⟩
    have hc := congrArg (fun f : cocycles₁ R => f t) hv
    change quotientAction X p (q g) b / b = d.val (q g) at hc
    have ha : d.val (q g) = b⁻¹ * quotientAction X p (q g) b := by
      rw [← hc, div_eq_mul_inv, mul_comm]
    have hdisp := DFunLike.congr_fun hd g
    change (d.val (q g) : P) * g = x * g * x⁻¹ at hdisp
    rw [ha] at hdisp
    change (b.val⁻¹ * (g * b.val * g⁻¹)) * g = x * g * x⁻¹ at hdisp
    have hleft : b.val⁻¹ * g * b.val = x * g * x⁻¹ := by simpa [mul_assoc] using! hdisp
    have he := congrArg (fun y => b.val * y * x) hleft
    exact (show g * (b.val*x) = (b.val*x) * g by simpa [mul_assoc] using! he).symm

theorem adjust_of_H1_zero [Finite P] (X : Subgroup P) [X.Normal] [Fact p.Prime]
    (D : Subgroup (P ⧸ X)) (x : P) (hpow : x ^ p = 1)
    (hcent : ∀ a ∈ X, Commute x a)
    (hquot : ∀ g : P, Commute (QuotientGroup.mk' X x) (QuotientGroup.mk' X g))
    (hzero : finrank (ZMod p) (H1 (restrictRep D.subtype (relativeRepresentation X p))) = 0) :
    ∃ b : elementaryCenter X p,
      QuotientGroup.mk' X ((b : P) * x) = QuotientGroup.mk' X x ∧
      ((b : P) * x) ^ p = 1 ∧
      ∀ g : P, QuotientGroup.mk' X g ∈ D → Commute ((b : P) * x) g := by
  apply adjust_of_principal X D x hpow hcent hquot
  let R := restrictRep D.subtype (relativeRepresentation X p)
  haveI : Finite R := inferInstanceAs (Finite (relativeRepresentation X p))
  letI := Fintype.ofFinite D
  exact principal_surjective_of_finrank_zero R hzero

theorem adjust_frattini [Finite P] [Fact p.Prime] (hP : IsPGroup p P)
    (D : Subgroup (P ⧸ frattini P)) (x : P) (hpow : x ^ p = 1)
    (hcent : ∀ a ∈ frattini P, Commute x a)
    (hzero : finrank (ZMod p) (H1 (restrictRep D.subtype (relativeRepresentation (frattini P) p))) = 0) :
    ∃ b : elementaryCenter (frattini P) p,
      QuotientGroup.mk' (frattini P) ((b : P) * x) = QuotientGroup.mk' (frattini P) x ∧
      ((b : P) * x) ^ p = 1 ∧
      ∀ g : P, QuotientGroup.mk' (frattini P) g ∈ D → Commute ((b : P) * x) g := by
  apply adjust_of_H1_zero (frattini P) D x hpow hcent _ hzero
  intro g
  let e := frattiniQuotientEquiv hP
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

theorem independent_frattini_pair_obstruction [Finite P] [Fact p.Prime]
    (hP : IsPGroup p P) (hAut : Odd (Nat.card (MulAut P))) (hodd : 2 < p)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] (hdim : finrank (ZMod p) V = 2)
    (σ : P ⧸ frattini P →* Multiplicative V) (x y : P) (hx : x ^ p = 1) (hy : y ^ p = 1)
    (hcx : ∀ a ∈ frattini P, Commute x a) (hcy : ∀ a ∈ frattini P, Commute y a)
    (hxy : LinearIndependent (ZMod p)
      ![(σ (QuotientGroup.mk' (frattini P) x)).toAdd, (σ (QuotientGroup.mk' (frattini P) y)).toAdd])
    (hzero : finrank (ZMod p) (H1 (restrictRep σ.ker.subtype (relativeRepresentation (frattini P) p))) = 0) :
    False := by
  let q := QuotientGroup.mk' (frattini P)
  let π := σ.comp q
  obtain ⟨b, hb, hbx, hbxC⟩ := adjust_frattini hP σ.ker x hx hcx hzero
  obtain ⟨c, hc, hcy', hcyC⟩ := adjust_frattini hP σ.ker y hy hcy hzero
  apply MannOdd.SimultaneousInversion.rank_two_kernel_obstruction hAut hodd π
    ((b : P)*x) ((c : P)*y) hbx hcy' hdim
  · change LinearIndependent (ZMod p) ![(σ (q ((b:P)*x))).toAdd, (σ (q ((c:P)*y))).toAdd]
    rw [show q ((b:P)*x) = q x from hb, show q ((c:P)*y) = q y from hc]
    exact hxy
  · exact fun g hg => (hbxC g hg).symm
  · exact fun g hg => (hcyC g hg).symm

end MannOdd.AdjustRepresentatives
end

noncomputable section
open CategoryTheory Module groupCohomology
open MannOdd.Restriction MannOdd.LineLifting MannOdd.RelativeCocycles
namespace MannOdd.FrattiniLineModule
variable {p : ℕ} [Fact p.Prime] {S : Type} [Group S]

abbrev fixedLine (B : Rep.{0} (ZMod p) (Line p × S)) :=
  (restrictRep (MonoidHom.inl (Line p) S) B).ρ.invariants

private theorem line_commutes (r : Line p) (x : Line p × S) :
    (r,1) * x = x * (r,1) :=
  Prod.ext (mul_comm _ _) ((one_mul _).trans (mul_one _).symm)

def fixedLineRep (B : Rep.{0} (ZMod p) (Line p × S)) : Rep.{0} (ZMod p) (Line p × S) :=
  let W := fixedLine B
  let stable (x : Line p × S) (v : B) (hv : v ∈ W) : B.ρ x v ∈ W := by
    intro r
    have h := LinearMap.congr_fun (congrArg B.ρ (line_commutes r x)) v
    simp only [map_mul] at h
    change B.ρ (r,1) (B.ρ x v) = B.ρ x (B.ρ (r,1) v) at h
    change B.ρ (r,1) (B.ρ x v) = B.ρ x v
    rw [h, show B.ρ (r,1) v = v from hv r]
  Rep.of (X := W) {
    toFun := fun x => (B.ρ x).restrict (p := W) (q := W) (stable x)
    map_one' := LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (map_one B.ρ) v.1)
    map_mul' := fun x y => LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (map_mul B.ρ x y) v.1) }

def fixedLineIncl (B : Rep.{0} (ZMod p) (Line p × S)) : fixedLineRep B ⟶ B where
  hom'.toLinearMap := (fixedLine B).subtype
  hom'.isIntertwining' _ := rfl

def fixedLineComplement (B : Rep.{0} (ZMod p) (Line p × S)) :
    (restrictRep (MonoidHom.inr (Line p) S) (fixedLineRep B)).ρ.invariants ≃ₗ[ZMod p] B.ρ.invariants where
  toFun b := ⟨b.1.1, fun x => by
    have hs : B.ρ (1,x.2) b.1.1 = b.1.1 := congrArg Subtype.val (b.2 x.2)
    have hc : x = (x.1,1) * (1,x.2) := Prod.ext (mul_one _).symm (one_mul _).symm
    exact (LinearMap.congr_fun ((congrArg B.ρ hc).trans (map_mul _ _ _)) b.1.1).trans
      ((congrArg (B.ρ (x.1,1)) hs).trans (b.1.2 x.1))⟩
  invFun b := ⟨⟨b.1, fun r => b.2 (r,1)⟩, fun s => Subtype.ext (b.2 (1,s))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem one_dimensional_is_fixed {P : Type} [Group P] (hp : IsPGroup p P)
    (A : Rep.{0} (ZMod p) P) [FiniteDimensional (ZMod p) A] (hA : finrank (ZMod p) A = 1) :
    ∀ (g : P) (v : A), A.ρ g v = v := by
  obtain ⟨f, hf⟩ := exists_cofree_embedding hp A
  have hpos : 0 < finrank (ZMod p) A.ρ.invariants := by
    by_contra h
    haveI : Subsingleton A.ρ.invariants := (Module.finrank_zero_iff (R := ZMod p)).mp (by omega)
    haveI : Subsingleton A := ⟨fun a b => hf (funext fun _ => Subsingleton.elim _ _)⟩
    have he := (Module.finrank_zero_iff (R := ZMod p) (M := A)).2 inferInstance
    omega
  have heq : A.ρ.invariants = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    have hle := Submodule.finrank_le A.ρ.invariants
    rw [finrank_top]
    omega
  exact fun g v => (show v ∈ A.ρ.invariants by rw [heq]; exact Submodule.mem_top) g

variable {E : Type} [AddCommGroup E] [Module (ZMod p) E]

private theorem product_isPGroup : IsPGroup p (Line p × Multiplicative E) := by
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one]
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    change p • (x.1.toAdd : ZMod p) = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  · apply Multiplicative.toAdd.injective
    change p • x.2.toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

theorem exists_quotient_fixedLine_codim_one (B : Rep.{0} (ZMod p) (Line p × Multiplicative E))
    [FiniteDimensional (ZMod p) B] (hcodim : finrank (ZMod p) (B ⧸ fixedLine B) = 1) :
    ∃ q : B ⟶ Rep.trivial (ZMod p) (Line p × Multiplicative E) (ZMod p), Function.Surjective q.hom ∧
      LinearMap.range (fixedLineIncl B).hom.toLinearMap = LinearMap.ker q.hom.toLinearMap := by
  let i := fixedLineIncl B
  let W := fixedLineRep B
  let C := quotientRange i
  haveI : FiniteDimensional (ZMod p) W := inferInstanceAs (FiniteDimensional (ZMod p) (fixedLine B))
  haveI : FiniteDimensional (ZMod p) C :=
    inferInstanceAs (FiniteDimensional (ZMod p) (B ⧸ LinearMap.range i.hom.toLinearMap))
  have hc : finrank (ZMod p) C = 1 := by
    change finrank (ZMod p) (B ⧸ LinearMap.range (fixedLine B).subtype) = 1
    rw [Submodule.range_subtype]
    omega
  let e : C ≃ₗ[ZMod p] ZMod p := LinearEquiv.ofFinrankEq _ _ (hc.trans (finrank_self _).symm)
  let j : C ⟶ Rep.trivial (ZMod p) (Line p × Multiplicative E) (ZMod p) := {
    hom'.toLinearMap := e.toLinearMap
    hom'.isIntertwining' := fun g => by
      ext c
      change e (C.ρ g c) = e c
      rw [one_dimensional_is_fixed product_isPGroup C hc] }
  let π := quotientRangeMap i
  have he : LinearMap.range i.hom.toLinearMap = LinearMap.ker (π ≫ j).hom.toLinearMap := by
    ext v
    have h := congrArg (fun T : Submodule (ZMod p) B => v ∈ T) (quotientRangeMap_exact i)
    change (v ∈ LinearMap.range i.hom.toLinearMap) = (π.hom v = 0) at h
    change (v ∈ LinearMap.range i.hom.toLinearMap) ↔ e (π.hom v) = 0
    rw [h, e.map_eq_zero_iff]
  exact ⟨π ≫ j, e.surjective.comp (quotientRangeMap_surjective i), he⟩

theorem fixes_of_fixedLine_codim_le_one [Nontrivial E] [FiniteDimensional (ZMod p) E]
    (hodd : 2 < p) (B : Rep.{0} (ZMod p) (Line p × Multiplicative E)) [FiniteDimensional (ZMod p) B]
    (hcodim : finrank (ZMod p) (B ⧸ fixedLine B) ≤ 1)
    (hzero : finrank (ZMod p) (H1 (restrictRep (MonoidHom.inr (Line p) (Multiplicative E))
      (fixedLineRep B))) = 0)
    (hbound : finrank (ZMod p) (H1 B) ≤ finrank (ZMod p) B.ρ.invariants) :
    ∀ (r : Line p) (v : B), B.ρ (r,1) v = v := by
  by_cases hz : finrank (ZMod p) (B ⧸ fixedLine B) = 0
  · haveI : Subsingleton (B ⧸ fixedLine B) := Module.finrank_zero_iff.mp hz
    intro r v
    have he : (fixedLine B).mkQ v = 0 := Subsingleton.elim _ _
    exact ((Submodule.Quotient.mk_eq_zero _).mp he) r
  obtain ⟨q, hq, hExact⟩ := exists_quotient_fixedLine_codim_one B (by omega)
  let W := fixedLineRep B
  haveI : FiniteDimensional (ZMod p) W := inferInstanceAs (FiniteDimensional (ZMod p) (fixedLine B))
  exact line_fixes_of_restricted_H1_zero hodd W B (fixedLineIncl B) q Subtype.val_injective
    hq hExact (fun r w => Subtype.ext (w.2 r)) hzero
    (hbound.trans_eq (fixedLineComplement B).finrank_eq.symm)

variable {P : Type} [Group P]

abbrev frattiniCoefficients (e : (Line p × Multiplicative E) ≃* (P ⧸ frattini P)) :=
  restrictRep e.toMonoidHom (relativeRepresentation (frattini P) p)

theorem frattini_line_centralizes [Finite P] [Nontrivial E] [FiniteDimensional (ZMod p) E]
    (hodd : 2 < p) (e : (Line p × Multiplicative E) ≃* (P ⧸ frattini P))
    (hcodim : finrank (ZMod p) (frattiniCoefficients e ⧸ fixedLine (frattiniCoefficients e)) ≤ 1)
    (hzero : finrank (ZMod p) (H1 (restrictRep (MonoidHom.inr (Line p) (Multiplicative E))
      (fixedLineRep (frattiniCoefficients e)))) = 0)
    (hbound : finrank (ZMod p) (H1 (frattiniCoefficients e)) ≤
      finrank (ZMod p) (frattiniCoefficients e).ρ.invariants)
    (g : P) (r : Line p) (hg : QuotientGroup.mk' (frattini P) g = e (r,1))
    (b : elementaryCenter (frattini P) p) : Commute g (b : P) := by
  let B := frattiniCoefficients e
  haveI : Finite B := inferInstanceAs (Finite (relativeRepresentation (frattini P) p))
  have h := fixes_of_fixedLine_codim_le_one hodd B hcodim hzero hbound r (Additive.ofMul b)
  change quotientAction (frattini P) p (e (r,1)) b = b at h
  rw [← hg] at h
  have he : g * b.val * g⁻¹ = b.val := congrArg Subtype.val h
  exact (mul_inv_eq_iff_eq_mul.mp he)

end MannOdd.FrattiniLineModule
end

import FiniteAutomorphismCycles.FoldedCharacters

/-! The primary structure of the hypercenter and its elementary characters. -/

open scoped IsMulCommutative

open scoped commutatorElement

namespace PeriodicAutomorphismSequences.HypercentralSylow
open Subgroup HypercenterCertificates
variable {G : Type*} [Group G]

lemma sylow_normal_of_nilpotent [Finite G] [Group.IsNilpotent G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) : P.Normal := by
  have h : Group.IsNilpotent G ↔
      ∀ (p : ℕ) (_hp : Fact p.Prime) (P : Sylow p G), (P : Subgroup G).Normal :=
    (Group.isNilpotent_of_finite_tfae (G:=G)).out 1 4
  exact h.mp inferInstance p inferInstance P

lemma psubgroup_le_sylow_of_nilpotent [Finite G] [Group.IsNilpotent G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (Q : Subgroup G)
    (hQ : IsPGroup p Q) : Q ≤ P := by
  letI := Sylow.unique_of_normal P (sylow_normal_of_nilpotent P)
  obtain ⟨R,hR⟩ := hQ.exists_le_sylow
  simpa only [Subsingleton.elim R P] using! hR

lemma sylow_map_le_of_nilpotent [Finite G] [Group.IsNilpotent G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (f : G →* G) :
    (P : Subgroup G).map f ≤ P :=
  psubgroup_le_sylow_of_nilpotent P _ (P.isPGroup.map f)

def ambient {p : ℕ} {H : Subgroup G} (P : Sylow p H) : Subgroup G :=
  (P : Subgroup H).map H.subtype

lemma ambient_le {p : ℕ} {H : Subgroup G} (P : Sylow p H) : ambient P ≤ H := by
  rintro x ⟨y,hy,rfl⟩
  exact y.property

lemma ambient_isPGroup {p : ℕ} {H : Subgroup G} (P : Sylow p H) :
    IsPGroup p (ambient P) := P.isPGroup.map H.subtype

lemma ambient_map_le [Finite G] {p : ℕ} [Fact p.Prime]
    {H : Subgroup G} [Group.IsNilpotent H] (P : Sylow p H)
    (f : G →* G) (hH : H.map f ≤ H) : (ambient P).map f ≤ ambient P := by
  let fH : H →* H :=
    { toFun := fun x => ⟨f x,hH (Subgroup.mem_map_of_mem f x.property)⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f (x:G) (y:G)) }
  rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
  exact Subgroup.mem_map_of_mem H.subtype
    (sylow_map_le_of_nilpotent P fH (Subgroup.mem_map_of_mem fH hz))

instance ambient_characteristic [Finite G] {p : ℕ} [Fact p.Prime]
    {H : Subgroup G} [H.Characteristic] [Group.IsNilpotent H] (P : Sylow p H) :
    (ambient P).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr fun a =>
    ambient_map_le P a.toMonoidHom
      (Subgroup.characteristic_iff_map_le.mp inferInstance a)

theorem prime_dvd_hypercenter_iff_center [Finite G] (p : ℕ) [Fact p.Prime] :
    p ∣ Nat.card (hypercenter G) ↔ p ∣ Nat.card (center G) := by
  constructor
  · intro hp
    let P : Sylow p (hypercenter G) := Classical.choice inferInstance
    let Q := ambient P
    have hQne : Q ≠ ⊥ := by
      intro he
      apply P.ne_bot_of_dvd_card hp
      apply eq_bot_iff.mpr
      intro x hx
      have hxQ : (x : G) ∈ Q := ⟨x, hx, rfl⟩
      rw [he] at hxQ
      exact Subtype.ext hxQ
    have hne : Q ⊓ center G ≠ ⊥ := by
      intro he
      exact hQne (Residual.normal_hypercentral_eq_bot_of_disjoint_center Q (ambient_le P) he)
    letI : Nontrivial (Q ⊓ center G : Subgroup G) := (Subgroup.nontrivial_iff_ne_bot _).mpr hne
    have hpQ : p ∣ Nat.card (Q ⊓ center G : Subgroup G) :=
      ((ambient_isPGroup P).to_inf_left.card_eq_or_dvd).resolve_left Finite.one_lt_card.ne'
    exact hpQ.trans (Subgroup.card_dvd_of_le inf_le_right)
  · intro hp
    exact hp.trans (Subgroup.card_dvd_of_le center_le_hypercenter)

end PeriodicAutomorphismSequences.HypercentralSylow

namespace PeriodicAutomorphismSequences.PrimeAction
open Subgroup HypercenterCertificates Gluing HypercentralSylow
variable {G A : Type*} [Group G] [Group A] [Finite A]

lemma commutator_pow_left_of_central (x y : G)
    (hc : ⁅x,y⁆ ∈ center G) (n : ℕ) : ⁅x^n,y⁆ = ⁅x,y⁆^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ⁅x^(n+1),y⁆ = x^n * ⁅x,y⁆ * (x^n)⁻¹ * ⁅x^n,y⁆ := by
        simp only [pow_succ, commutatorElement_def]
        group
      _ = ⁅x,y⁆ * ⁅x^n,y⁆ := by
        rw [Subgroup.mem_center_iff.mp hc (x^n)]
        simp only [mul_assoc, mul_inv_cancel_left]
      _ = ⁅x,y⁆^(n+1) := by rw [ih, pow_succ']

lemma commute_of_central_commutator_of_coprime (x y : G)
    (hc : ⁅x,y⁆ ∈ center G) (hcop : (orderOf x).Coprime (orderOf y)) :
    Commute x y := by
  apply commutatorElement_eq_one_iff_commute.mp
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_coprimes hcop
  · apply orderOf_dvd_of_pow_eq_one
    rw [← commutator_pow_left_of_central x y hc, pow_orderOf_eq_one]
    simp
  · have hc' : ⁅y,x⁆ ∈ center G := by
      rw [← commutatorElement_inv]
      exact (center G).inv_mem hc
    have hpow : ⁅y,x⁆ ^ orderOf y = 1 := by
      rw [← commutator_pow_left_of_central y x hc', pow_orderOf_eq_one]
      simp
    have hdiv := orderOf_dvd_of_pow_eq_one hpow
    have ho : orderOf ⁅y,x⁆ = orderOf ⁅x,y⁆ := by
      rw [← commutatorElement_inv, orderOf_inv]
    exact ho ▸ hdiv

theorem commute_of_nilpotent_of_coprime [Group.IsNilpotent G]
    (x y : G) (hcop : (orderOf x).Coprime (orderOf y)) : Commute x y := by
  have hgen : ∀ x y : G, (orderOf x).Coprime (orderOf y) → Commute x y := by
    apply Group.nilpotent_center_quotient_ind (P := fun K _ _ =>
      ∀ x y : K, (orderOf x).Coprime (orderOf y) → Commute x y) G
    · intro K _ _ x y _
      exact (Subsingleton.elim (x*y) (y*x))
    · intro K _ _ ih x y hcop
      let q := QuotientGroup.mk' (center K)
      have hq : Commute (q x) (q y) := ih _ _
        (Nat.Coprime.of_dvd (orderOf_map_dvd q x) (orderOf_map_dvd q y) hcop)
      have hc : ⁅x,y⁆ ∈ center K := by
        apply (QuotientGroup.eq_one_iff _).mp
        change q ⁅x,y⁆ = 1
        rw [map_commutatorElement, hq.commutator_eq]
      exact commute_of_central_commutator_of_coprime x y hc hcop
  exact hgen x y hcop

theorem commute_hypercenter_of_coprime [Finite G] (D : Actor G A) (e : G ≃* A)
    (x y : G) (hy : y ∈ hypercenter G)
    (hcop : (orderOf x).Coprime (orderOf y)) : Commute x y := by
  let U := Residual.nilpotentResidual G
  let q := QuotientGroup.mk' U
  letI : Group.IsNilpotent (G ⧸ U) := Residual.quotient_nilpotentResidual_nilpotent
  have hq : Commute (q x) (q y) := commute_of_nilpotent_of_coprime _ _
    (Nat.Coprime.of_dvd (orderOf_map_dvd q x) (orderOf_map_dvd q y) hcop)
  have hcU : ⁅x,y⁆ ∈ U := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅x,y⁆ = 1
    rw [map_commutatorElement, hq.commutator_eq]
  have hcH : ⁅x,y⁆ ∈ hypercenter G :=
    Subgroup.commutator_le_right (⊤ : Subgroup G) (hypercenter G)
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hy)
  have hc : ⁅x,y⁆ ∈ Residual.nilpotentResidual G ⊓ hypercenter G := ⟨hcU,hcH⟩
  rw [(D.residual_separation e).2.1] at hc
  exact commutatorElement_eq_one_iff_commute.mp hc

theorem common_quotient_nilpotent [Finite G] :
    Group.IsNilpotent (G ⧸ (Residual.nilpotentResidual G ⊔ hypercenter G)) := by
  let J := Residual.nilpotentResidual G ⊔ hypercenter G
  let qU : G ⧸ Residual.nilpotentResidual G →* G ⧸ J :=
    QuotientGroup.map _ _ (MonoidHom.id G) le_sup_left
  have hU : Function.Surjective qU := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective J x
    exact ⟨QuotientGroup.mk' _ y, rfl⟩
  letI : Group.IsNilpotent (G ⧸ Residual.nilpotentResidual G) :=
    Residual.quotient_nilpotentResidual_nilpotent
  exact Group.nilpotent_of_surjective qU hU

lemma conjugation_range_isPGroup_of_coprime_centralizes [Finite G]
    (p : ℕ) [hp : Fact p.Prime] (P : Subgroup G) [P.Normal]
    (hP : IsPGroup p P)
    (hcomm : ∀ x y : G, y ∈ P → (orderOf x).Coprime (orderOf y) → Commute x y) :
    IsPGroup p (MulAut.conjNormal (H := P) : G →* MulAut P).range := by
  intro a
  obtain ⟨g, hg⟩ := a.property
  obtain ⟨k, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (orderOf_pos g).ne' p hp.out.ne_one
  refine ⟨k, ?_⟩
  apply Subtype.ext
  change (a : MulAut P) ^ p ^ k = 1
  rw [← hg, ← map_pow]
  apply MulEquiv.ext
  intro z
  apply Subtype.ext
  change g ^ p ^ k * (z : G) * (g ^ p ^ k)⁻¹ = (z : G)
  have hd : orderOf (g ^ p ^ k) ∣ m := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, ← hn, pow_orderOf_eq_one]
  have hpco : p.Coprime (orderOf (g ^ p ^ k)) :=
    Nat.Coprime.of_dvd_right hd (hp.out.coprime_iff_not_dvd.mpr hm)
  have hco : (orderOf (g ^ p ^ k)).Coprime (orderOf (z : G)) := by
    rw [Subgroup.orderOf_coe]
    exact (hP.orderOf_coprime hpco z).symm
  have hc := hcomm (g ^ p ^ k) z z.property hco
  rw [hc.eq]
  simp only [mul_inv_cancel_right]

theorem conjugation_range_isPGroup [Finite G] (D : Actor G A) (e : G ≃* A)
    (p : ℕ) [Fact p.Prime] (P : Subgroup G) [P.Normal]
    (hP : IsPGroup p P) (hPH : P ≤ hypercenter G) :
    IsPGroup p (MulAut.conjNormal (H := P) : G →* MulAut P).range :=
  conjugation_range_isPGroup_of_coprime_centralizes p P hP
    (fun x y hy hc => commute_hypercenter_of_coprime D e x y (hPH hy) hc)

theorem conjugation_range_isPGroup_nilpotent [Finite G] [Group.IsNilpotent G]
    (p : ℕ) [Fact p.Prime] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) :
    IsPGroup p (MulAut.conjNormal (H := P) : G →* MulAut P).range :=
  conjugation_range_isPGroup_of_coprime_centralizes p P hP
    (fun x y _ hc => commute_of_nilpotent_of_coprime x y hc)

lemma nilpotent_sylow_normal [Finite G] [Group.IsNilpotent G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) : (P : Subgroup G).Normal := by
  have h : Group.IsNilpotent G ↔
      ∀ (p : ℕ) (_hp : Fact p.Prime) (P : Sylow p G), (P : Subgroup G).Normal :=
    (Group.isNilpotent_of_finite_tfae (G:=G)).out 1 4
  exact h.mp inferInstance p inferInstance P

theorem abelian_sylow_le_center [Finite G] [Group.IsNilpotent G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hcomm : ∀ a b : (P : Subgroup G), a*b=b*a) :
    (P : Subgroup G) ≤ center G := by
  letI : (P : Subgroup G).Normal := nilpotent_sylow_normal P
  let f : G →* MulAut (P : Subgroup G) := MulAut.conjNormal
  have hf : IsPGroup p f.range :=
    conjugation_range_isPGroup_nilpotent p (P : Subgroup G) P.isPGroup
  let S : Sylow p f.range :=
    P.mapSurjective (f := f.rangeRestrict) f.rangeRestrict_surjective
  have hS : (S : Subgroup f.range) = ⊤ :=
    (S.maximal_isPGroup.eq_of_ge (hf.to_subgroup ⊤) le_top).symm
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro g
  have hm : (⟨f g,⟨g,rfl⟩⟩ : f.range) ∈ S := by
    change (⟨f g,⟨g,rfl⟩⟩ : f.range) ∈ (S : Subgroup f.range)
    rw [hS]
    trivial
  obtain ⟨a,ha,he⟩ := hm
  have he' : f a = f g := congrArg Subtype.val he
  have hv := congrArg (fun b : MulAut (P : Subgroup G) => (b ⟨x,hx⟩ : G)) he'
  change a*x*a⁻¹ = g*x*g⁻¹ at hv
  have hc : a*x=x*a := congrArg Subtype.val (hcomm ⟨a,ha⟩ ⟨x,hx⟩)
  apply (mul_inv_eq_iff_eq_mul).mp
  rw [← hv, hc, mul_inv_cancel_right]

theorem p_elements_central_of_abelian_sylow [Finite G] [Group.IsNilpotent G]
    {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    (hcomm : ∀ a b : (P : Subgroup G), a*b=b*a)
    (x : G) (hx : ∃ k : ℕ, x ^ p ^ k = 1) : x ∈ center G := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨n,_,hn⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hk)
  have hX : IsPGroup p (Subgroup.zpowers x) :=
    IsPGroup.of_card ((Nat.card_zpowers x).trans hn)
  letI : Unique (Sylow p G) := Sylow.unique_of_normal P (nilpotent_sylow_normal P)
  obtain ⟨R,hR⟩ := hX.exists_le_sylow
  have hxP : x ∈ P := by
    have hle : Subgroup.zpowers x ≤ (P : Subgroup G) := by
      simpa only [Subsingleton.elim R P] using! hR
    exact hle (Subgroup.mem_zpowers x)
  exact abelian_sylow_le_center P hcomm hxP

def innerSubgroup (P : Type*) [Group P] : Subgroup (MulAut P) := (MulAut.conj : P →* MulAut P).range

lemma actsInner_iff_conj_mem_inner (P : Subgroup G) [P.Normal] (g : G) :
    ActsInner P g ↔ MulAut.conjNormal (H := P) g ∈ innerSubgroup P := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a, ?_⟩
    apply MulEquiv.ext
    intro z
    apply Subtype.ext
    change (a:G) * (z:G) * (a:G)⁻¹ = g * (z:G) * g⁻¹
    exact (ha z).symm
  · rintro ⟨a,ha⟩
    refine ⟨a, ?_⟩
    intro z
    have hz := congrArg Subtype.val (DFunLike.congr_fun ha z)
    exact hz.symm

theorem actsInner_of_quotient_p_elements_central [Finite G] (D : Actor G A) (e : G ≃* A) (hlift : D.AdmitsResidualGluing)
    (p : ℕ) [hp : Fact p.Prime] (P : Subgroup G) [P.Normal]
    (hP : IsPGroup p P) (hPH : P ≤ hypercenter G)
    (hHi : ∀ h ∈ hypercenter G, ActsInner P h)
    (hQ : ∀ x : G ⧸ (Residual.nilpotentResidual G ⊔ hypercenter G),
      (∃ k : ℕ, x ^ p ^ k = 1) →
        x ∈ center (G ⧸ (Residual.nilpotentResidual G ⊔ hypercenter G)))
    (g : G) : ActsInner P g := by
  let q := QuotientGroup.mk' (Residual.nilpotentResidual G ⊔ hypercenter G)
  let f : G →* MulAut P := MulAut.conjNormal
  obtain ⟨k,m,hm,hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (orderOf_pos g).ne' p hp.out.ne_one
  have hgq : q (g^m) ∈ center (G ⧸ (Residual.nilpotentResidual G ⊔ hypercenter G)) := by
    apply hQ
    refine ⟨k, ?_⟩
    rw [← map_pow, ← pow_mul, Nat.mul_comm m (p^k), ← hn, pow_orderOf_eq_one, map_one]
  obtain ⟨a,ha⟩ := D.actsInner_of_central_mod_residual_hypercenter e hlift (g^m) hgq
  obtain ⟨b,hb⟩ := hHi a a.property
  have hgm : ActsInner P (g^m) := by
    refine ⟨b, ?_⟩
    intro z
    exact (ha ⟨z,hPH z.property⟩).trans (hb z)
  have hfm : (f g)^m ∈ innerSubgroup P := by
    rw [← map_pow]
    exact (actsInner_iff_conj_mem_inner P (g^m)).mp hgm
  obtain ⟨r,hr⟩ := conjugation_range_isPGroup D e p P hP hPH
    ⟨f g, ⟨g,rfl⟩⟩
  have hr' : (f g) ^ p ^ r = 1 := congrArg Subtype.val hr
  have hc : m.Coprime (orderOf (f g)) :=
    Nat.Coprime.of_dvd_right (orderOf_dvd_of_pow_eq_one hr')
      ((hp.out.coprime_iff_not_dvd.mpr hm).symm.pow_right r)
  obtain ⟨s,hs⟩ := exists_pow_eq_self_of_coprime hc
  apply (actsInner_iff_conj_mem_inner P g).mpr
  rw [← hs]
  exact (innerSubgroup P).pow_mem hfm s

theorem hypercenter_actsInner_ambient [Finite G] (D : Actor G A) (e : G ≃* A)
    {p : ℕ} [Fact p.Prime] (P : Sylow p (hypercenter G))
    (h : G) (hh : h ∈ hypercenter G) :
    ∃ a ∈ ambient P, ∀ x ∈ ambient P, h*x*h⁻¹ = a*x*a⁻¹ := by
  let A := ambient P
  let c : G →* MulAut A := MulAut.conjNormal
  let f : hypercenter G →* MulAut A := c.comp (hypercenter G).subtype
  have hc : IsPGroup p c.range :=
    conjugation_range_isPGroup D e p A
      (ambient_isPGroup P) (ambient_le P)
  have hf : IsPGroup p f.range := hc.to_le (by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩)
  let S : Sylow p f.range :=
    P.mapSurjective (f:=f.rangeRestrict) f.rangeRestrict_surjective
  have hS : (S : Subgroup f.range) = ⊤ :=
    (S.maximal_isPGroup.eq_of_ge (hf.to_subgroup ⊤) le_top).symm
  have hm : (⟨f ⟨h,hh⟩,⟨⟨h,hh⟩,rfl⟩⟩ : f.range) ∈ S := by
    change (⟨f ⟨h,hh⟩,⟨⟨h,hh⟩,rfl⟩⟩ : f.range) ∈ (S : Subgroup f.range)
    rw [hS]
    trivial
  obtain ⟨a,ha,he⟩ := hm
  refine ⟨a,⟨a,ha,rfl⟩,?_⟩
  intro x hx
  have he' : f a = f ⟨h,hh⟩ := congrArg Subtype.val he
  have hv := congrArg (fun b : MulAut A => (b ⟨x,hx⟩ : G)) he'
  exact hv.symm

theorem hypercenter_actsInner [Finite G] (D : Actor G A) (e : G ≃* A)
    {p : ℕ} [Fact p.Prime] (P : Sylow p (hypercenter G))
    (h : G) (hh : h ∈ hypercenter G) :
    ActsInner (ambient P) h := by
  obtain ⟨a,ha,he⟩ := hypercenter_actsInner_ambient D e P h hh
  exact ⟨⟨a,ha⟩,fun x => he x x.property⟩

theorem actsInner_of_common_quotient_p_elements_central [Finite G]
    (D : Actor G A) (e : G ≃* A) (hlift : D.AdmitsResidualGluing) {p : ℕ} [Fact p.Prime]
    (P : Sylow p (hypercenter G))
    (hQ : ∀ x : G ⧸ (Residual.nilpotentResidual G ⊔ hypercenter G),
      (∃ k : ℕ, x ^ p ^ k = 1) →
        x ∈ center (G ⧸ (Residual.nilpotentResidual G ⊔ hypercenter G)))
    (g : G) : ActsInner (ambient P) g :=
  actsInner_of_quotient_p_elements_central D e hlift p (ambient P)
    (ambient_isPGroup P) (ambient_le P) (hypercenter_actsInner D e P) hQ g

theorem exists_surjective_hom_sylow [Finite G] [Group.IsNilpotent G]
    {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) :
    ∃ f : G →* (P : Subgroup G), Function.Surjective f := by
  classical
  by_cases hpc : p ∣ Nat.card G
  · let i : (Nat.card G).primeFactors :=
      ⟨p,Nat.mem_primeFactors.mpr ⟨hp.out,hpc,Nat.card_pos.ne'⟩⟩
    let E := Sylow.directProductOfNormal (G:=G)
      (fun {_} {_} S => sylow_normal_of_nilpotent S)
    let f : G →* (P : Subgroup G) :=
      { toFun := fun x => E.symm x i P
        map_one' := by simp
        map_mul' := fun x y => by simp }
    refine ⟨f,?_⟩
    exact (Function.surjective_eval P).comp
      ((Function.surjective_eval i).comp E.symm.surjective)
  · have hcard : Nat.card (P : Subgroup G) = 1 := by
      rcases P.isPGroup.card_eq_or_dvd with he | hd
      · exact he
      · exact (hpc (hd.trans (P : Subgroup G).card_subgroup_dvd_card)).elim
    letI : Subsingleton (P : Subgroup G) := (Nat.card_eq_one_iff_unique.mp hcard).1
    exact ⟨1,fun x => ⟨1,Subsingleton.elim _ _⟩⟩

theorem exists_quotient_hypercenter_surjective_common_sylow [Finite G]
    {p : ℕ} [Fact p.Prime]
    (Qp : Sylow p (G ⧸ (Residual.nilpotentResidual G ⊔ hypercenter G))) :
    ∃ f : (G ⧸ hypercenter G) →* (Qp : Subgroup (G ⧸ (Residual.nilpotentResidual G ⊔ hypercenter G))), Function.Surjective f := by
  let J := Residual.nilpotentResidual G ⊔ hypercenter G
  let q : (G ⧸ hypercenter G) →* (G ⧸ J) :=
    QuotientGroup.map _ _ (MonoidHom.id G) le_sup_right
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective J x
    exact ⟨QuotientGroup.mk' _ y,rfl⟩
  letI : Group.IsNilpotent (G ⧸ J) := common_quotient_nilpotent
  obtain ⟨f,hf⟩ := exists_surjective_hom_sylow Qp
  exact ⟨f.comp q,hf.comp hq⟩

end PeriodicAutomorphismSequences.PrimeAction

namespace PeriodicAutomorphismSequences.Elementary
open Subgroup HypercenterCertificates
variable (p : ℕ)

def pTorsion (C : Type*) [CommGroup C] : Subgroup C :=
  (powMonoidHom p : C →* C).ker

@[simp] lemma mem_pTorsion {C : Type*} [CommGroup C] (x : C) :
    x ∈ pTorsion p C ↔ x ^ p = 1 := Iff.rfl

instance torsionModule (C : Type*) [CommGroup C] :
    Module (ZMod p) (Additive (pTorsion p C)) :=
  AddCommGroup.zmodModule (fun x => by
    change x.toMul ^ p = 1
    exact Subtype.ext x.toMul.property)

def modPAbelianization (K : Type*) [Group K] :=
  Group.Abelianization K ⧸ (powMonoidHom p : Group.Abelianization K →* Group.Abelianization K).range

instance modPCommGroup (K : Type*) [Group K] : CommGroup (modPAbelianization p K) :=
  inferInstanceAs (CommGroup (Group.Abelianization K ⧸
    (powMonoidHom p : Group.Abelianization K →* Group.Abelianization K).range))

instance modPFinite (K : Type*) [Group K] [Finite K] : Finite (modPAbelianization p K) :=
  inferInstanceAs (Finite (Group.Abelianization K ⧸
    (powMonoidHom p : Group.Abelianization K →* Group.Abelianization K).range))

def modPProjection (K : Type*) [Group K] : K →* modPAbelianization p K :=
  (QuotientGroup.mk' (powMonoidHom p : Group.Abelianization K →* Group.Abelianization K).range).comp
    (Group.Abelianization.of : K →* Group.Abelianization K)

lemma modPProjection_surjective (K : Type*) [Group K] :
    Function.Surjective (modPProjection p K) :=
  (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)

lemma modP_pow (K : Type*) [Group K] (x : modPAbelianization p K) : x ^ p = 1 := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    change (QuotientGroup.mk' _ (x ^ p)) = 1
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩

instance modPModule (K : Type*) [Group K] :
    Module (ZMod p) (Additive (modPAbelianization p K)) :=
  AddCommGroup.zmodModule (fun x => by
    change x.toMul ^ p = 1
    exact modP_pow p K x.toMul)

def modPMap {K L : Type*} [Group K] [Group L] (f : K →* L) :
    modPAbelianization p K →* modPAbelianization p L :=
  QuotientGroup.map _ _ (Group.Abelianization.map f) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨Group.Abelianization.map f x, (map_pow (Group.Abelianization.map f) x p).symm⟩)

lemma modPMap_surjective {K L : Type*} [Group K] [Group L] (f : K →* L)
    (hf : Function.Surjective f) : Function.Surjective (modPMap p f) := by
  intro x
  obtain ⟨y, rfl⟩ := modPProjection_surjective p L x
  obtain ⟨z, rfl⟩ := hf y
  exact ⟨modPProjection p K z, rfl⟩

def modPLinearMap {K L : Type*} [Group K] [Group L] (f : K →* L) :
    Additive (modPAbelianization p K) →ₗ[ZMod p] Additive (modPAbelianization p L) :=
  AddMonoidHom.toZModLinearMap p (MonoidHom.toAdditive (modPMap p f))

theorem modP_finrank_le_of_surjective [Fact p.Prime]
    {K L : Type*} [Group K] [Group L] [Finite K] (f : K →* L)
    (hf : Function.Surjective f) :
    Module.finrank (ZMod p) (Additive (modPAbelianization p L)) ≤
      Module.finrank (ZMod p) (Additive (modPAbelianization p K)) := by
  have h := (modPLinearMap p f).finrank_range_le
  have hs : Function.Surjective (modPLinearMap p f) := modPMap_surjective p f hf
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h
  exact h

instance characterModule (K C : Type*) [Group K] [CommGroup C] :
    Module (ZMod p) (Additive (K →* pTorsion p C)) :=
  AddCommGroup.zmodModule (fun x => by
    change x.toMul ^ p = 1
    apply MonoidHom.ext
    intro y
    exact Subtype.ext ((mem_pTorsion p _).mp (x.toMul y).property))

def elementaryLift {K C : Type*} [Group K] [CommGroup C]
    (χ : K →* pTorsion p C) : modPAbelianization p K →* pTorsion p C :=
  QuotientGroup.lift _ (Group.Abelianization.lift χ) (by
    rintro _ ⟨x, rfl⟩
    change Group.Abelianization.lift χ (x ^ p) = 1
    rw [map_pow]
    exact Subtype.ext ((Group.Abelianization.lift χ) x).property)

def elementaryCharacterEquiv (K C : Type*) [Group K] [CommGroup C] :
    (K →* pTorsion p C) ≃* (modPAbelianization p K →* pTorsion p C) where
  toFun := elementaryLift p
  invFun χ := χ.comp (modPProjection p K)
  left_inv χ := by ext x; rfl
  right_inv χ := by
    ext x
    obtain ⟨x, rfl⟩ := modPProjection_surjective p K x
    rfl
  map_mul' χ ψ := by
    ext x
    obtain ⟨x, rfl⟩ := modPProjection_surjective p K x
    rfl

def homAddEquiv (V W : Type*) [Group V] [CommGroup W] :
    Additive (V →* W) ≃+ (Additive V →+ Additive W) where
  toFun f := MonoidHom.toAdditive f.toMul
  invFun f := Additive.ofMul (MonoidHom.toAdditive.symm f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by ext; rfl

def elementaryCharacterLinearEquiv (K C : Type*) [Group K] [CommGroup C] :
    Additive (K →* pTorsion p C) ≃ₗ[ZMod p]
      (Additive (modPAbelianization p K) →ₗ[ZMod p] Additive (pTorsion p C)) := by
  let E := ((elementaryCharacterEquiv p K C).toAdditive.trans
    (homAddEquiv (modPAbelianization p K) (pTorsion p C))).trans
    (AddMonoidHom.toZModLinearMapEquiv p)
  exact { E with map_smul' := ZMod.map_smul E }

def torsionCharacterEquiv (Q C : Type*) [Group Q] [CommGroup C] :
    pTorsion p (Q →* C) ≃* (Q →* pTorsion p C) where
  toFun χ := χ.val.codRestrict _ (fun x => DFunLike.congr_fun χ.property x)
  invFun χ := ⟨(pTorsion p C).subtype.comp χ, by
    apply MonoidHom.ext
    intro x
    exact (χ x).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

open TwoRoots in
theorem rootsCard_eq_pow_finrank (C : Type*) [CommGroup C] [Finite C] [Fact p.Prime] :
    rootsCard C p = p ^ Module.finrank (ZMod p) (Additive (pTorsion p C)) := by
  change Nat.card (Additive (pTorsion p C)) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

open TwoRoots in
theorem character_rootsCard (Q C : Type*) [Group Q] [CommGroup C]
    [Finite Q] [Finite C] [Fact p.Prime] :
    rootsCard (Q →* C) p = p ^
      (Module.finrank (ZMod p) (Additive (modPAbelianization p Q)) *
        Module.finrank (ZMod p) (Additive (pTorsion p C))) := by
  change Nat.card (pTorsion p (Q →* C)) = _
  rw [Nat.card_congr (torsionCharacterEquiv p Q C).toEquiv]
  change Nat.card (Additive (Q →* pTorsion p C)) = _
  rw [Nat.card_congr (elementaryCharacterLinearEquiv p Q C).toEquiv]
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, Module.finrank_linearMap]

open TwoRoots in
theorem finrank_le_one_of_torsion_bound {Q C : Type*} [Group Q] [CommGroup C]
    [Finite Q] [Finite C] [Fact p.Prime]
    (hb : rootsCard (Q →* C) p ≤ rootsCard C p) (hc : 1 < rootsCard C p) :
    Module.finrank (ZMod p) (Additive (modPAbelianization p Q)) ≤ 1 := by
  rw [character_rootsCard, rootsCard_eq_pow_finrank] at hb
  rw [rootsCard_eq_pow_finrank] at hc
  have hmul := (Nat.pow_le_pow_iff_right (Fact.out (p := p.Prime)).one_lt).mp hb
  have hpos : 0 < Module.finrank (ZMod p) (Additive (pTorsion p C)) := by
    by_contra h
    have he := Nat.eq_zero_of_not_pos h
    simp [he] at hc
  exact Nat.le_of_mul_le_mul_right (by simpa only [one_mul] using! hmul) hpos

end PeriodicAutomorphismSequences.Elementary

namespace PeriodicAutomorphismSequences.Elementary
open Subgroup
variable {G : Type*} [Group G]

theorem isCyclic_of_nilpotent_abelianization [Group.IsNilpotent G]
    [IsCyclic (Group.Abelianization G)] : IsCyclic G := by
  apply Group.nilpotent_center_quotient_ind (P := fun K _ _ =>
    IsCyclic (Group.Abelianization K) → IsCyclic K) G
  · intro K _ _ _
    infer_instance
  · intro K _ _ ih hK
    letI : IsCyclic (Group.Abelianization K) := hK
    let q := QuotientGroup.mk' (center K)
    have hsurj : Function.Surjective (Group.Abelianization.map q) := by
      intro x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator (K ⧸ center K)) x
      obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (center K) y
      exact ⟨Group.Abelianization.of z, rfl⟩
    letI : IsCyclic (Group.Abelianization (K ⧸ center K)) :=
      isCyclic_of_surjective (Group.Abelianization.map q) hsurj
    letI : IsCyclic (K ⧸ center K) := ih inferInstance
    letI : CommGroup K := commGroupOfCyclicCenterQuotient q (by
      simp only [q, QuotientGroup.ker_mk']; exact le_rfl)
    exact isCyclic_of_injective (Group.Abelianization.equivOfComm.toMonoidHom)
      Group.Abelianization.equivOfComm.injective
  · infer_instance

section Linear
variable (p : ℕ) [Fact p.Prime]
variable (V : Type*) [AddCommGroup V] [Module (ZMod p) V]

theorem isAddCyclic_of_finrank_le_one [FiniteDimensional (ZMod p) V]
    (h : Module.finrank (ZMod p) V ≤ 1) : IsAddCyclic V := by
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp h
  apply isAddCyclic_of_surjective ((smulAddHom (ZMod p) V).flip v)
  exact hv

end Linear
section Cyclic
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in

theorem subsingleton_of_surjective_pow {D : Type*} [Group D] [Finite D]
    (hD : IsPGroup p D) (hs : Function.Surjective (fun x : D => x ^ p)) : Subsingleton D := by
  have hi : Function.Injective (fun x : D => x ^ p) :=
    (Finite.injective_iff_surjective).mpr hs
  have hkill : ∀ n : ℕ, ∀ x : D, x ^ p ^ n = 1 → x = 1 := by
    intro n
    induction n with
    | zero => intro x hx; simpa using! hx
    | succ n ih =>
      intro x hx
      apply ih x
      apply hi
      simpa only [one_pow, ← pow_mul, ← pow_succ] using! hx
  apply subsingleton_of_forall_eq 1
  intro x
  obtain ⟨n,hn⟩ := hD x
  exact hkill n x hn

omit [Fact p.Prime] in

theorem isCyclic_of_cyclic_pow_quotient {C : Type*} [CommGroup C] [Finite C]
    (hC : IsPGroup p C)
    [IsCyclic (C ⧸ (powMonoidHom p : C →* C).range)] : IsCyclic C := by
  let R := (powMonoidHom p : C →* C).range
  let q := QuotientGroup.mk' R
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α := C ⧸ R)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective R z
  let S := zpowers x
  let r := QuotientGroup.mk' S
  have hrx : r x = 1 := (QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_zpowers x)
  have hs : Function.Surjective (fun d : C ⧸ S => d ^ p) := by
    intro d
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective S d
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hz (q y))
    have hy : y / x ^ n ∈ R := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (y / x ^ n) = 1
      rw [map_div, map_zpow, hn, div_self']
    obtain ⟨w,hw⟩ := hy
    refine ⟨r w, ?_⟩
    change w ^ p = y / x ^ n at hw
    change r w ^ p = r y
    rw [← map_pow, hw, map_div, map_zpow, hrx, one_zpow, div_one]
  letI : Subsingleton (C ⧸ S) := subsingleton_of_surjective_pow p (hC.to_quotient S) hs
  exact ⟨x, fun y => Subgroup.mem_zpowers_iff.mp
    ((QuotientGroup.eq_one_iff y).mp (Subsingleton.elim (QuotientGroup.mk' S y) 1))⟩

theorem isCyclic_of_modP_finrank_le_one {K : Type*} [Group K] [Finite K]
    (hK : IsPGroup p K)
    (hd : Module.finrank (ZMod p) (Additive (modPAbelianization p K)) ≤ 1) : IsCyclic K := by
  letI : IsAddCyclic (Additive (modPAbelianization p K)) :=
    isAddCyclic_of_finrank_le_one p _ hd
  letI : IsCyclic (modPAbelianization p K) := isAddCyclic_additive_iff.mp inferInstance
  letI : IsCyclic (Group.Abelianization K ⧸ (powMonoidHom p : Group.Abelianization K →* Group.Abelianization K).range) :=
    inferInstanceAs (IsCyclic (modPAbelianization p K))
  letI : IsCyclic (Group.Abelianization K) := isCyclic_of_cyclic_pow_quotient p
    (hK.of_surjective (Group.Abelianization.of : K →* Group.Abelianization K) (QuotientGroup.mk'_surjective _))
  letI : Group.IsNilpotent K := hK.isNilpotent
  exact isCyclic_of_nilpotent_abelianization

end Cyclic
end PeriodicAutomorphismSequences.Elementary

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates TwoRoots HypercentralSylow
variable {I : Type*} [Fintype I] (s : Equiv.Perm I)
    (X : I → Type*) [∀ i, Group (X i)] [∀ i, Finite (X i)]
    (α : ∀ i, X (s i) ≃* MulAut (X i))
include α

theorem cycle_common_quotients
    (htrans : ∀ i j, ∃ n : ℕ, s^[n] i = j) (i j : I) :
    Nonempty ((X i ⧸ hypercenter (X i)) ≃* (X j ⧸ hypercenter (X j))) := by
  obtain ⟨n, rfl⟩ := htrans i j
  induction n with
  | zero => exact ⟨MulEquiv.refl _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨d⟩ := ih
    exact ⟨d.trans ((cycle_quotients s X α _).2.some)⟩

theorem cycle_prime_rank_le_one
    (htrans : ∀ i j, ∃ n : ℕ, s^[n] i = j) (p : ℕ) [Fact p.Prime]
    (i j : I) (hp : p ∣ Nat.card (hypercenter (X j))) :
    Module.finrank (ZMod p)
      (Additive (Elementary.modPAbelianization p (X i ⧸ hypercenter (X i)))) ≤ 1 := by
  classical
  let d := fun k => (cycle_common_quotients s X α htrans i k).some
  have hpC : p ∣ Nat.card (center (∀ i, X i)) :=
    ((prime_dvd_hypercenter_iff_center p).mp hp).trans
      (Subgroup.card_dvd_of_injective (centerSingle X j) (centerSingle_injective X j))
  apply Elementary.finrank_le_one_of_torsion_bound p
    (FoldedCharacters.common_quotient_torsion_bound X s α d p)
  have hne : rootsCard (center (∀ i, X i)) p ≠ 1 := by
    intro he
    exact ((rootsCard_eq_one_iff_not_dvd_card p).mp he) hpC
  have hpos := rootsCard_pos (center (∀ i, X i)) p
  omega

theorem cycle_prime_quotient_cyclic
    (htrans : ∀ i j, ∃ n : ℕ, s^[n] i = j) (p : ℕ) [Fact p.Prime]
    (i j : I) (hp : p ∣ Nat.card (hypercenter (X j)))
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P)
    (f : (X i ⧸ hypercenter (X i)) →* P) (hf : Function.Surjective f) : IsCyclic P := by
  apply Elementary.isCyclic_of_modP_finrank_le_one p hP
  exact (Elementary.modP_finrank_le_of_surjective p f hf).trans
    (cycle_prime_rank_le_one s X α htrans p i j hp)

end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences
open Subgroup HypercenterCertificates
open scoped Pointwise

abbrev commonKernel (G : Type*) [Group G] : Subgroup G :=
  Residual.nilpotentResidual G ⊔ hypercenter G

abbrev CommonQuotient (G : Type*) [Group G] := G ⧸ commonKernel G

variable {I : Type*} [Finite I] (X : I → Type*) [∀ i, Group (X i)]

theorem mem_commonKernel_pi (x : ∀ i, X i) :
    x ∈ commonKernel (∀ i, X i) ↔ ∀ i, x i ∈ commonKernel (X i) := by
  constructor
  · exact fun hx i => eval_mem_residual_sup_hypercenter X x hx i
  · intro hx
    have hex (i : I) : ∃ u ∈ Residual.nilpotentResidual (X i),
        ∃ h ∈ hypercenter (X i), u * h = x i := by
      have hi : x i ∈ (Residual.nilpotentResidual (X i) : Set (X i)) *
          (hypercenter (X i) : Set (X i)) := by
        rw [← Subgroup.mul_normal]
        exact hx i
      exact hi
    choose u hu h hh he using hex
    have hU := (mem_nilpotentResidual_pi X u).mpr hu
    have hH := (mem_hypercenter_pi X h).mpr hh
    have hprod := (commonKernel (∀ i, X i)).mul_mem
      ((le_sup_left : Residual.nilpotentResidual (∀ i, X i) ≤ commonKernel _) hU)
      ((le_sup_right : hypercenter (∀ i, X i) ≤ commonKernel _) hH)
    have hmul : u * h = x := funext he
    rwa [hmul] at hprod

def commonProjection (i : I) : CommonQuotient (∀ i, X i) →* CommonQuotient (X i) :=
  QuotientGroup.map _ _ (Pi.evalMonoidHom X i)
    (fun x hx => (mem_commonKernel_pi X x).mp hx i)

theorem common_projections_injective {x y : CommonQuotient (∀ i, X i)}
    (he : ∀ i, commonProjection X i x = commonProjection X i y) : x = y := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (commonKernel (∀ i, X i)) x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (commonKernel (∀ i, X i)) y
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply (mem_commonKernel_pi X _).mpr
  intro i
  exact QuotientGroup.eq_iff_div_mem.mp (he i)

theorem common_center_of_coordinatewise (x : CommonQuotient (∀ i, X i))
    (hx : ∀ i, commonProjection X i x ∈ center (CommonQuotient (X i))) :
    x ∈ center (CommonQuotient (∀ i, X i)) := by
  apply mem_center_iff.mpr
  intro y
  apply common_projections_injective X
  intro i
  simp only [map_mul]
  exact mem_center_iff.mp (hx i) _

variable [Fintype I] [∀ i, Finite (X i)]

theorem cycle_common_p_elements_central
    (s : Equiv.Perm I) (α : ∀ i, X (s i) ≃* MulAut (X i))
    (htrans : ∀ i j, ∃ n : ℕ, s^[n] i = j) (p : ℕ) [Fact p.Prime]
    (j : I) (hp : p ∣ Nat.card (hypercenter (X j)))
    (x : CommonQuotient (∀ i, X i)) (hx : ∃ k : ℕ, x ^ p ^ k = 1) :
    x ∈ center (CommonQuotient (∀ i, X i)) := by
  apply common_center_of_coordinatewise X
  intro i
  let R : Sylow p (CommonQuotient (X i)) := Classical.choice inferInstance
  letI : Group.IsNilpotent (CommonQuotient (X i)) := PrimeAction.common_quotient_nilpotent
  obtain ⟨f, hf⟩ := PrimeAction.exists_quotient_hypercenter_surjective_common_sylow R
  letI : IsCyclic R := cycle_prime_quotient_cyclic s X α htrans p i j hp R.isPGroup f hf
  apply PrimeAction.p_elements_central_of_abelian_sylow R
    (fun a b => mul_comm a b)
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by rw [← map_pow, hk, map_one]⟩

end PeriodicAutomorphismSequences

namespace PeriodicAutomorphismSequences.SylowAssembly
open Subgroup HypercentralSylow
variable (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G]

theorem exists_sylow_product :
    ∃ P : (p : (Nat.card G).primeFactors) → Sylow p G,
      ∃ E : (∀ p, P p) ≃* G, ∀ p x, E (Pi.mulSingle p x) = (x : G) := by
  classical
  letI := Fintype.ofFinite G
  let ps := (Nat.card G).primeFactors
  let P : (p : ps) → Sylow p G := fun _ => default
  letI : ∀ p, Fintype (P p) := fun p => Fintype.ofFinite (P p)
  have hcomm : Pairwise fun p₁ p₂ : ps =>
      ∀ x y : G, x ∈ P p₁ → y ∈ P p₂ → Commute x y := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hne
    letI := Fact.mk (Nat.prime_of_mem_primeFactors hp₁)
    letI := Fact.mk (Nat.prime_of_mem_primeFactors hp₂)
    have hne' : p₁ ≠ p₂ := by simpa using! hne
    apply Subgroup.commute_of_normal_of_disjoint _ _
      (sylow_normal_of_nilpotent _) (sylow_normal_of_nilpotent _)
    exact IsPGroup.disjoint_of_ne p₁ p₂ hne' _ _ (P ⟨p₁, hp₁⟩).isPGroup (P ⟨p₂, hp₂⟩).isPGroup
  let f := Subgroup.noncommPiCoprod hcomm
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · apply Subgroup.injective_noncommPiCoprod_of_iSupIndep
      apply independent_of_coprime_order hcomm
      rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hne
      letI := Fact.mk (Nat.prime_of_mem_primeFactors hp₁)
      letI := Fact.mk (Nat.prime_of_mem_primeFactors hp₂)
      have hne' : p₁ ≠ p₂ := by simpa using! hne
      simp only [← Nat.card_eq_fintype_card]
      exact IsPGroup.coprime_card_of_ne p₁ p₂ hne' _ _
        (P ⟨p₁, hp₁⟩).isPGroup (P ⟨p₂, hp₂⟩).isPGroup
    · simp only [← Nat.card_eq_fintype_card]
      calc
        Nat.card (∀ p : ps, P p) = ∏ p : ps, Nat.card (P p) := Nat.card_pi
        _ = ∏ p : ps, p.1 ^ (Nat.card G).factorization p.1 := by
          congr 1 with ⟨p, hp⟩
          exact @Sylow.card_eq_multiplicity _ _ _ p ⟨Nat.prime_of_mem_primeFactors hp⟩ (P ⟨p, hp⟩)
        _ = ∏ p ∈ ps, p ^ (Nat.card G).factorization p :=
          Finset.prod_finset_coe (fun p => p ^ (Nat.card G).factorization p) _
        _ = (Nat.card G).factorization.prod (· ^ ·) := rfl
        _ = Nat.card G := Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
  refine ⟨P, MulEquiv.ofBijective f hf, fun p x => ?_⟩
  change Subgroup.noncommPiCoprod hcomm (Pi.mulSingle p x) = x
  exact Subgroup.noncommPiCoprod_mulSingle (hcomm := hcomm) p x

theorem inner_of_inner_on_sylows (φ : MulAut G)
    (h : ∀ p : ℕ, ∀ (_ : Fact p.Prime) (P : Sylow p G),
      ∃ a : P, ∀ x : P, φ (x : G) = (a : G) * (x : G) * (a : G)⁻¹) :
    ∃ a : G, φ = MulAut.conj a := by
  classical
  obtain ⟨P, E, hE⟩ := exists_sylow_product G
  have hs (p : (Nat.card G).primeFactors) :=
    h p ⟨Nat.prime_of_mem_primeFactors p.property⟩ (P p)
  choose a ha using hs
  refine ⟨E a, ?_⟩
  have he : φ.toMonoidHom.comp E.toMonoidHom =
      (MulAut.conj (E a)).toMonoidHom.comp E.toMonoidHom := by
    apply MonoidHom.pi_ext
    intro p x
    change φ (E (Pi.mulSingle p x)) = E a * E (Pi.mulSingle p x) * (E a)⁻¹
    rw [hE, ha]
    symm
    rw [← hE p x, ← map_inv, ← map_mul, ← map_mul]
    have ht : a * Pi.mulSingle p x * a⁻¹ = Pi.mulSingle p (a p * x * (a p)⁻¹) := by
      funext q
      by_cases hq : q = p
      · subst q; simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same]
      · simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne hq,
          mul_one, mul_inv_cancel]
    rw [ht]
    simp only [hE]
    rfl
  apply MulEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := E.surjective x
  exact DFunLike.congr_fun he y

end PeriodicAutomorphismSequences.SylowAssembly

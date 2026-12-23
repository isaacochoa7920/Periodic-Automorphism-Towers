import FiniteAutomorphismCycles.MultipleRank

/-! A marked cycle records each phase as the automorphism group of its predecessor. -/

open scoped IsMulCommutative

open scoped commutatorElement

namespace MannPeriodic
universe u v

structure Cycle (ι : Type u) where
  prev : Equiv.Perm ι
  orbit : ∀ i j : ι, ∃ n : ℕ, (prev^[n]) i = j
  Phase : ι → Type v
  group : ∀ i, Group (Phase i)
  finite : ∀ i, Finite (Phase i)
  mark : ∀ i, Phase i ≃* MulAut (Phase (prev i))

attribute [instance] Cycle.group Cycle.finite
namespace Cycle
variable {ι : Type u} (C : Cycle.{u,v} ι)

def edge (i : ι) : C.Phase (C.prev i) →* C.Phase i :=
  (C.mark i).symm.toMonoidHom.comp MulAut.conj

def fold : Monoid.End (∀ i, C.Phase i) where
  toFun x i := C.edge i (x (C.prev i))
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun i => map_mul (C.edge i) _ _

def eval (i : ι) : (∀ j, C.Phase j) →* C.Phase i where
  toFun x := x i
  map_one' := rfl
  map_mul' _ _ := rfl

end Cycle
end MannPeriodic

namespace MannPeriodic.Reduction
open Subgroup MannOdd PeriodicAutomorphismSequences.Elementary MannOdd.OuterQuotient
variable {G : Type*} [Group G]

theorem nilpotent_of_nilpotent_actor (h : Group.IsNilpotent (MulAut G)) : Group.IsNilpotent G :=
  isNilpotent_of_ker_le_center MulAut.conj (le_of_eq ker_inner_marking)

theorem commutes_of_cyclic_actor [IsCyclic (MulAut G)] (x y : G) : x * y = y * x :=
  (MulAut.conj.isMulCommutative_of_isCyclic_of_ker_le_center (le_of_eq ker_inner_marking)).is_comm.comm x y

theorem prime_subgroups_centralize [Finite G] (hn : Group.IsNilpotent G)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) (P Q : Subgroup G)
    (hp : IsPGroup p P) (hq : IsPGroup q Q) : P ≤ centralizer (Q : Set G) := by
  obtain ⟨S, hPS⟩ := hp.exists_le_sylow
  obtain ⟨T, hQT⟩ := hq.exists_le_sylow
  have norm := ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 4).mp hn
  letI : (S : Subgroup G).Normal := norm p inferInstance S
  letI : (T : Subgroup G).Normal := norm q inferInstance T
  have hd := IsPGroup.disjoint_of_ne p q hne _ _ S.isPGroup T.isPGroup
  have h : (S : Subgroup G) ≤ centralizer (T : Set G) := by
    apply commutator_eq_bot_iff_le_centralizer.mp
    exact eq_bot_iff.mpr ((commutator_le_inf _ _).trans hd.le_bot)
  exact hPS.trans (h.trans (centralizer_le hQT))

theorem eq_one_of_fixes_head [Finite G] {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    (hne : p ≠ q) (hG : IsPGroup p G) (a : MulAut G) (ha : orderOf a = q)
    (hhead : ∀ g : G, modPProjection p G (a g) = modPProjection p G g) : a = 1 := by
  classical
  let f := modPProjection p G
  let K := a.toMonoidHom.eqLocus (MonoidHom.id G)
  let B := zpowers a
  have hB : IsPGroup q B := IsPGroup.of_card (n := 1) (by simpa [B] using! (Nat.card_zpowers a).trans ha)
  have hact : ∀ b : B, ∀ x : G, f (b.val x) = f x := by
    let D : Subgroup (MulAut G) :=
      { carrier := {d | ∀ x : G, f (d x) = f x}
        one_mem' := fun _ => rfl
        mul_mem' := fun u v x => (u _).trans (v x)
        inv_mem' := fun {d} hd x => by
          have h := hd (d.symm x)
          simpa using! h.symm }
    exact fun b => (zpowers_le.mpr (show a ∈ D from hhead)) b.property
  have htop : K.map f = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨g, rfl⟩ := modPProjection_surjective p G v
    let X := f ⁻¹' {f g}
    letI : MulAction B X :=
      { smul b x := ⟨b.val x.val, (hact b x.val).trans x.property⟩
        one_smul _ := rfl
        mul_smul _ _ _ := rfl }
    obtain ⟨n, hn⟩ := (hG.to_subgroup f.ker).exists_card_eq
    have hc : Nat.card X = p ^ n := (Nat.card_congr (f.fiberEquivKer g)).trans hn
    have hqX : ¬ q ∣ Nat.card X := by
      rw [hc]
      exact fun h => hne (((Nat.prime_dvd_prime_iff_eq hq.out (Fact.out : p.Prime)).mp
        (hq.out.dvd_of_dvd_pow h)).symm)
    obtain ⟨x, hx⟩ := hB.nonempty_fixed_point_of_prime_not_dvd_card X hqX
    exact ⟨x.val, congrArg Subtype.val (hx ⟨a, mem_zpowers a⟩), x.property⟩
  have hK : K = ⊤ := frattini_nongenerating (by
    rw [frattini_eq_modP_ker hG, ← Subgroup.comap_map_eq, htop, comap_top])
  ext x
  exact show x ∈ K from hK ▸ mem_top x

theorem pgroup_actor_of_nonabelian [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hG : IsPGroup p G) (hc : commutator G ≠ ⊥)
    (hn : Group.IsNilpotent (MulAut G)) : IsPGroup p (MulAut G) := by
  classical
  obtain ⟨z, hzD, hzZ, hz⟩ := UniqueMaximum.exists_central_prime_order p hG (commutator G) hc
  let D := Multiplicative (ZMod p)
  let L := zpowers z
  let e : D ≃* L := mulEquivOfPrimeCardEq (Nat.card_zmod p) ((Nat.card_zpowers z).trans hz)
  let j := L.subtype.comp e.toMonoidHom
  let f := modPProjection p G
  have hjD (d : D) : j d ∈ commutator G := zpowers_le.mpr hzD (e d).property
  have hjZ (d : D) : j d ∈ center G := zpowers_le.mpr hzZ (e d).property
  have hfj (d : D) : f (j d) = 1 := Group.Abelianization.commutator_le_ker f (hjD d)
  have hD (d : D) : d ^ p = 1 := ZModModule.char_nsmul_eq_zero p d.toAdd
  have uniquePrime (q : ℕ) (hq : q.Prime) (hdiv : q ∣ Nat.card (MulAut G)) : q = p := by
    by_contra hne
    letI : Fact q.Prime := ⟨hq⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' q hdiv
    let B := zpowers a
    have hB : IsPGroup q B := IsPGroup.of_card (n := 1)
      (by simpa [B] using! (Nat.card_zpowers a).trans ha)
    have centralizes (T : Subgroup (MulAut G)) (hT : IsPGroup p T) : a ∈ centralizer (T : Set _) :=
      prime_subgroups_centralize hn hne B T hB hT (mem_zpowers a)
    have haI := centralizes (innerAut G) (hG.of_surjective MulAut.conj.rangeRestrict
      MulAut.conj.rangeRestrict_surjective)
    let δ := centralDisplacement a haI
    have haD (d : D) : a (j d) = j d := by
      have hh := congrArg Subtype.val (show δ (j d) = 1 from
        Group.Abelianization.commutator_le_ker δ (hjD d))
      exact mul_inv_eq_one.mp hh
    have head (x : G) : f (a x) = f x := by
      change Additive.ofMul (f (a x)) = Additive.ofMul (f x)
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).mp
      intro φ
      rw [map_sub, sub_eq_zero]
      let χ : modPAbelianization p G →* D := φ.toAddMonoidHom.toMultiplicative
      let s := CentralCharacters.shear j f hjZ hfj χ
      have hs : s ^ p = 1 := CentralCharacters.shear_pow_eq_one j f hjZ hfj p hD χ
      have hT : IsPGroup p (zpowers s) := by
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp
          (show orderOf s ∣ p ^ 1 by simpa using! orderOf_dvd_of_pow_eq_one hs)
        exact IsPGroup.of_card ((Nat.card_zpowers s).trans hk)
      have hcomm := Subgroup.mem_centralizer_iff.mp (centralizes _ hT) s (mem_zpowers s)
      have hh := congrArg (fun t : MulAut G => t x) hcomm
      change j (χ (f (a x))) * a x = a (j (χ (f x)) * x) at hh
      rw [map_mul, haD] at hh
      exact e.injective (Subtype.ext (mul_right_cancel hh))
    have haf := eq_one_of_fixes_head (Ne.symm hne) hG a ha head
    exact hq.ne_one (ha.symm.trans (by rw [haf, orderOf_one]))
  have hpos : Nat.card (MulAut G) ≠ 0 := Nat.card_pos.ne'
  apply IsPGroup.of_card (n := (Nat.card (MulAut G)).primeFactorsList.length)
  rw [← List.prod_replicate]
  have hh (q : ℕ) (hq : q ∈ (Nat.card (MulAut G)).primeFactorsList) : q = p :=
    let ht := (Nat.mem_primeFactorsList hpos).mp hq
    uniquePrime q ht.1 ht.2
  rw [← List.eq_replicate_of_mem hh, Nat.prod_primeFactorsList hpos]

end MannPeriodic.Reduction

namespace MannPeriodic.Reduction
open Subgroup MannOdd PeriodicAutomorphismSequences.Elementary
variable {G : Type*} [Group G]

private theorem zpowers_pgroup {p : ℕ} [hp : Fact p.Prime] {a : G} (h : a ^ p = 1) :
    IsPGroup p (zpowers a) := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp
    (show orderOf a ∣ p ^ 1 by simpa using! orderOf_dvd_of_pow_eq_one h)
  exact IsPGroup.of_card ((Nat.card_zpowers a).trans hk)

private theorem two_factors {A : Type*} [Group A] {ι : Type*} (F : ι → Type*)
    [∀ i, Group (F i)] [∀ i, IsCyclic (F i)] (e : A ≃* (∀ i, F i)) (h : ¬ IsCyclic A) :
    ∃ i j : ι, i ≠ j := by
  classical
  by_cases he : IsEmpty ι
  · letI : IsEmpty ι := he
    exact False.elim (h (isCyclic_of_surjective e.symm e.symm.surjective))
  · let i : ι := Classical.choice (not_isEmpty_iff.mp he)
    by_contra! h'
    letI : Unique ι := ⟨⟨i⟩, fun j => h' j i⟩
    let b := (MulEquiv.piUnique F).symm.trans e.symm
    exact h (isCyclic_of_surjective b b.surjective)

theorem coordinate_shear_and_sign {ι : Type*} [Finite ι] (n : ι → ℕ) (hn : ∀ i, 1 < n i)
    {p : ℕ} [hp : Fact p.Prime] {i j : ι} (hne : i ≠ j) (hi : p ∣ n i) (hj : p ∣ n j) :
    let Y := (k : ι) → Multiplicative (ZMod (n k))
    ∃ s r : MulAut Y, orderOf s = p ∧ r ^ 2 = 1 ∧ r * s = s⁻¹ * r ∧
      ∀ (x : Y) (k : ι), k ≠ i → s x k = x k := by
  classical
  let F := fun k => Multiplicative (ZMod (n k))
  let Y := (k : ι) → F k
  let D := Multiplicative (ZMod p)
  letI (k : ι) : NeZero (n k) := ⟨Nat.ne_zero_of_lt (lt_trans Nat.zero_lt_one (hn k))⟩
  have hd : p ∣ Nat.card (F i) := (Nat.card_zmod (n i)).symm ▸ hi
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
  let e : D ≃* zpowers z := mulEquivOfPrimeCardEq (Nat.card_zmod p) ((Nat.card_zpowers z).trans hz)
  let t := (MonoidHom.mulSingle F i).comp ((zpowers z).subtype.comp e.toMonoidHom)
  let u : Y →* D := ((ZMod.castHom hj (ZMod p)).toAddMonoidHom.toMultiplicative).comp
    (Pi.evalMonoidHom F j)
  have ht (d : D) : t d ∈ center Y := mem_center_iff.mpr fun x => mul_comm x _
  have htj (d : D) : u (t d) = 1 := by
    change Multiplicative.ofAdd ((ZMod.castHom hj (ZMod p)) ((Pi.mulSingle i (e d).val j).toAdd)) = 1
    rw [Pi.mulSingle_eq_of_ne hne.symm]
    exact congrArg Multiplicative.ofAdd (map_zero _)
  have htinj : Function.Injective t :=
    (Pi.mulSingle_injective (M := F) i).comp (Subtype.coe_injective.comp e.injective)
  let s := CentralCharacters.shear t u ht htj (MonoidHom.id D)
  have hpow (d : D) : d ^ p = 1 := ZModModule.char_nsmul_eq_zero p d.toAdd
  have hsp : s ^ p = 1 := CentralCharacters.shear_pow_eq_one t u ht htj p hpow (MonoidHom.id D)
  let y : Y := Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod (n j)))
  have hy : u y = Multiplicative.ofAdd (1 : ZMod p) := by
    change Multiplicative.ofAdd ((ZMod.castHom hj (ZMod p)) (Multiplicative.toAdd (Pi.mulSingle (M := F) j (Multiplicative.ofAdd (1 : ZMod (n j))) j))) = _
    rw [Pi.mulSingle_eq_same]
    exact congrArg Multiplicative.ofAdd (map_one _)
  have hneS : s ≠ 1 := by
    intro h
    have hh : t (u y) * y = 1 * y := by
      simpa only [one_mul] using! congrArg (fun a : MulAut Y => a y) h
    have h0 := htinj ((mul_right_cancel hh).trans t.map_one.symm)
    rw [hy] at h0
    exact one_ne_zero (show (1 : ZMod p) = 0 from h0)
  have horder : orderOf s = p := ((Nat.dvd_prime hp.out).mp
    (orderOf_dvd_of_pow_eq_one hsp)).resolve_left (fun h => hneS (orderOf_eq_one_iff.mp h))
  let ri (k : ι) : MulAut (F k) := if k = i then MulEquiv.inv (F k) else MulEquiv.refl _
  let r : MulAut Y := MulEquiv.piCongrRight ri
  have hrapply (x : Y) (k : ι) : (r x) k = if k = i then (x k)⁻¹ else x k := by
    change (ri k) (x k) = _
    by_cases hk : k = i <;> simp [ri, hk]
  have hrr : r ^ 2 = 1 := by
    apply MulEquiv.ext
    intro x
    funext k
    change (r (r x)) k = x k
    by_cases hk : k = i
    · simp only [hrapply, ite_eq_left hk]
      exact inv_inv _
    · simp only [hrapply, ite_eq_right hk]
  have hrj (x : Y) : u (r x) = u x := by
    change Multiplicative.ofAdd ((ZMod.castHom hj (ZMod p)) ((r x j).toAdd)) = _
    rw [hrapply, ite_eq_right hne.symm]
    rfl
  have hrt (d : D) : r (t d) = (t d)⁻¹ := by
    funext k
    rw [hrapply]
    change (if k = i then (Pi.mulSingle i (e d).val k)⁻¹ else Pi.mulSingle i (e d).val k) =
      (Pi.mulSingle i (e d).val k)⁻¹
    by_cases hk : k = i <;> simp [hk, Pi.mulSingle_eq_of_ne]
  refine ⟨s, r, horder, hrr, ?_, ?_⟩
  · apply MulEquiv.ext
    intro x
    change r (t (u x) * x) = (t (u (r x)))⁻¹ * r x
    rw [map_mul, hrt, hrj]
  · intro x k hk
    change (Pi.mulSingle i (e (u x)).val k) * x k = x k
    rw [Pi.mulSingle_eq_of_ne hk, one_mul]

theorem exists_inverted_shear {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} [Fact p.Prime] (hA : IsPGroup p A) (hc : ¬ IsCyclic A) :
    ∃ s r : MulAut A, orderOf s = p ∧ r ^ 2 = 1 ∧ r * s = s⁻¹ * r := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  let F := fun k => Multiplicative (ZMod (n k))
  let Y := (k : ι) → F k
  letI (k : ι) : NeZero (n k) := ⟨Nat.ne_zero_of_lt (lt_trans Nat.zero_lt_one (hn k))⟩
  obtain ⟨i, j, hij⟩ := two_factors F e hc
  have hdiv (k : ι) : p ∣ n k := by
    have hev : Function.Surjective (Pi.evalMonoidHom F k) :=
      fun y => ⟨Pi.mulSingle k y, Pi.mulSingle_eq_same (M := F) k y⟩
    have hd := ((hA.of_equiv e).of_surjective (Pi.evalMonoidHom F k) hev).card_eq_or_dvd
    change Nat.card (ZMod (n k)) = 1 ∨ p ∣ Nat.card (ZMod (n k)) at hd
    rwa [Nat.card_zmod, or_iff_right (hn k).ne'] at hd
  obtain ⟨s, r, hs, hr, hrs, _⟩ := coordinate_shear_and_sign n hn hij (hdiv i) (hdiv j)
  let b := (MulAut.congr e).symm
  refine ⟨b s, b r, (b.orderOf_eq s).trans hs, ?_, ?_⟩
  · rw [← map_pow, hr, map_one]
  · simpa only [map_mul, map_inv] using! congrArg b hrs

theorem nonnilpotent_actor_abelian {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} [Fact p.Prime] (hodd : 2 < p) (hA : IsPGroup p A)
    (hc : ¬ IsCyclic A) : ¬ Group.IsNilpotent (MulAut A) := by
  obtain ⟨s, r, hs, hr, hrs⟩ := exists_inverted_shear hA hc
  intro hnA
  have hsp : s ^ p = 1 := hs ▸ pow_orderOf_eq_one s
  have hc := prime_subgroups_centralize hnA (p := p) (q := 2) hodd.ne'
    (zpowers s) (zpowers r) (zpowers_pgroup hsp) (zpowers_pgroup hr) (mem_zpowers s)
  have hcomm := mem_centralizer_iff.mp hc r (mem_zpowers r)
  have ss : s = s⁻¹ := mul_right_cancel (hcomm.symm.trans hrs)
  have hss : s ^ 2 = 1 := by simpa only [sq, ← ss] using! mul_inv_cancel s
  have hd := orderOf_dvd_of_pow_eq_one hss
  rw [hs] at hd
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hodd) hd

theorem card_actor_one_of_abelian {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} [hp : Fact p.Prime] (hodd : 2 < p) (hA : IsPGroup p (MulAut A)) :
    Nat.card (MulAut A) = 1 := by
  classical
  have hcop : p.Coprime 2 := hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) hodd)
  have horder (a : MulAut A) (ha : a ^ 2 = 1) : a = 1 :=
    (hA.powEquiv hcop).injective (ha.trans (one_pow 2).symm)
  have hinv : MulEquiv.inv A = (1 : MulAut A) := horder _ (by
    ext x
    exact inv_inv x)
  have hsq (x : A) : x ^ 2 = 1 := by
    have hx := congrArg (fun t : MulAut A => t x) hinv
    change x⁻¹ = x at hx
    calc
      x ^ 2 = x * x := sq x
      _ = x * x⁻¹ := congrArg (x * ·) hx.symm
      _ = 1 := mul_inv_cancel x
  have h2 : IsPGroup 2 A := fun x => ⟨1, by simpa using! hsq x⟩
  haveI hcyc : IsCyclic A := by
    by_contra hn
    obtain ⟨s, _, hs, _, _⟩ := exists_inverted_shear h2 hn
    have h := horder s (hs ▸ pow_orderOf_eq_one s)
    rw [h, orderOf_one] at hs
    contradiction
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  have hd := orderOf_dvd_of_pow_eq_one (hsq g)
  rw [hg, Nat.dvd_prime Nat.prime_two] at hd
  rcases hd with h | h <;> rw [IsCyclic.card_mulAut, h] <;> decide

theorem card_one_of_cyclic_odd_actor [Finite G] {p : ℕ} [Fact p.Prime]
    (hodd : 2 < p) [IsCyclic (MulAut G)] (ha : IsPGroup p (MulAut G)) :
    Nat.card (MulAut G) = 1 := by
  letI : CommGroup G := { ‹Group G› with mul_comm := commutes_of_cyclic_actor }
  exact card_actor_one_of_abelian hodd ha

end MannPeriodic.Reduction

namespace MannPeriodic.Cycle
open Subgroup MannPeriodic.Reduction
universe u v
variable {ι : Type u} (C : Cycle.{u,v} ι)

theorem all_of_predecessor_step (P : ι → Prop) {i : ι} (hi : P i)
    (step : ∀ j, P j → P (C.prev j)) : ∀ j, P j := by
  intro j
  obtain ⟨n, rfl⟩ := C.orbit i j
  induction n with
  | zero => exact hi
  | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih

theorem all_of_successor_step (P : ι → Prop) {i : ι} (hi : P i)
    (step : ∀ j, P (C.prev j) → P j) : ∀ j, P j := by
  have descend (n : ℕ) (j : ι) (h : P (C.prev^[n] j)) : P j := by
    induction n generalizing j with
    | zero => exact h
    | succ n ih => exact step j (ih (C.prev j) h)
  intro j
  obtain ⟨n, hn⟩ := C.orbit j i
  exact descend n j (hn ▸ hi)

theorem all_nilpotent_of_one {i : ι} (hi : Group.IsNilpotent (C.Phase i)) :
    ∀ j, Group.IsNilpotent (C.Phase j) :=
  C.all_of_predecessor_step (fun k => Group.IsNilpotent (C.Phase k)) hi fun j hj => by
    letI : Group.IsNilpotent (C.Phase j) := hj
    exact nilpotent_of_nilpotent_actor (Group.nilpotent_of_mulEquiv (C.mark j))

private theorem all_nontrivial {i : ι} (hi : Nontrivial (C.Phase i)) :
    ∀ j, Nontrivial (C.Phase j) := by
  classical
  intro j
  by_contra h
  have hj := not_nontrivial_iff_subsingleton.mp h
  have hall := C.all_of_successor_step (fun k => Subsingleton (C.Phase k)) hj fun k hk => by
    letI : Subsingleton (C.Phase (C.prev k)) := hk
    exact ⟨fun x y => (C.mark k).injective (MulEquiv.ext fun _ => Subsingleton.elim _ _)⟩
  letI : Subsingleton (C.Phase i) := hall i
  exact false_of_nontrivial_of_subsingleton (C.Phase i)

theorem all_nonabelian_pgroups {p : ℕ} [Fact p.Prime] (hodd : 2 < p) {i : ι}
    (hi : IsPGroup p (C.Phase i)) (hni : Nontrivial (C.Phase i)) :
    ∀ j, IsPGroup p (C.Phase j) ∧ commutator (C.Phase j) ≠ ⊥ := by
  classical
  have hall := C.all_nontrivial hni
  have hn := C.all_nilpotent_of_one hi.isNilpotent
  have ha (j : ι) : Group.IsNilpotent (MulAut (C.Phase j)) := by
    obtain ⟨k, rfl⟩ := C.prev.surjective j
    letI := hn k
    exact Group.nilpotent_of_mulEquiv (C.mark k)
  have derived (j : ι) (hP : IsPGroup p (C.Phase j)) : commutator (C.Phase j) ≠ ⊥ := by
    intro hD
    letI : CommGroup (C.Phase j) := { C.group j with
      mul_comm := fun x y => commutatorElement_eq_one_iff_mul_comm.mp (show ⁅x, y⁆ ∈ (⊥ : Subgroup _) from
        hD ▸ (commutator_mem_commutator (mem_top x) (mem_top y))) }
    by_cases hcyc : IsCyclic (C.Phase j)
    · letI := hcyc
      letI : IsCyclic (MulAut (C.Phase (C.prev j))) := isCyclic_of_surjective (C.mark j) (C.mark j).surjective
      have one := card_one_of_cyclic_odd_actor hodd (hP.of_equiv (C.mark j))
      have card := (Nat.card_congr (C.mark j).toEquiv).trans one
      letI := hall j
      exact (Finite.one_lt_card (α := C.Phase j)).ne' card
    · exact nonnilpotent_actor_abelian hodd hP hcyc (ha j)
  have pgroup := C.all_of_successor_step (fun j => IsPGroup p (C.Phase j)) hi fun j hprev =>
    (pgroup_actor_of_nonabelian hprev (derived _ hprev) (ha _)).of_equiv (C.mark j).symm
  exact fun j => ⟨pgroup j, derived j (pgroup j)⟩

end MannPeriodic.Cycle

namespace MannPeriodic.TwoPhase
open Subgroup MannOdd PeriodicAutomorphismSequences.Elementary MannOdd.OuterQuotient
open MannPeriodic.Reduction
variable {G : Type*} [Group G]

private abbrev Bit := Multiplicative (ZMod 2)

private theorem bit_eq_of_one_iff (x y : Bit) (h : x = 1 ↔ y = 1) : x = y :=
  (by decide : ∀ x y : Bit, (x = 1 ↔ y = 1) → x = y) x y h

theorem fixes_binary_characters [Finite G] (hG : IsPGroup 2 G) (hlarge : 2 < Nat.card G)
    (a : MulAut G) (ha : ∀ s : MulAut G, s ^ 2 = 1 → s * a = a * s)
    (χ : G →* Multiplicative (ZMod 2)) (x : G) : χ (a x) = χ x := by
  classical
  have hn : χ.ker ≠ ⊥ := by
    intro hk
    have h := Nat.card_le_card_of_injective χ ((MonoidHom.ker_eq_bot_iff χ).mp hk)
    change Nat.card G ≤ Nat.card (ZMod 2) at h
    rw [Nat.card_zmod] at h
    omega
  obtain ⟨z, hzk, hzc, hzo⟩ := UniqueMaximum.exists_central_prime_order 2 hG χ.ker hn
  let L := zpowers z
  let j₀ : Bit ≃* L :=
    mulEquivOfPrimeCardEq (Nat.card_zmod 2) ((Nat.card_zpowers z).trans hzo)
  let j := L.subtype.comp j₀.toMonoidHom
  have hj : Function.Injective j := Subtype.val_injective.comp j₀.injective
  have hc (b : Bit) : j b ∈ center G := zpowers_le.mpr hzc (j₀ b).property
  have hk (b : Bit) : χ (j b) = 1 := zpowers_le.mpr hzk (j₀ b).property
  let s := CentralCharacters.shear j χ hc hk (MonoidHom.id Bit)
  have hs : s ^ 2 = 1 := CentralCharacters.shear_pow_eq_one j χ hc hk 2
    (fun b => ZModModule.char_nsmul_eq_zero 2 b.toAdd) (MonoidHom.id Bit)
  have fixed (y : G) : s y = y ↔ χ y = 1 := by
    change j (χ y) * y = y ↔ χ y = 1
    rw [mul_eq_right, ← j.map_one, hj.eq_iff]
  apply bit_eq_of_one_iff
  rw [← fixed, ← fixed]
  have hh : s (a x) = a (s x) := congrArg (fun k : MulAut G => k x) (ha s hs)
  rw [hh, a.injective.eq_iff]

theorem fixes_head [Finite G] (hG : IsPGroup 2 G) (hlarge : 2 < Nat.card G)
    (a : MulAut G) (ha : ∀ s : MulAut G, s ^ 2 = 1 → s * a = a * s) (x : G) :
    modPProjection 2 G (a x) = modPProjection 2 G x := by
  let f := modPProjection 2 G
  change Additive.ofMul (f (a x)) = Additive.ofMul (f x)
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp
  intro φ
  rw [map_sub, sub_eq_zero]
  let χ : G →* Bit := φ.toAddMonoidHom.toMultiplicative.comp f
  exact fixes_binary_characters hG hlarge a ha χ x

theorem card_actor_one_of_card_le_two [Finite G] (h : Nat.card G ≤ 2) :
    Nat.card (MulAut G) = 1 := by
  have hp : 0 < Nat.card G := Nat.card_pos
  have hd : Nat.card G = 1 ∨ Nat.card G = 2 := by omega
  haveI : IsCyclic G := isCyclic_of_card_dvd_prime (p := 2)
    (hd.elim (fun h => h ▸ one_dvd _) (fun h => h ▸ dvd_refl _))
  rw [IsCyclic.card_mulAut]
  rcases hd with h | h <;> rw [h] <;> decide

theorem actor_is_two_group [Finite G] (hG : IsPGroup 2 G)
    (hn : Group.IsNilpotent (MulAut G)) : IsPGroup 2 (MulAut G) := by
  classical
  by_cases hl : 2 < Nat.card G
  · have uniquePrime (q : ℕ) (hq : q.Prime) (hd : q ∣ Nat.card (MulAut G)) : q = 2 := by
      by_contra hne
      letI : Fact q.Prime := ⟨hq⟩
      obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' q hd
      have hA : IsPGroup q (zpowers a) := IsPGroup.of_card (n := 1)
        (by simpa using! (Nat.card_zpowers a).trans ha)
      have comm (s : MulAut G) (hs : s ^ 2 = 1) : s * a = a * s := by
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (show orderOf s ∣ 2 ^ 1 by simpa using! orderOf_dvd_of_pow_eq_one hs)
        have hS : IsPGroup 2 (zpowers s) := IsPGroup.of_card ((Nat.card_zpowers s).trans hk)
        have hc := prime_subgroups_centralize hn hne (zpowers a) (zpowers s) hA hS (mem_zpowers _)
        exact mem_centralizer_iff.mp hc s (mem_zpowers _)
      have h1 := eq_one_of_fixes_head (Ne.symm hne) hG a ha (fixes_head hG hl a comm)
      exact hq.ne_one (ha.symm.trans (by rw [h1, orderOf_one]))
    have hpos : Nat.card (MulAut G) ≠ 0 := Nat.card_pos.ne'
    apply IsPGroup.of_card (n := (Nat.card (MulAut G)).primeFactorsList.length)
    rw [← List.prod_replicate]
    have hh (q : ℕ) (h : q ∈ (Nat.card (MulAut G)).primeFactorsList) : q = 2 :=
      let h' := (Nat.mem_primeFactorsList hpos).mp h
      uniquePrime q h'.1 h'.2
    rw [← List.eq_replicate_of_mem hh, Nat.prod_primeFactorsList hpos]
  · exact IsPGroup.of_card (n := 0) (card_actor_one_of_card_le_two (Nat.le_of_not_gt hl))

theorem fixes_central_involutions [Finite G] (hG : IsPGroup 2 G) (hlarge : 2 < Nat.card G)
    (a : MulAut G) (ha : a ∈ center (MulAut G)) (z : G) (hz : z ∈ center G)
    (hz2 : z ^ 2 = 1) : a z = z := by
  classical
  by_cases hz1 : z = 1
  · simp [hz1]
  have horder : orderOf z = 2 := ((Nat.dvd_prime Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one hz2)).resolve_left (fun h => hz1 (orderOf_eq_one_iff.mp h))
  let L := zpowers z
  have hLcard : Nat.card L = 2 := (Nat.card_zpowers z).trans horder
  have hL : L ≠ ⊤ := by
    intro h
    rw [h, Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toEquiv] at hLcard
    omega
  obtain ⟨M, hM, hLM⟩ := (eq_top_or_exists_le_coatom L).resolve_left hL
  have hnormal : ∀ K : Subgroup G, IsCoatom K → K.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 3).mp hG.isNilpotent
  letI : M.Normal := hnormal M hM
  let q : (G ⧸ M) ≃* Bit := mulEquivOfPrimeCardEq (card_quotient_coatom hG M hM) (Nat.card_zmod 2)
  let χ := q.toMonoidHom.comp (QuotientGroup.mk' M)
  have hχ : Function.Surjective χ := q.surjective.comp (QuotientGroup.mk'_surjective M)
  let e : Bit ≃* L := mulEquivOfPrimeCardEq (Nat.card_zmod 2) hLcard
  let j := L.subtype.comp e.toMonoidHom
  have hc (b : Bit) : j b ∈ center G := zpowers_le.mpr hz (e b).property
  have hk (b : Bit) : χ (j b) = 1 := by
    change q ((QuotientGroup.mk' M) (j b)) = 1
    have zero : (QuotientGroup.mk' M) (j b) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hLM (e b).property)
    rw [zero, map_one]
  let s := CentralCharacters.shear j χ hc hk (MonoidHom.id Bit)
  have hzfix (x : G) : a (j (χ x)) = j (χ x) := by
    have hh := congrArg (fun k : MulAut G => k x) (mem_center_iff.mp ha s)
    change j (χ (a x)) * a x = a (j (χ x) * x) at hh
    rw [map_mul, fixes_binary_characters hG hlarge a (fun s _ => mem_center_iff.mp ha s)] at hh
    exact (mul_right_cancel hh).symm
  obtain ⟨b, hb⟩ := e.surjective ⟨z, mem_zpowers _⟩
  obtain ⟨x, hx⟩ := hχ b
  have hval : j (χ x) = z := by rw [hx]; exact congrArg Subtype.val hb
  exact hval ▸ hzfix x

theorem pow_eq_one_of_displacement [Finite G] (hG : IsPGroup 2 G)
    (hlarge : 2 < Nat.card G) (k : ℕ) (a : MulAut G) (ha : a ∈ center (MulAut G))
    (hd : ∀ x : G, (a x * x⁻¹) ^ (2 ^ k) = 1) : a ^ (2 ^ k) = 1 := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero, pow_one]
    apply MulEquiv.ext
    intro x
    exact mul_inv_eq_one.mp (by simpa using! hd x)
  | succ k ih =>
    have hcent (x : G) : a x * x⁻¹ ∈ center G := (mem_centralizer_inner_iff a).mp
      (Subgroup.mem_centralizer_iff.mpr (fun b _ => mem_center_iff.mp ha b)) x
    have down (x : G) : ((a ^ 2) x * x⁻¹) ^ (2 ^ k) = 1 := by
      let d := a x * x⁻¹
      have hd2 : (d ^ (2 ^ k)) ^ 2 = 1 := by rw [← pow_mul, ← pow_succ]; exact hd x
      have hfix := fixes_central_involutions hG hlarge a ha (d ^ (2 ^ k))
        ((center G).pow_mem (hcent x) _) hd2
      have hprod : (a ^ 2) x * x⁻¹ = a d * d := by
        change a (a x) * x⁻¹ = a (a x * x⁻¹) * (a x * x⁻¹)
        rw [map_mul, map_inv]
        group
      rw [hprod, (show Commute (a d) d from mem_center_iff.mp (hcent x) (a d)).mul_pow,
        ← map_pow, hfix, ← sq]
      exact hd2
    rw [pow_succ', pow_mul]
    exact ih (a ^ 2) ((center _).pow_mem ha 2) down

def CenterBound (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∀ z ∈ center G, z ^ (2 ^ k) = 1

theorem centerBound_actor [Finite G] (hG : IsPGroup 2 G) (hlarge : 2 < Nat.card G)
    {k : ℕ} (h : CenterBound G k) : CenterBound (MulAut G) k := by
  intro a ha
  apply pow_eq_one_of_displacement hG hlarge k a ha
  intro x
  apply h
  exact (mem_centralizer_inner_iff a).mp
    (Subgroup.mem_centralizer_iff.mpr (fun b _ => mem_center_iff.mp ha b)) x

theorem centerBound_abelian_actor {A : Type*} [CommGroup A] [Finite A]
    (hA : IsPGroup 2 A) (hlarge : 2 < Nat.card A) {k : ℕ}
    (h : CenterBound A (k+1)) : CenterBound (MulAut A) k := by
  intro a ha
  apply pow_eq_one_of_displacement hA hlarge k a ha
  intro x
  have hh : modPProjection 2 A (a x * x⁻¹) = 1 := by
    rw [map_mul, map_inv, fixes_head hA hlarge a (fun s _ => mem_center_iff.mp ha s),
      mul_inv_cancel]
  have hk : Group.Abelianization.of (a x * x⁻¹) ∈
      (powMonoidHom 2 : Group.Abelianization A →* Group.Abelianization A).range :=
    (QuotientGroup.eq_one_iff _).mp hh
  obtain ⟨v, hv⟩ := hk
  obtain ⟨w, rfl⟩ := (Group.Abelianization.equivOfComm (H := A)).surjective v
  have hw : w ^ 2 = a x * x⁻¹ := by
    apply (Group.Abelianization.equivOfComm (H := A)).injective
    rw [map_pow]
    exact hv
  rw [← hw, ← pow_mul, ← pow_succ']
  exact h w (mem_center_iff.mpr fun b => mul_comm b w)

theorem centerBound_of_equiv {H : Type*} [Group H] (e : G ≃* H) {k : ℕ}
    (h : CenterBound G k) : CenterBound H k := by
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : x ∈ center G := mem_center_iff.mpr fun b => e.injective (by
    rw [map_mul, map_mul, mem_center_iff.mp hy (e b)])
  rw [← map_pow, h x hx, map_one]

end MannPeriodic.TwoPhase
namespace MannPeriodic.Cycle
universe u v
variable {ι : Type u} (C : Cycle.{u,v} ι)

theorem all_two_groups {i : ι} (h : IsPGroup 2 (C.Phase i)) :
    ∀ j, IsPGroup 2 (C.Phase j) := by
  have hn := C.all_nilpotent_of_one h.isNilpotent
  exact C.all_of_successor_step _ h fun j hprev => by
    letI := hn j
    exact (TwoPhase.actor_is_two_group hprev (Group.nilpotent_of_mulEquiv (C.mark j))).of_equiv
      (C.mark j).symm

theorem all_card_gt_two {i : ι} (hi : Nontrivial (C.Phase i)) : ∀ j, 2 < Nat.card (C.Phase j) := by
  classical
  intro j
  by_contra h
  obtain ⟨l, hl⟩ := C.prev.surjective j
  have hone : Nat.card (C.Phase l) = 1 := by
    rw [Nat.card_congr (C.mark l).toEquiv, hl]
    exact TwoPhase.card_actor_one_of_card_le_two (Nat.le_of_not_gt h)
  have hs := (Nat.card_eq_one_iff_unique.mp hone).1
  have hprop := C.all_of_successor_step (fun k => Subsingleton (C.Phase k)) hs fun k hk => by
    letI : Subsingleton (C.Phase (C.prev k)) := hk
    exact ⟨fun x y => (C.mark k).injective (MulEquiv.ext fun _ => Subsingleton.elim _ _)⟩
  letI : Subsingleton (C.Phase i) := hprop i
  exact false_of_nontrivial_of_subsingleton (C.Phase i)

theorem all_nonabelian_two_groups {i : ι} (hi : IsPGroup 2 (C.Phase i))
    (hni : Nontrivial (C.Phase i)) :
    ∀ j, IsPGroup 2 (C.Phase j) ∧ commutator (C.Phase j) ≠ ⊥ := by
  have hp := C.all_two_groups hi
  have hl := C.all_card_gt_two hni
  have step (n : ℕ) (j : ι) (h : TwoPhase.CenterBound (C.Phase (C.prev j)) n) :
      TwoPhase.CenterBound (C.Phase j) n :=
    TwoPhase.centerBound_of_equiv (C.mark j).symm
      (TwoPhase.centerBound_actor (hp _) (hl _) h)
  intro j
  refine ⟨hp j, ?_⟩
  intro hD
  letI : CommGroup (C.Phase j) := { C.group j with
    mul_comm := fun x y => commutatorElement_eq_one_iff_mul_comm.mp
      (show ⁅x,y⁆ ∈ (⊥ : Subgroup _) from hD ▸
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))) }
  obtain ⟨l, hlj⟩ := C.prev.surjective j
  have drop (n : ℕ) (h : TwoPhase.CenterBound (C.Phase j) (n+1)) :
      TwoPhase.CenterBound (C.Phase j) n := by
    have hA := TwoPhase.centerBound_abelian_actor (hp j) (hl j) h
    have hAl : TwoPhase.CenterBound (MulAut (C.Phase (C.prev l))) n := hlj ▸ hA
    have hl' := TwoPhase.centerBound_of_equiv (C.mark l).symm hAl
    exact C.all_of_successor_step (fun k => TwoPhase.CenterBound (C.Phase k) n) hl' (step n) j
  have impossible (n : ℕ) : ¬ TwoPhase.CenterBound (C.Phase j) n := by
    induction n with
    | zero =>
      intro hb
      letI : Subsingleton (C.Phase j) := subsingleton_of_forall_eq 1 fun x => by
        simpa using! hb x (Subgroup.mem_center_iff.mpr fun b => mul_comm b x)
      have hcard : Nat.card (C.Phase j) = 1 := Nat.card_unique
      exact (by have := hl j; omega)
    | succ n ih => exact fun h => ih (drop n h)
  obtain ⟨n, hn⟩ := (hp j).exists_card_eq
  exact impossible n (fun z _ => hn ▸ (pow_card_eq_one' (x := z)))

end MannPeriodic.Cycle

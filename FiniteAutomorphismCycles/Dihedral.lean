import FiniteAutomorphismCycles.D4
import FiniteAutomorphismCycles.ScalarExclusion

/-! Isolate the dihedral factor and compare the central orders in successive phases. -/

open scoped IsMulCommutative

namespace MannPeriodic.DihedralEnd
open Subgroup

private theorem involution_line {G : Type*} [Group G] [Finite G] {x y : G}
    (hx : orderOf x = 2) (hy : y ∈ zpowers x) : y = 1 ∨ y = x := by
  classical
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hy)
  have hk' : k < 2 := hx ▸ Finset.mem_range.mp hk
  interval_cases k <;> simp

theorem involution_core_eq_bot {G : Type*} [Group G] [Finite G] {x : G}
    (hx : orderOf x = 2) (hn : x ∉ center G) : (zpowers x).normalCore = ⊥ := by
  apply eq_bot_iff.mpr
  intro y hy
  rcases involution_line hx ((zpowers x).normalCore_le hy) with h | rfl
  · exact h
  · exfalso
    apply hn
    apply mem_center_iff.mpr
    intro g
    have hcon : g * y * g⁻¹ ∈ (zpowers y).normalCore :=
      (zpowers y).normalCore_normal.conj_mem y hy g
    rcases involution_line hx ((zpowers y).normalCore_le hcon) with h | h
    · have hgy : g * y = 1 * g := mul_inv_eq_iff_eq_mul.mp h
      have hy1 : y = 1 := mul_left_cancel (show g * y = g * 1 by simpa using! hgy)
      simp [hy1]
    · exact mul_inv_eq_iff_eq_mul.mp h

private def permTransport {α β : Type*} (e : α ≃ β) :
    Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun a b => Equiv.Perm.ext fun z => by simp }

private theorem sylow_model_of_eight {G : Type*} [Group G] [Finite G]
    (hg : Nat.card G = 8) {x : G} (hx : orderOf x = 2) (hn : x ∉ center G) :
    ∃ S : Sylow 2 (Equiv.Perm (Fin 4)), Nonempty (G ≃* S) := by
  classical
  let L := zpowers x
  let f := MulAction.toPermHom G (G ⧸ L)
  have hf : Function.Injective f := f.ker_eq_bot_iff.mp (by
    rw [← L.normalCore_eq_ker]
    exact involution_core_eq_bot hx hn)
  have hcard : Nat.card L = 2 := (Nat.card_zpowers x).trans hx
  have hij := L.index_mul_card
  rw [L.index_eq_card, hcard, hg] at hij
  letI := Fintype.ofFinite (G ⧸ L)
  let e : (G ⧸ L) ≃ Fin 4 := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    omega)
  let j := (permTransport e).toMonoidHom.comp f
  let b : G ≃* j.range := MonoidHom.ofInjective (f := j) ((permTransport e).injective.comp hf : Function.Injective j)
  have hr : Nat.card j.range = 8 := (Nat.card_congr b.toEquiv).symm.trans hg
  have hs : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hi := j.range.index_mul_card
  rw [hr, hs] at hi
  have hindex : j.range.index = 3 := by omega
  have h2 : IsPGroup 2 j.range := IsPGroup.of_card (n := 3) hr
  let S := h2.toSylow (by rw [hindex]; decide)
  exact ⟨S, ⟨b⟩⟩

theorem dihedral_of_eight_of_noncentral_involution {G : Type*} [Group G] [Finite G]
    (hg : Nat.card G = 8) {x : G} (hx : orderOf x = 2) (hn : x ∉ center G) :
    Nonempty (G ≃* DihedralGroup 4) := by
  obtain ⟨S, ⟨e⟩⟩ := sylow_model_of_eight hg hx hn
  let s : DihedralGroup 4 := DihedralGroup.sr 0
  have hnc : s ∉ center (DihedralGroup 4) := by
    intro h
    have hcomm := mem_center_iff.mp h (DihedralGroup.r 1)
    exact (by decide : DihedralGroup.r 1 * s ≠ s * DihedralGroup.r 1) hcomm
  obtain ⟨T, ⟨j⟩⟩ := sylow_model_of_eight (show Nat.card (DihedralGroup 4) = 8 from DihedralGroup.nat_card)
    (DihedralGroup.orderOf_sr (0 : ZMod 4)) hnc
  exact ⟨(e.trans (S.equiv T)).trans j.symm⟩

end MannPeriodic.DihedralEnd
namespace MannPeriodic.Cycle
open Subgroup

theorem dihedral_of_eight_of_survival {ι : Type*} [Finite ι] (C : Cycle ι) (i : ι)
    (hc : Nat.card (C.Phase i) = 8) (hs : C.stablePhase i ≠ ⊥) :
    Nonempty (C.Phase i ≃* DihedralGroup 4) := by
  have hP : IsPGroup 2 (C.Phase i) := IsPGroup.of_card (n := 3) hc
  letI : Nontrivial (C.stablePhase i) := ((C.stablePhase i).nontrivial_iff_ne_bot).mpr hs
  obtain ⟨s, horder⟩ := exists_prime_orderOf_dvd_card' 2
    (((hP.to_subgroup (C.stablePhase i)).card_eq_or_dvd).resolve_left (Finite.one_lt_card (α := C.stablePhase i)).ne')
  apply DihedralEnd.dihedral_of_eight_of_noncentral_involution hc ((Subgroup.orderOf_coe s).trans horder)
  intro hcenter
  obtain ⟨r, hr, hz⟩ := C.exists_stablePhase_retract i
  have h1 : s = 1 := (hr s).symm.trans (hz ⟨s.val,hcenter⟩)
  simp [h1] at horder

end MannPeriodic.Cycle

namespace MannPeriodic.TwoDihedralFactor
open Subgroup MannOdd MannOdd.RelativeCocycles MannOdd.Transport
variable {P : Type} [Group P] [Finite P]

private theorem inv_self_of_square {A : Type*} [Group A] {x : A} (h : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right ((pow_two x).symm.trans h)

theorem dihedral_of_central_rotation_square {x y : P} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hgen : closure ({x,y} : Set P) = ⊤) (hxy : ¬ Commute x y)
    (hz : Commute x ((x*y)^2)) : Nat.card P = 8 ∧ Nonempty (P ≃* DihedralGroup 4) := by
  let r := x*y
  have hx2 : x*x = 1 := (pow_two x).symm.trans hx
  have hx1 := inv_self_of_square hx
  have hy1 := inv_self_of_square hy
  have rinv : MulAut.conj x r = r⁻¹ := by
    change x * (x * y) * x⁻¹ = (x*y)⁻¹
    rw [← mul_assoc x x y, hx2, one_mul, mul_inv_rev, hx1, hy1]
  have hflip : (r^2)⁻¹ = r^2 := by
    calc
      (r^2)⁻¹ = (MulAut.conj x) (r^2) := by rw [map_pow, rinv, inv_pow]
      _ = r^2 := mul_inv_eq_iff_eq_mul.mpr hz.eq
  have r4 : r^4 = 1 := by
    calc r^4 = r^2 * r^2 := by rw [← pow_add]
         _ = r^2 * (r^2)⁻¹ := congrArg (r^2 * ·) hflip.symm
         _ = 1 := mul_inv_cancel _
  have rn : r^2 ≠ 1 := by
    intro he
    have hinv := inv_self_of_square he
    change (x*y)⁻¹ = x*y at hinv
    rw [mul_inv_rev, hy1, hx1] at hinv
    exact hxy hinv.symm
  have ro : orderOf r = 4 := by
    have hd : orderOf r ∣ 2^2 := orderOf_dvd_of_pow_eq_one r4
    obtain ⟨n,hn,ho⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    interval_cases n
    · exact False.elim (rn ((orderOf_dvd_iff_pow_eq_one).mp (by rw [ho]; decide)))
    · exact False.elim (rn ((orderOf_dvd_iff_pow_eq_one).mp (by rw [ho]; decide)))
    · exact ho
  let R := zpowers r
  have hxR : x ∉ R := by
    rintro ⟨a, ha⟩
    have hxr : Commute x r := ha ▸ (Commute.refl r).zpow_left a
    have he : y = x⁻¹ * r := by simp [r]
    exact hxy (he ▸ (Commute.refl x).inv_right.mul_right hxr)
  let f : R ⊕ R → P := Sum.elim Subtype.val (fun z => z.val * x)
  have hs : Function.Surjective f := by
    intro t
    rcases TwoInvolutions.rotation_cosets hx hy hgen t with h | h
    · exact ⟨Sum.inl ⟨t,h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨t*x,h⟩, show t*x*x = t by rw [mul_assoc,hx2,mul_one]⟩
  have cross (a b : R) : a.val ≠ b.val * x := by
    intro he
    apply hxR
    simpa only [he, inv_mul_cancel_left] using! R.mul_mem (R.inv_mem b.property) a.property
  have hi : Function.Injective f := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (cross a b h)
    · exact False.elim (cross b a h.symm)
    · exact congrArg Sum.inr (Subtype.ext (mul_right_cancel h))
  have hc : Nat.card P = 8 := by
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩), Nat.card_sum,
      show Nat.card R = 4 from (Nat.card_zpowers r).trans ro]
  refine ⟨hc, DihedralEnd.dihedral_of_eight_of_noncentral_involution hc (x := x)
    (orderOf_eq_prime hx (fun he => hxy (he ▸ Commute.one_left _))) ?_⟩
  exact fun hm => hxy ((mem_center_iff.mp hm y).symm)

theorem noncommuting_normalized_axes [Nontrivial P] (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (T T' : Subgroup P) (hT : T ∈ MaximumElementaryAt 2 P) (hT' : T' ∈ MaximumElementaryAt 2 P)
    (hB : elementaryCenter (frattini P) 2 ≤ T) (hB' : elementaryCenter (frattini P) 2 ≤ T')
    (hn : T.map (QuotientGroup.mk' (frattini P)) ≠ ⊥)
    (hn' : T'.map (QuotientGroup.mk' (frattini P)) ≠ ⊥)
    (hne : T.map (QuotientGroup.mk' (frattini P)) ≠ T'.map (QuotientGroup.mk' (frattini P))) :
    IsCyclic (Subgroup.center P) ∧ ∃ (π : P →* Multiplicative (ZMod 2 × ZMod 2)) (x y : P),
      Function.Surjective π ∧ frattini P ≤ π.ker ∧ x ^ 2 = 1 ∧ y ^ 2 = 1 ∧
      π x = Multiplicative.ofAdd (1,0) ∧ π y = Multiplicative.ofAdd (0,1) ∧ ¬ Commute x y ∧
      (∀ t ∈ π.ker, Commute x t ∧ Commute y t) ∧
      Subgroup.closure (insert x (insert y (π.ker : Set P))) = ⊤ := by
  let k := ZMod 2
  obtain ⟨hZ,π,x,y,hs,hΦ,hx,hy,px,py,hc,hgen⟩ :=
    LineUniqueness.normalized_fixed_axes_with_cyclic_center hP hSoc cap T T' hT hT' hB hB' hn hn' hne
  have hcomm : ¬ Commute x y := by
    intro he
    have hh : ∀ g : P, Commute g x := by
      intro g
      have hAll : (⊤ : Subgroup P) ≤ centralizer ({x} : Set P) := by
        rw [← hgen, closure_le]
        rintro t (rfl|rfl|ht)
        · exact mem_centralizer_iff.mpr (by intro a ha; rw [Set.mem_singleton_iff.mp ha])
        · exact mem_centralizer_iff.mpr (by intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact he)
        · exact mem_centralizer_iff.mpr (by intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact (hc t ht).1)
      exact (mem_centralizer_iff.mp (hAll (mem_top g)) x (Set.mem_singleton _)).symm
    have hu : x ∈ elementaryCenter (⊤ : Subgroup P) 2 := ⟨mem_top _,fun g _ => (hh g).symm, hx⟩
    have heq : π x = 1 := hΦ (hSoc hu)
    have bad : Multiplicative.ofAdd ((1 : k),(0 : k)) = 1 := px.symm.trans heq
    exact (by decide : (Multiplicative.ofAdd ((1 : ZMod 2),(0 : ZMod 2))) ≠ 1) bad
  exact ⟨hZ,π,x,y,hs,hΦ,hx,hy,px,py,hcomm,hc,hgen⟩

theorem central_dihedral_phase_data [Nontrivial P] (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (T T' : Subgroup P) (hT : T ∈ MaximumElementaryAt 2 P) (hT' : T' ∈ MaximumElementaryAt 2 P)
    (hB : elementaryCenter (frattini P) 2 ≤ T) (hB' : elementaryCenter (frattini P) 2 ≤ T')
    (hn : T.map (QuotientGroup.mk' (frattini P)) ≠ ⊥)
    (hn' : T'.map (QuotientGroup.mk' (frattini P)) ≠ ⊥)
    (hne : T.map (QuotientGroup.mk' (frattini P)) ≠ T'.map (QuotientGroup.mk' (frattini P))) :
    IsCyclic (Subgroup.center P) ∧ ∃ D K : Subgroup P, K.Normal ∧ Nonempty (D ≃* DihedralGroup 4) ∧
      D ≤ centralizer (K : Set P) ∧ D ⊔ K = ⊤ ∧ Nat.card ↥(D ⊓ K) = 2 ∧
      maximumOrder 2 P = 2 * maximumOrder 2 K := by
  obtain ⟨hZ,π,x,y,hs,_,hx,hy,px,py,hcomm,hc,hgen⟩ := noncommuting_normalized_axes
    hP hSoc cap T T' hT hT' hB hB' hn hn' hne
  let D := closure ({x,y} : Set P)
  let K := π.ker
  have hxc : x ∈ D := Subgroup.subset_closure (Set.mem_insert _ _)
  have hyc : y ∈ D := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have xbox : x ∈ centralizer (K : Set P) :=
    mem_centralizer_iff.mpr (fun t ht => (hc t ht).1.symm)
  have ybox : y ∈ centralizer (K : Set P) :=
    mem_centralizer_iff.mpr (fun t ht => (hc t ht).2.symm)
  have hdk : D ≤ centralizer (K : Set P) := by
    apply (closure_le _).mpr
    rintro a (rfl|ha)
    · exact xbox
    · exact (Set.mem_singleton_iff.mp ha) ▸ ybox
  have hg : D ⊔ K = ⊤ := by
    apply top_unique
    rw [← hgen, closure_le]
    rintro t (rfl|rfl|ht)
    · exact Subgroup.mem_sup_left hxc
    · exact Subgroup.mem_sup_left hyc
    · exact Subgroup.mem_sup_right ht
  let X : D := ⟨x,hxc⟩
  let Y : D := ⟨y,hyc⟩
  have localGen : closure ({X,Y} : Set D) = ⊤ := by
    have es : ({X,Y} : Set D) = D.subtype ⁻¹' ({x,y} : Set P) := by
      ext a
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage]
      exact or_congr Subtype.ext_iff Subtype.ext_iff
    exact es ▸ closure_preimage_eq_top ({x,y} : Set P)
  have squareK : (x*y)^2 ∈ K := by
    change π ((x*y)^2) = 1
    rw [map_pow,map_mul,px,py]
    decide
  have qx : X^2 = 1 := Subtype.ext hx
  have qy : Y^2 = 1 := Subtype.ext hy
  have ncomm : ¬ Commute X Y := fun h => hcomm (h.map D.subtype)
  obtain ⟨cD,iso⟩ := dihedral_of_central_rotation_square qx qy localGen ncomm
    (show Commute X ((X*Y)^2) from Subtype.ext (hc _ squareK).1.eq)
  let η := QuotientGroup.mk' K
  have him : D.map η = ⊤ := by
    have big := congrArg (fun H : Subgroup P => H.map η) hg
    change (D ⊔ K).map η = (⊤ : Subgroup P).map η at big
    rw [Subgroup.map_sup, Subgroup.map_top_of_surjective η (QuotientGroup.mk'_surjective K),
      (Subgroup.map_eq_bot_iff K).mpr (show K ≤ η.ker from (QuotientGroup.ker_mk' K).symm.le),
      sup_bot_eq] at big
    exact big
  have hquot : Nat.card (P ⧸ K) = 4 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hs).toEquiv]
    change Nat.card (ZMod 2 × ZMod 2) = 4
    rw [Nat.card_prod,Nat.card_zmod]
  have dims := RelativeRestriction.card_quotient_image_mul_inf K D
  change Nat.card (D.map η) * Nat.card ↥(D ⊓ K) = Nat.card D at dims
  rw [him, Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup (P ⧸ K)) ≃* _).toEquiv,
    hquot,cD] at dims
  have rank := DirectFactors.central_dihedral_maximumOrder π
    (show Nat.card (ZMod 2 × ZMod 2) = 4 by rw [Nat.card_prod,Nat.card_zmod]) x y hx
    (by rw [px]; decide) (fun t ht => (hc t ht).1) hcomm
  exact ⟨hZ,D,K,inferInstance,iso,hdk,hg,by omega,rank⟩

end MannPeriodic.TwoDihedralFactor

namespace MannPeriodic.TwoCyclicCenterRank
open Subgroup Module groupCohomology MannOdd MannOdd.Transport MannOdd.RelativeCocycles
open MannOdd.StrictTransport MannPeriodic.Residual
variable {P : Type} [Group P] [Finite P]

theorem socle_card_two (hP : IsPGroup 2 P) (hn : commutator P ≠ ⊥) [IsCyclic (center P)] :
    Nat.card (U 2 P) = 2 := by
  let U' := U 2 P
  have hle : U' ≤ center P := fun z hz => mem_center_iff.mpr fun x => (hz.2.1 x (mem_top x)).symm
  letI : IsCyclic U' := isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := U')
  have h2 : x^2 = 1 := Subtype.ext x.property.2.2
  have hu := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one h2)
  obtain ⟨z,_,hz,ho⟩ := UniqueMaximum.exists_central_prime_order 2 hP (commutator P) hn
  have zm : z ∈ U' := ⟨mem_top _,fun g _ => (mem_center_iff.mp hz g).symm, ho ▸ pow_orderOf_eq_one z⟩
  have zleast : 2 ≤ Nat.card U' := ((Nat.card_zpowers z).trans ho).symm.le.trans
    (card_le_of_le (zpowers_le.mpr zm))
  change Nat.card U' = 2
  omega

omit [Finite P] in

theorem fixes_socle_of_card_two (hu : Nat.card (U 2 P) = 2) (a : MulAut P)
    (z : P) (hz : z ∈ U 2 P) : a z = z := by
  by_cases h1 : z = 1
  · rw [h1,map_one]
  have ha : a z ∈ U 2 P := by
    refine ⟨mem_top _, fun y _ => ?_, ?_⟩
    · obtain ⟨g,rfl⟩ := a.surjective y
      exact (hz.2.1 g (mem_top g)).map a
    · rw [← map_pow, hz.2.2, map_one]
  have h1' : (⟨z,hz⟩ : U 2 P) ≠ 1 := fun h => h1 (congrArg Subtype.val h)
  have h1'' : (⟨a z,ha⟩ : U 2 P) ≠ 1 := fun h => h1 (a.injective ((congrArg Subtype.val h).trans a.map_one.symm))
  obtain ⟨_,_,huniq⟩ := (Nat.card_eq_two_iff' (1 : U 2 P)).mp hu
  exact congrArg Subtype.val ((huniq _ h1'').trans (huniq _ h1').symm)

theorem socle_le_frattini_of_card_two (hP : IsPGroup 2 P) (hn : commutator P ≠ ⊥)
    (hu : Nat.card (U 2 P) = 2) : U 2 P ≤ frattini P := by
  obtain ⟨z,hz,hc,ho⟩ := UniqueMaximum.exists_central_prime_order 2 hP (commutator P) hn
  have hU : z ∈ U 2 P := ⟨mem_top _,fun g _ => (mem_center_iff.mp hc g).symm, ho ▸ pow_orderOf_eq_one z⟩
  have eq := eq_of_le_of_card_ge (zpowers_le.mpr hU) (by rw [hu,Nat.card_zpowers,ho])
  rw [← eq, zpowers_le, frattini_eq_modP_ker hP]
  exact Group.Abelianization.commutator_le_ker (PeriodicAutomorphismSequences.Elementary.modPProjection 2 P) hz

theorem rank_of_socle_card_two (hP : IsPGroup 2 P) (hn : commutator P ≠ ⊥)
    (hU : Nat.card (U 2 P) = 2) : maximumOrder 2 P ≤ maximumOrder 2 (MulAut P) := by
  classical
  by_contra! bad
  have cap : RankCap 2 P := rankCap_iff.mpr bad.le
  have hSoc := socle_le_frattini_of_card_two hP hn hU
  have inside (E : Subgroup P) (hE : E ∈ MaximumElementaryAt 2 P) : E ≤ frattini P := by
    by_contra hout
    obtain ⟨D,_,he,hsize⟩ := TwoRankGeometry.outside_maximum_rank_witness hP hSoc E hE hout
    exact (not_le_of_gt bad) ((maximumOrder_eq hE).le.trans (hsize.trans (elementary_card_le he)))
  have hJ : J 2 P ≤ frattini P := sSup_le inside
  let M := Thompson.thompsonRep 2 P
  have hu := (card_relative_invariants_eq_card_elementaryCenter (J 2 P) 2
    Thompson.centralRoots_le_thompson).trans hU
  have hd : finrank (ZMod 2) M.ρ.invariants = 1 := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    have hm := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := M.ρ.invariants)
    rw [Nat.card_zmod] at hm
    exact hm.symm.trans (hu.trans (pow_one _).symm)
  have hzero : finrank (ZMod 2) (H1 M) = 0 := by
    by_contra! h
    obtain ⟨E,hE,K,hK,hc⟩ := EqualCohomology.thompson_rank_witness (by
      change finrank (ZMod 2) M.ρ.invariants ≤ finrank (ZMod 2) (H1 M); omega)
    exact (not_le_of_gt bad) ((maximumOrder_eq hE).le.trans (hc.trans (elementary_card_le hK)))
  have ncyc : ¬ IsCyclic (P ⧸ J 2 P) := by
    intro h
    letI := Thompson.cyclic_of_frattini_quotient _ hJ h
    letI := IsCyclic.commGroup (α := P)
    exact hn (commutator_eq_bot_iff_le_centralizer.mpr fun x _ =>
      mem_centralizer_iff.mpr fun y _ => mul_comm y x)
  obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := P) 2
  by_cases many : ¬ Subsingleton (MaximumElementaryAt 2 P)
  · obtain ⟨A⟩ := MannTwo.RegularTransfer.exists_actor hP cap many ncyc hU hzero
    obtain ⟨hmax,heq⟩ := MannTwo.RegularTransfer.maximum_product hP cap ncyc hU hzero A E hE
    exact (not_le_of_gt bad) ((maximumOrder_eq hE).le.trans (heq.ge.trans (maximumOrder_eq hmax).ge))
  · haveI : Subsingleton (MaximumElementaryAt 2 P) := Classical.not_not.mp many
    have jE : J 2 P = E := by
      apply le_antisymm _ (Thompson.maximum_le hE)
      exact sSup_le fun F hF => (congrArg Subtype.val (Subsingleton.elim (⟨F,hF⟩ : MaximumElementaryAt 2 P) ⟨E,hE⟩)).le
    have nonzero : J 2 P ≠ ⊥ := by
      have hh := card_le_of_le (Thompson.centralRoots_le_thompson (p := 2) (G := P))
      change Nat.card (U 2 P) ≤ Nat.card (J 2 P) at hh
      intro hz
      rw [hU,hz,Nat.card_unique] at hh
      omega
    have hp := FrattiniCofree.positive_H1 hP (J 2 P) (jE ▸ hE.1) hJ nonzero
    exact (Nat.ne_of_gt hp) hzero

end MannPeriodic.TwoCyclicCenterRank

/-! ## Binary cycles

Elementary subgroups, their actions, and the dihedral exception. -/

namespace MannPeriodic.TwoDihedralFactor
open Subgroup MannOdd MannOdd.RelativeCocycles MannOdd.Transport MannOdd.OuterQuotient

theorem cyclic_socle_fixing_witness {H : Type*} [Group H] [Finite H] [IsCyclic H]
    (hh : 2 < Nat.card H) : ∃ B : Subgroup (MulAut H), IsElementaryAt 2 B ∧
      maximumOrder 2 H ≤ Nat.card B ∧
      ∀ a ∈ B, ∀ z ∈ elementaryCenter (⊤ : Subgroup H) 2, a z = z := by
  letI := IsCyclic.commGroup (α := H)
  let t : MulAut H := MulEquiv.inv H
  have ht : t ^ 2 = 1 := by
    apply MulEquiv.ext
    intro g
    exact inv_inv g
  have hn : t ≠ 1 := by
    intro eq
    obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    have hi : x⁻¹ = x := DFunLike.congr_fun eq x
    have hx2 : x ^ 2 = 1 := (pow_two x).trans ((congrArg (· * x) hi.symm).trans (inv_mul_cancel x))
    have hd := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one hx2)
    omega
  let B := zpowers t
  have cB : Nat.card B = 2 := (Nat.card_zpowers t).trans (orderOf_eq_prime ht hn)
  refine ⟨B, ⟨?_,?_⟩, ?_, ?_⟩
  · intro a ha
    let b : B := ⟨a,ha⟩
    exact congrArg Subtype.val (show b ^ 2 = 1 from cB ▸ (pow_card_eq_one' (x := b)))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (((Commute.refl t).zpow_left i).zpow_right j).eq
  · obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := H) 2
    obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := E)
    have h2 : x^2 = 1 := Subtype.ext (hE.1.1 x x.property)
    rw [maximumOrder_eq hE, cB, ← hx]
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h2)
  · intro a ha z hz
    have htz : t z = z := inv_eq_of_mul_eq_one_right ((pow_two z).symm.trans hz.2.2)
    have hs : B ≤ MulAction.stabilizer (MulAut H) z := zpowers_le.mpr htz
    exact hs ha

theorem dihedral_actor_order {P : Type*} [Group P] [Finite P] (D K : Subgroup P)
    (j : D ≃* DihedralGroup 4) (hc : D ≤ centralizer (K : Set P)) (hg : D ⊔ K = ⊤)
    (hi : Nat.card ↥(D ⊓ K) = 2) (B : Subgroup (MulAut K)) (he : IsElementaryAt 2 B)
    (hf : ∀ b ∈ B, ∀ z ∈ elementaryCenter (⊤ : Subgroup K) 2, b z = z) :
    4 * Nat.card B ≤ maximumOrder 2 (MulAut P) := by
  let A := innerAut D
  have eA : IsElementaryAt 2 A := by
    rw [show A = (innerAut MannTwo.D4.G).map (MulAut.congr j.symm).toMonoidHom from
      (map_innerAut j.symm).symm]
    exact elementary_map _ MannTwo.D4.inners_elementary
  have cA : Nat.card A = 4 := by
    have hh := Nat.card_congr ((MulAut.congr j.symm).subgroupMap (innerAut MannTwo.D4.G)).toEquiv
    change Nat.card (innerAut MannTwo.D4.G) = Nat.card ((innerAut MannTwo.D4.G).map
      (MulAut.congr j.symm).toMonoidHom) at hh
    rw [map_innerAut] at hh
    exact hh.symm.trans MannTwo.D4.card_inners
  rw [← cA]
  apply CentralProductActors.actor_order D K hc hg A B eA he
  · rintro ⟨a,⟨x,rfl⟩⟩ d hd
    apply Subtype.ext
    change x.val * d.val * x.val⁻¹ = d.val
    exact mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp (hc x.property) d hd).symm
  · intro b k hk
    apply hf b b.property k
    let t : ↥(D ⊓ K) := ⟨k.val,hk,k.property⟩
    exact ⟨mem_top _, fun y _ => Subtype.ext (mem_centralizer_iff.mp (hc hk) y y.property).symm,
      Subtype.ext (congrArg (fun a : ↥(D ⊓ K) => a.val)
        (show t^2 = 1 from hi ▸ (pow_card_eq_one' (x := t))))⟩

theorem complement_center_cyclic {P : Type*} [Group P] [IsCyclic (center P)]
    (D K : Subgroup P) (hc : D ≤ centralizer (K : Set P)) (hg : D ⊔ K = ⊤) :
    IsCyclic (center K) := by
  let f := K.subtype.comp (center K).subtype
  have hcent (k : center K) : f k ∈ center P := by
    apply mem_center_iff.mpr
    intro x
    have htop : (⊤ : Subgroup P) ≤ centralizer ({f k} : Set P) := by
      rw [← hg,sup_le_iff]
      constructor
      · intro d hd
        exact mem_centralizer_iff.mpr fun y hy => (Set.mem_singleton_iff.mp hy) ▸
          mem_centralizer_iff.mp (hc hd) (f k) k.val.property
      · intro w hw
        apply mem_centralizer_iff.mpr
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (mem_center_iff.mp k.property (⟨w,hw⟩ : K)).symm
    exact (mem_centralizer_iff.mp (htop (mem_top x)) (f k) (Set.mem_singleton _)).symm
  exact isCyclic_of_injective (f.codRestrict (center P) hcent) fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : center P => z.val) h))

private theorem cyclic_of_abelian_of_cyclic_center {K : Type*} [Group K] [IsCyclic (center K)]
    (ha : commutator K = ⊥) : IsCyclic K := by
  let f := (MonoidHom.id K).codRestrict (center K) (fun x =>
    mem_center_iff.mpr fun y => (commutator_eq_bot_iff_le_centralizer.mp ha (mem_top x)) y (mem_top y))
  exact isCyclic_of_injective f fun _ _ h => congrArg Subtype.val h

theorem dihedral_of_central_factor
    {P : Type} [Group P] [Finite P] [IsCyclic (center P)]
    (hP : IsPGroup 2 P) (cap : RankCap 2 P) (D K : Subgroup P) (j : D ≃* DihedralGroup 4)
    (hc : D ≤ centralizer (K : Set P)) (hg : D ⊔ K = ⊤) (hi : Nat.card ↥(D ⊓ K) = 2)
    (hr : maximumOrder 2 P = 2 * maximumOrder 2 K) : Nonempty (P ≃* DihedralGroup 4) := by
  by_cases small : Nat.card K ≤ 2
  · have infK := eq_of_le_of_card_ge (inf_le_right : D ⊓ K ≤ K) (small.trans_eq hi.symm)
    have hKD : K ≤ D := infK ▸ inf_le_left
    have hD : D = ⊤ := (sup_eq_left.mpr hKD).symm.trans hg
    subst D
    exact ⟨Subgroup.topEquiv.symm.trans j⟩
  · letI := complement_center_cyclic D K hc hg
    have w : ∃ B : Subgroup (MulAut K), IsElementaryAt 2 B ∧ maximumOrder 2 K ≤ Nat.card B ∧
        ∀ b ∈ B, ∀ z ∈ elementaryCenter (⊤ : Subgroup K) 2, b z = z := by
      by_cases ha : commutator K = ⊥
      · letI := cyclic_of_abelian_of_cyclic_center ha
        exact cyclic_socle_fixing_witness (by omega)
      · have hu := TwoCyclicCenterRank.socle_card_two (hP.to_subgroup K) ha
        have rank := TwoCyclicCenterRank.rank_of_socle_card_two (hP.to_subgroup K) ha hu
        obtain ⟨E,hE⟩ := Thompson.maximum_nonempty (G := MulAut K) 2
        exact ⟨E,hE.1,rank.trans_eq (maximumOrder_eq hE),fun a _ z hz =>
          TwoCyclicCenterRank.fixes_socle_of_card_two hu a z hz⟩
    obtain ⟨B,hB,hcB,hfix⟩ := w
    have hb := (dihedral_actor_order D K j hc hg hi B hB hfix).trans (rankCap_iff.mp cap)
    rw [hr] at hb
    have hBpos : 0 < Nat.card B := Nat.card_pos
    omega

theorem dihedral_of_two_fixed_axes
    {P : Type} [Group P] [Finite P] [Nontrivial P] (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (T T' : Subgroup P) (hT : T ∈ MaximumElementaryAt 2 P) (hT' : T' ∈ MaximumElementaryAt 2 P)
    (hB : elementaryCenter (frattini P) 2 ≤ T) (hB' : elementaryCenter (frattini P) 2 ≤ T')
    (hn : T.map (QuotientGroup.mk' (frattini P)) ≠ ⊥)
    (hn' : T'.map (QuotientGroup.mk' (frattini P)) ≠ ⊥)
    (hne : T.map (QuotientGroup.mk' (frattini P)) ≠ T'.map (QuotientGroup.mk' (frattini P))) :
    Nonempty (P ≃* DihedralGroup 4) := by
  obtain ⟨hZ,D,K,_,⟨j⟩,hc,hg,hi,hr⟩ := central_dihedral_phase_data hP hSoc cap T T' hT hT' hB hB' hn hn' hne
  letI := hZ
  exact dihedral_of_central_factor hP cap D K j hc hg hi hr

end MannPeriodic.TwoDihedralFactor

namespace MannTwo.DetectedTrace
open Subgroup MannOdd MannOdd.Transport MannOdd.RelativeCocycles MannOdd.StrictTransport
open MannPeriodic MannPeriodic.TwoFixedLine

theorem outside_cases
    {P : Type} [Group P] [Finite P] [Nontrivial P] (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (out : ∃ T : MaximumElementaryAt 2 P, ¬ T.val ≤ frattini P) :
    Nonempty (FixedLine 2 P) ∨ Moves P ∨ Nonempty (P ≃* DihedralGroup 4) := by
  classical
  by_cases hm : Moves P
  · exact Or.inr (Or.inl hm)
  have hc (E : Subgroup P) (hE : E ∈ MaximumElementaryAt 2 P) (x : P) (hx : x ∈ E)
      (b : elementaryCenter (frattini P) 2) : Commute x (b : P) :=
    by_contra fun hn => hm ⟨⟨E,hE⟩,x,hx,b,hn⟩
  by_cases same : CommonLine.CommonImage 2 (frattini P)
  · obtain ⟨T, ht⟩ := out
    exact Or.inl ⟨T.val,T.property,ht,same, fun b hb =>
      mem_centralizer_iff.mpr (fun x hx => hc T.val T.property x hx ⟨b,hb⟩)⟩
  · unfold CommonLine.CommonImage at same
    push Not at same
    obtain ⟨E,hE,F,hF,he,hf,hd⟩ := same
    have hB (T : Subgroup P) (hT : T ∈ MaximumElementaryAt 2 P) : elementaryCenter (frattini P) 2 ≤ T :=
      fun b hb => mem_maximum_of_commuting hT hb.2.2 (fun x hx => (hc T hT x hx ⟨b,hb⟩).symm)
    exact Or.inr (Or.inr (TwoDihedralFactor.dihedral_of_two_fixed_axes hP hSoc cap E F
      hE hF (hB E hE) (hB F hF) he hf hd))

end MannTwo.DetectedTrace

noncomputable section
namespace MannPeriodic.IndexTwoNorm
open Subgroup MannOdd.RelativeCocycles
variable {Q A : Type} [Group Q] [CommGroup A]

def fixed (ρ : Q →* MulAut A) (N : Subgroup Q) : Subgroup A where
  carrier := {a | ∀ g ∈ N, ρ g a=a}
  one_mem' := fun _ _ => map_one _
  mul_mem' := fun {a b} ha hb g hg => by rw [map_mul,ha g hg,hb g hg]
  inv_mem' := fun {a} ha g hg => by rw [map_inv,ha g hg]

theorem move_fixed (ρ : Q →* MulAut A) (N : Subgroup Q) [N.Normal] (t : Q)
    {b : A} (h : b ∈ fixed ρ N) : ρ t b ∈ fixed ρ N := by
  intro x hx
  have ht := (inferInstance : N.Normal).conj_mem' x hx t
  have r := congrArg (ρ t) (h _ ht)
  change (ρ t * ρ (t⁻¹*x*t)) b=ρ t b at r
  rw [←map_mul,show t*(t⁻¹*x*t)=x*t by group] at r
  change (ρ x * ρ t) b=ρ t b
  rwa [←map_mul]

theorem all_principal (ρ : Q →* MulAut A) (h : Subsingleton (crossedH1 ρ)) :
    Function.Surjective (principalHom ρ) := by
  letI := h
  intro d
  exact (QuotientGroup.eq_one_iff d).mp (Subsingleton.elim (QuotientGroup.mk' (principalHom ρ).range d) 1)

theorem norm_of_hilbert90 [Finite A] (s : A ≃* A) (hs : Function.Involutive s)
    (h : ∀ a, a*s a=1 → ∃ b, b*(s b)⁻¹=a) (u : A) (hu : s u = u) :
    ∃ b, b*s b=u := by
  let norm : A →* A := (MonoidHom.id A)*s.toMonoidHom
  let diff : A →* A := (MonoidHom.id A)*s.toMonoidHom⁻¹
  have hker : norm.ker = diff.range := by
    apply le_antisymm
    · exact fun b hb => h _ hb
    · rintro _ ⟨b,rfl⟩
      change b*(s b)⁻¹ * s (b*(s b)⁻¹)=1
      rw [map_mul,map_inv,hs]
      group
  have hin : norm.range ≤ diff.ker := by
    rintro _ ⟨b,rfl⟩
    change (b*s b) * (s (b*s b))⁻¹=1
    rw [map_mul,hs,mul_comm (s b) b,mul_inv_cancel]
  have card (f : A →* A) : Nat.card f.range * Nat.card f.ker=Nat.card A :=
    (congrArg (· * Nat.card f.ker) (Subgroup.index_ker f).symm).trans f.ker.index_mul_card
  have eqc : Nat.card norm.range = Nat.card diff.ker :=
    Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := diff.range)) (by
      calc
        Nat.card norm.range * Nat.card diff.range = Nat.card A := hker ▸ card norm
        _ = Nat.card diff.ker * Nat.card diff.range := (card diff).symm.trans (Nat.mul_comm _ _))
  have eq := Subgroup.eq_of_le_of_card_ge hin eqc.ge
  have hu' : u ∈ diff.ker := by change u*(s u)⁻¹=1; rw [hu,mul_inv_cancel]
  exact eq.ge hu'

theorem norm_of_principal [Finite A] (ρ : Q →* MulAut A) (N : Subgroup Q) [N.Normal]
    (hi : N.index=2) (t : Q) (ht : t ∉ N)
    (hp : Function.Surjective (principalHom ρ)) (u : A) (hu : ∀ g, ρ g u=u) :
    ∃ b ∈ fixed ρ N, b * ρ t b = u := by
  classical
  let M := fixed ρ N
  have same (a : M) {x : Q} (hx : x ∉ N) : ρ x a.val = ρ t a.val := by
    have hx' : t⁻¹*x ∈ N := (mul_mem_iff_of_index_two hi).mpr
      ⟨fun h => (ht (N.inv_mem_iff.mp h)).elim,fun h => (hx h).elim⟩
    have ha := congrArg (ρ t) (a.property _ hx')
    change (ρ t * ρ (t⁻¹*x)) a.val = ρ t a.val at ha
    rwa [←map_mul,mul_inv_cancel_left] at ha
  have sq (a : M) : ρ t (ρ t a.val)=a.val := by
    change (ρ t*ρ t) a.val=a.val
    rw [←map_mul]; exact a.property _ (mul_self_mem_of_index_two hi t)
  let s : M ≃* M := {
    toFun := fun a => ⟨ρ t a.val,move_fixed ρ N t a.property⟩
    invFun := fun a => ⟨ρ t a.val,move_fixed ρ N t a.property⟩
    left_inv := fun a => Subtype.ext (sq a)
    right_inv := fun a => Subtype.ext (sq a)
    map_mul' := fun a b => Subtype.ext ((ρ t).map_mul _ _) }
  have hinv : Function.Involutive s := fun a => Subtype.ext (sq a)
  have h90 (a : M) (ha : a*s a=1) : ∃ b : M, b*(s b)⁻¹=a := by
    let d : cocycles ρ := ⟨fun x => if x∈N then 1 else a.val, by
      intro x y
      by_cases hx : x ∈ N <;> by_cases hy : y ∈ N
      · simp [hx,hy,N.mul_mem hx hy]
      · simp [hx,hy,show x*y ∉ N from fun h => hy ((N.mul_mem_cancel_left hx).mp h),a.property x hx]
      · simp [hx,hy,show x*y ∉ N from fun h => hx ((N.mul_mem_cancel_right hy).mp h)]
      · have he : a.val * ρ t a.val=1 := congrArg Subtype.val ha
        simp [hx,hy,(mul_mem_iff_of_index_two hi).mpr (iff_of_false hx hy),same a hx,he]⟩
    obtain ⟨b,hb⟩ := hp d
    have he (x : Q) : b*(ρ x b)⁻¹=(if x∈N then 1 else a.val) :=
      congrArg (fun f : cocycles ρ => f.val x) hb
    have hmem : b ∈ M := by
      intro x hx
      exact (mul_inv_eq_one.mp (by simpa [hx] using! he x)).symm
    exact ⟨⟨b,hmem⟩,Subtype.ext (by simpa [ht] using! he t)⟩
  obtain ⟨b,hb⟩ := norm_of_hilbert90 s hinv h90 (⟨u,fun x _ => hu x⟩ : M) (Subtype.ext (hu t))
  exact ⟨b.val,b.property,congrArg Subtype.val hb⟩

end MannPeriodic.IndexTwoNorm
end

namespace MannPeriodic.IndexTwoLift
open Subgroup
variable {G P : Type} [Group G] [Group P]

theorem tail_mem {N : Subgroup G} (h : N.index=2) {x t : G} (hx : x ∉ N) (ht : t ∉ N) :
    x*t⁻¹ ∈ N :=
  (mul_mem_iff_of_index_two h).mpr (iff_of_false hx (fun hn => ht (N.inv_mem_iff.mp hn)))

theorem lift (N : Subgroup G) [N.Normal] (hi : N.index=2) (t : G) (ht : t ∉ N)
    (f : N →* P) (u : P)
    (hc : ∀ b : N, f ((MulAut.conjNormal (H := N) t) b)=u*f b*u⁻¹)
    (h2 : f ⟨t^2,sq_mem_of_index_two hi t⟩=u^2) :
    ∃ F : G →* P, (∀ b : N,F b.val=f b) ∧ F t=u := by
  classical
  let D (g : G) := if h:g∈N then f ⟨g,h⟩ else f ⟨g*t⁻¹,tail_mem hi h ht⟩*u
  have DI (b : N) : D b.val=f b := dite_eq_left b.property
  have DO (a : N) : D (a.val*t)=f a*u := by
    have hn : a.val*t ∉ N := fun h => ht ((N.mul_mem_cancel_left a.property).mp h)
    simp only [D,dite_eq_right hn]
    exact congrArg (fun v:N => f v*u) (Subtype.ext (mul_inv_cancel_right _ _))
  have dn (a : N) (g : G) : D (a.val*g)=f a*D g := by
    by_cases hg : g∈N
    · let b : N := ⟨g,hg⟩
      exact (DI (a*b)).trans ((f.map_mul a b).trans (congrArg (f a*·) (DI b).symm))
    · let b : N := ⟨g*t⁻¹,tail_mem hi hg ht⟩
      have hb : b.val*t=g := inv_mul_cancel_right _ _
      rw [←hb,←mul_assoc]
      change D ((a*b).val*t)=f a*D (b.val*t)
      rw [DO (a*b),DO b,map_mul,mul_assoc]
  have dt (g : G) : D (t*g)=u*D g := by
    by_cases hg : g∈N
    · let b : N := ⟨g,hg⟩
      let c := (MulAut.conjNormal (H := N) t) b
      have hct : c.val*t=t*g := inv_mul_cancel_right _ _
      rw [←hct,DO c,show f c=u*f b*u⁻¹ from hc b,inv_mul_cancel_right,DI b]
    · let b : N := ⟨g*t⁻¹,tail_mem hi hg ht⟩
      let c := (MulAut.conjNormal (H := N) t) b
      let z : N := ⟨t^2,sq_mem_of_index_two hi t⟩
      have htz : (c*z).val=t*g := by change t*(g*t⁻¹)*t⁻¹*t^2=t*g; group
      have hb : b.val*t=g := inv_mul_cancel_right _ _
      rw [←htz,DI,map_mul,show f c=u*f b*u⁻¹ from hc b,show f z=u^2 from h2,←hb,DO]
      group
  let F : G →* P := {
    toFun := D
    map_one' := (DI 1).trans f.map_one
    map_mul' := fun x g => by
      by_cases hx : x∈N
      · exact (dn ⟨x,hx⟩ g).trans (congrArg (· * D g) (DI ⟨x,hx⟩).symm)
      · let b : N := ⟨x*t⁻¹,tail_mem hi hx ht⟩
        have hb : b.val*t=x := inv_mul_cancel_right _ _
        rw [←hb,mul_assoc,dn b,dt,DO b,mul_assoc] }
  exact ⟨F,DI,by simpa using! DO 1⟩

end MannPeriodic.IndexTwoLift

namespace MannPeriodic.IndexTwoSplitting
open Subgroup MannOdd.RelativeCocycles MannPeriodic.IndexTwoNorm
variable {Q A P : Type} [Group Q] [CommGroup A] [Group P]

def Compatible (S : GroupExtension A P Q) (ρ : Q →* MulAut A) : Prop :=
  ∀ p a, S.inl (ρ (S.rightHom p) a)=p*S.inl a*p⁻¹

theorem extend [Finite A] (S : GroupExtension A P Q) (ρ : Q →* MulAut A)
    (act : Compatible S ρ) (hp : Function.Surjective (principalHom ρ))
    (N : Subgroup Q) [N.Normal] (hi : N.index=2) (t : Q) (ht : t ∉ N)
    (s : N →* P) (hs : ∀ n:N, S.rightHom (s n)=n.val)
    (y : P) (hy : S.rightHom y=t)
    (hcon : ∀n:N, s ((MulAut.conjNormal (H := N) t) n)=y*s n*y⁻¹) :
    ∃ F : Q →* P, (∀ q, S.rightHom (F q)=q) ∧ ∀n:N, F n.val=s n := by
  let z : N := ⟨t^2,sq_mem_of_index_two hi t⟩
  let κ := MulAut.conjNormal (H := N) t
  have hcon' (n:N) : y*s n*y⁻¹=s (κ n) := (hcon n).symm
  have kz : κ z=z := Subtype.ext (show t*t^2*t⁻¹=t^2 by group)
  have yz : Commute y (s z) := mul_inv_eq_iff_eq_mul.mp ((hcon' z).trans (congrArg s kz))
  let e := y^2*(s z)⁻¹
  have he : e ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom,MonoidHom.mem_ker]
    change S.rightHom (y^2*(s z)⁻¹)=1
    rw [map_mul,map_pow,map_inv,hy,hs]
    exact mul_inv_cancel _
  obtain ⟨a,ha⟩ := he
  have en (n : N) : Commute e (s n) := by
    have h2c (b : N) : y^2*s b*(y^2)⁻¹=s (z*b*z⁻¹) := by
      have hh : κ (κ b)=z*b*z⁻¹ := Subtype.ext (show t*(t*b.val*t⁻¹)*t⁻¹=t^2*b.val*(t^2)⁻¹ by simp only [pow_two]; group)
      calc
        _ = y*(y*s b*y⁻¹)*y⁻¹ := by simp only [pow_two]; group
        _ = _ := by rw [hcon',hcon',hh]
    apply mul_inv_eq_iff_eq_mul.mp
    calc
      e*s n*e⁻¹ = y^2*s (z⁻¹*n*z)*(y^2)⁻¹ := by simp only [e,map_mul,map_inv]; group
      _ = s (z*(z⁻¹*n*z)*z⁻¹) := h2c _
      _ = s n := by group
  have ey : Commute e y := ((Commute.refl y).pow_left 2).mul_left yz.symm.inv_left
  have hcN (n:N) : ρ n.val a=a := by
    apply S.inl_injective
    rw [←hs n,act,ha,(en n).symm.eq,mul_inv_cancel_right]
  have hct : ρ t a=a := by
    apply S.inl_injective
    rw [←hy,act,ha,ey.symm.eq,mul_inv_cancel_right]
  have hc (q:Q) : ρ q a=a := by
    by_cases hq : q∈N
    · exact hcN ⟨q,hq⟩
    · let v : N := ⟨q*t⁻¹,IndexTwoLift.tail_mem hi hq ht⟩
      have hqv : v.val*t=q := inv_mul_cancel_right _ _
      rw [←hqv,map_mul,MulAut.mul_apply,hct,hcN]
  obtain ⟨b,hb,hnorm⟩ := norm_of_principal ρ N hi t ht hp a⁻¹
    (fun q => by rw [map_inv,hc])
  let u := S.inl b*y
  have hu : S.rightHom u=t := by
    change S.rightHom (S.inl b*y)=t; rw [map_mul,S.rightHom_inl,one_mul,hy]
  have central (n:N) : Commute (s n) (S.inl b) := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [←act,hs,hb n n.property]
  have hsq : s z=u^2 := by
    have hact := act y b
    rw [hy] at hact
    have hab : S.inl (b * ρ t b) = e⁻¹ := by rw [hnorm,map_inv,ha]
    rw [map_mul,hact] at hab
    calc
      s z = e⁻¹*y^2 := by dsimp [e]; group
      _ = _ := by rw [←hab]; dsimp [u]; simp only [pow_two]; group
  obtain ⟨F,hFn,hFt⟩ := IndexTwoLift.lift N hi t ht s u (fun n => by
    change s (κ n)=(S.inl b*y)*s n*(S.inl b*y)⁻¹
    calc
      s (κ n) = S.inl b*s (κ n)*(S.inl b)⁻¹ := by rw [(central _).symm.eq,mul_inv_cancel_right]
      _ = _ := by rw [hcon]; group) hsq
  refine ⟨F,?_,hFn⟩
  intro q
  by_cases hq : q∈N
  · rw [hFn ⟨q,hq⟩,hs]
  · let v : N := ⟨q*t⁻¹,IndexTwoLift.tail_mem hi hq ht⟩
    have hqv : v.val*t=q := inv_mul_cancel_right _ _
    rw [←hqv,map_mul,map_mul,hFn,hFt,hs,hu]

end MannPeriodic.IndexTwoSplitting

namespace MannPeriodic.IndexTwoInduction
open Subgroup MannOdd.RelativeCocycles MannPeriodic.IndexTwoSplitting
variable {Q A P : Type} [Group Q] [CommGroup A] [Group P]

def restrictExtension (S : GroupExtension A P Q) (N : Subgroup Q) :
    GroupExtension A (N.comap S.rightHom) N where
  inl := S.inl.codRestrict _ (fun a => show S.rightHom (S.inl a) ∈ N from S.rightHom_inl a ▸ N.one_mem)
  rightHom := (S.rightHom.comp (N.comap S.rightHom).subtype).codRestrict N (fun x => x.property)
  inl_injective := fun _ _ h => S.inl_injective (congrArg Subtype.val h)
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact Subtype.ext (S.rightHom_inl a)
    · intro hx
      have hr : x.val ∈ S.inl.range := S.range_inl_eq_ker_rightHom.symm ▸
        (show S.rightHom x.val = 1 from congrArg Subtype.val hx)
      obtain ⟨a,ha⟩ := hr
      exact ⟨a,Subtype.ext ha⟩
  rightHom_surjective := by
    intro n
    obtain ⟨x,hx⟩ := S.rightHom_surjective n.val
    exact ⟨⟨x,show S.rightHom x ∈ N from hx ▸ n.property⟩,Subtype.ext hx⟩

theorem sections_conjugate (S : GroupExtension A P Q) (ρ : Q →* MulAut A) (act : Compatible S ρ)
    (N : Subgroup Q) (hp : Function.Surjective (principalHom (ρ.comp N.subtype)))
    (f s : N →* P) (hf : ∀ n : N, S.rightHom (f n) = n.val)
    (hs : ∀ n : N, S.rightHom (s n) = n.val) :
    ∃ b : A, ∀ n, f n = S.inl b * s n * (S.inl b)⁻¹ := by
  classical
  have rel (n : N) : f n * (s n)⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom,MonoidHom.mem_ker,map_mul,map_inv,hf,hs,mul_inv_cancel]
  choose d hd using rel
  have ha (n : N) (a : A) : S.inl (ρ n.val a) = s n * S.inl a * (s n)⁻¹ := hs n ▸ act (s n) a
  let D : cocycles (ρ.comp N.subtype) := ⟨d, by
    intro n m
    apply S.inl_injective
    change S.inl (d (n*m)) = S.inl (d n * ρ n.val (d m))
    rw [hd,map_mul S.inl,ha,hd,hd,map_mul f,map_mul s]
    group⟩
  obtain ⟨b,hb⟩ := hp D
  refine ⟨b,fun n => ?_⟩
  have he := congrArg S.inl (congrArg (fun F : cocycles (ρ.comp N.subtype) => F.val n) hb)
  change S.inl (b * (ρ n.val b)⁻¹) = S.inl (d n) at he
  rw [map_mul,map_inv,ha,hd] at he
  calc
    f n = (f n * (s n)⁻¹) * s n := (inv_mul_cancel_right _ _).symm
    _ = _ := by rw [←he]; group

theorem normalizing_lift (S : GroupExtension A P Q) (ρ : Q →* MulAut A) (act : Compatible S ρ)
    (N : Subgroup Q) [N.Normal] (hp : Function.Surjective (principalHom (ρ.comp N.subtype)))
    (s : N →* P) (hs : ∀ n : N, S.rightHom (s n) = n.val) (t : Q) :
    ∃ y : P, S.rightHom y = t ∧ ∀ n : N, s ((MulAut.conjNormal (H := N) t) n) = y*s n*y⁻¹ := by
  obtain ⟨v,hv⟩ := S.rightHom_surjective t
  let κ := MulAut.conjNormal (H := N) t
  let f := (MulAut.conj v).toMonoidHom.comp (s.comp κ.symm.toMonoidHom)
  have hf (n : N) : S.rightHom (f n) = n.val := by
    change S.rightHom (v * s (κ.symm n) * v⁻¹) = n.val
    rw [map_mul,map_mul,map_inv,hs,hv]
    exact congrArg Subtype.val (κ.apply_symm_apply n)
  obtain ⟨b,hb⟩ := sections_conjugate S ρ act N hp f s hf hs
  refine ⟨(S.inl b)⁻¹*v,by rw [map_mul,map_inv,S.rightHom_inl,inv_one,one_mul,hv],?_⟩
  intro n
  have h := hb (κ n)
  change v * s (κ.symm (κ n)) * v⁻¹ = S.inl b * s (κ n) * (S.inl b)⁻¹ at h
  rw [κ.symm_apply_apply] at h
  calc
    s (κ n) = (S.inl b)⁻¹ * (S.inl b * s (κ n) * (S.inl b)⁻¹) * S.inl b := by group
    _ = _ := by rw [←h]; group

theorem exists_index_two [Finite Q] (hQ : IsPGroup 2 Q) (hne : Nat.card Q ≠ 1) :
    ∃ N : Subgroup Q, N.index = 2 ∧ Nat.card N < Nat.card Q := by
  obtain ⟨n,hn⟩ := hQ.exists_card_eq
  cases n with
  | zero => simp_all
  | succ n =>
    obtain ⟨N,hN⟩ := Sylow.exists_subgroup_card_pow_prime (G := Q) 2 (n := n)
      (hn ▸ pow_dvd_pow 2 (Nat.le_succ n))
    have hindex : N.index = 2 := by
      apply Nat.mul_right_cancel (m := Nat.card N) Nat.card_pos
      rw [N.index_mul_card,hN,hn,pow_succ']
    have hpos : 0 < Nat.card N := Nat.card_pos
    have hc := N.index_mul_card
    rw [hindex] at hc
    exact ⟨N,hindex,by omega⟩

section Induction
variable [Finite A]

theorem split_of_restriction
    (res : ∀ (T : Type) [Group T] [Finite T] (σ : T →* MulAut A), IsPGroup 2 T →
      ∀ (N : Subgroup T) [N.Normal], N.index = 2 → Function.Surjective (principalHom σ) →
        Function.Surjective (principalHom (σ.comp N.subtype)))
    [Finite Q] (hQ : IsPGroup 2 Q) (S : GroupExtension A P Q) (ρ : Q →* MulAut A)
    (act : Compatible S ρ) (hp : Function.Surjective (principalHom ρ)) :
    ∃ f : Q →* P, Function.RightInverse f S.rightHom := by
  classical
  generalize hn : Nat.card Q = m
  induction m using Nat.strongRecOn generalizing Q P with
  | ind m ih =>
    by_cases hone : Nat.card Q = 1
    · letI := (Nat.card_eq_one_iff_unique.mp hone).1
      exact ⟨1,fun q => Subsingleton.elim _ _⟩
    · obtain ⟨N,hi,hnlt⟩ := exists_index_two hQ hone
      letI : N.Normal := normal_of_index_eq_two hi
      let R := restrictExtension S N
      let σ := ρ.comp N.subtype
      have hc : Compatible R σ := fun x a => Subtype.ext (act x.val a)
      have hpn := res Q ρ hQ N hi hp
      obtain ⟨sn,hsn⟩ := ih (Nat.card N) (hn ▸ hnlt) (hQ.to_subgroup N) R σ hc hpn rfl
      let s := (N.comap S.rightHom).subtype.comp sn
      have hs (n : N) : S.rightHom (s n) = n.val := congrArg Subtype.val (hsn n)
      obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_lt (show N < ⊤ from lt_top_iff_ne_top.mpr
        (fun hn => by simp [hn] at hi))
      obtain ⟨y,hy,hcon⟩ := normalizing_lift S ρ act N hpn s hs t
      obtain ⟨F,hF,_⟩ := extend S ρ act hp N hi t ht s hs y hy hcon
      exact ⟨F,hF⟩

end Induction
end MannPeriodic.IndexTwoInduction

namespace MannPeriodic.Cycle
open Subgroup MannOdd MannOdd.RelativeCocycles
universe u
variable {ι : Type u} [Finite ι] (C : Cycle.{u,0} ι)
variable (hP : ∀ j, IsPGroup 2 (C.Phase j)) (i : ι) (hs : Nontrivial (C.stablePhase i))

include hP hs in

theorem central_eq_one_of_fix_stablePhase_of_range_generated
    (hI : (C.edge i).range = normalClosure (C.stablePhase i : Set _))
    (a : C.Phase i) (ha : a ∈ center (C.Phase i))
    (hfix : ∀ s : C.stablePhase (C.prev i), C.mark i a (s : C.Phase _) = s) : a = 1 := by
  let P := C.Phase (C.prev i)
  let e := C.edge i
  let α := C.mark i a
  let F := α.toMonoidHom.eqLocus (MonoidHom.id P)
  have hnormal (g : C.Phase i) (x : F) : (C.mark i g) (x : P) ∈ F := by
    change α ((C.mark i g) (x : P)) = (C.mark i g) (x : P)
    have he : Commute α (C.mark i g) := ((show Commute a g from (mem_center_iff.mp ha g).symm).map (C.mark i))
    exact (DFunLike.congr_fun he.eq x.val).trans (congrArg (C.mark i g) x.property)
  letI : (F.map e).Normal := ⟨by
    rintro _ ⟨x,hx,rfl⟩ g
    exact ⟨C.mark i g x,hnormal g ⟨x,hx⟩,(C.conjugate_edge i g x).symm⟩⟩
  have hle : (C.edge i).range ≤ F.map e := by
    rw [hI]
    apply normalClosure_le_normal
    intro s hsm
    rw [← C.stablePhase_map_edge i] at hsm
    obtain ⟨x,hx,rfl⟩ := hsm
    exact ⟨x,hfix ⟨x,hx⟩,rfl⟩
  have hFe : (F.map e).comap e = ⊤ := top_unique (fun x _ => hle ⟨x,rfl⟩)
  rw [Subgroup.comap_map_eq] at hFe
  have heker : e.ker = center P := Subgroup.ext (C.edge_eq_one_iff i)
  have hs' := (C.nonempty_stablePhase_equiv i (C.prev i)).some.toEquiv.nontrivial_congr.mp hs
  have hKΦ := C.center_le_frattini_of_nontrivial_stablePhase hP _ hs'
  have hF : F = ⊤ := frattini_nongenerating (top_unique (hFe ▸
    (sup_le_sup_left (heker.le.trans hKΦ) F)))
  apply (C.mark i).injective
  rw [map_one]
  ext x
  exact (show x ∈ F from hF ▸ mem_top x)

theorem centralRoot_inf_inner_eq_bot
    (hI : (C.edge i).range = normalClosure (C.stablePhase i : Set _)) :
    (C.stableCentralizerTorsion hP hs (C.prev i)).map (C.edge i) ⊓
      elementaryCenter (⊤ : Subgroup (C.Phase i)) 2 = ⊥ := by
  apply eq_bot_iff.mpr
  rintro a ⟨⟨x,hx,rfl⟩,hcen⟩
  apply C.central_eq_one_of_fix_stablePhase_of_range_generated hP i hs hI
  · exact mem_center_iff.mpr (fun g => (hcen.2.1 g (mem_top _)).symm.eq)
  · intro s
    rw [C.mark_edge,MulAut.conj_apply]
    exact mul_inv_eq_iff_eq_mul.mpr (hx.2 s s.property).symm

theorem stableTorsion_card_image_kernel :
    let E := C.stableCentralizerTorsion hP hs (C.prev i)
    Nat.card (E.map (C.edge i)) *
      Nat.card (elementaryCenter (⊤ : Subgroup (C.Phase (C.prev i))) 2) = Nat.card E := by
  let E := C.stableCentralizerTorsion hP hs (C.prev i)
  let U := elementaryCenter (⊤ : Subgroup (C.Phase (C.prev i))) 2
  let f := (C.edge i).subgroupMap E
  let z (b : f.ker) : U :=
    ⟨b.val.val,mem_top _,(fun g _ => (mem_center_iff.mp ((C.edge_eq_one_iff i _).mp
      (congrArg Subtype.val (show f b.val = 1 from b.property))) g).symm),b.val.property.1⟩
  let lift (b : U) : E := ⟨b.val,b.property.2.2,fun g _ => (b.property.2.1 g (mem_top _)).symm.eq⟩
  let ke : f.ker ≃ U := {
    toFun := z
    invFun := fun b => ⟨lift b,Subtype.ext ((C.edge_eq_one_iff i _).mpr
      (mem_center_iff.mpr fun g => (b.property.2.1 g (mem_top _)).symm.eq))⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hsur := (C.edge i).subgroupMap_surjective E
  change Nat.card (E.map (C.edge i)) * Nat.card U = Nat.card E
  have hcard : f.ker.index = Nat.card (E.map (C.edge i)) := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsur,Subgroup.card_top]
  rw [← Nat.card_congr ke, Nat.mul_comm,← hcard]
  exact f.ker.card_mul_index

theorem central_order_drop_of_missed_stableTorsionKernel
    (hn : ¬ C.stableTorsionKernel hP i hs ≤ (C.edge i).range) :
    Nat.card (elementaryCenter (⊤ : Subgroup (C.Phase i)) 2) <
      Nat.card (elementaryCenter (⊤ : Subgroup (C.Phase (C.prev i))) 2) := by
  let E := C.stableCentralizerTorsion hP hs i
  let E' := C.stableCentralizerTorsion hP hs (C.prev i)
  let U := elementaryCenter (⊤ : Subgroup (C.Phase i)) 2
  let U' := elementaryCenter (⊤ : Subgroup (C.Phase (C.prev i))) 2
  let I := (C.edge i).range
  let L := E'.map (C.edge i)
  obtain ⟨hI,hcyc⟩ := C.edge_range_eq_normalClosure_of_not_kernel_le hP i hs hn
  have hUI : U ≤ I := (C.central_roots_le_normalClosure_of_cyclic hP i hs hcyc).trans hI.ge
  have hLI : L ≤ I := E'.map_le_range _
  have hEU : U ≤ E := fun b hb => ⟨hb.2.2,fun g _ => (hb.2.1 g (mem_top _)).symm.eq⟩
  have hEL : L ≤ E := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨by rw [←map_pow,hx.1,map_one],?_⟩
    intro g hg
    rw [←C.stablePhase_map_edge i] at hg
    obtain ⟨t,ht,rfl⟩ := hg
    exact ((show Commute t x from hx.2 t ht).map (C.edge i)).eq
  have hmeet : L ⊓ U = ⊥ := C.centralRoot_inf_inner_eq_bot hP i hs hI
  have hsize : Nat.card (L ⊔ U : Subgroup _) = Nat.card L * Nat.card U := by
    have hprod := card_sup_mul_card_inf L U (le_normalizer_of_commuting
      (fun l _ z hz => (hz.2.1 l (mem_top _)).symm))
    simpa only [hmeet, Subgroup.card_bot, Nat.mul_one] using! hprod
  apply lt_of_not_ge
  intro hc
  have hEorder : Nat.card E' = Nat.card E := C.stableCentralizerTorsion_card_eq hP hs _ _
  have top : L ⊔ U = E := Subgroup.eq_of_le_of_card_ge (sup_le hEL hEU) (by
    rw [hsize,←hEorder,← C.stableTorsion_card_image_kernel hP i hs]
    exact Nat.mul_le_mul_left _ hc)
  apply hn
  apply sup_le
  · exact E.normalCore_le.trans (top ▸ sup_le hLI hUI)
  · exact hI.ge

end MannPeriodic.Cycle

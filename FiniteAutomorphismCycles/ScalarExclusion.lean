import FiniteAutomorphismCycles.CentralInvolutions

/-! Exclude scalar actions and compare their possible complements. -/

open scoped IsMulCommutative

noncomputable section
namespace MannPeriodic.TwoCyclicSwitch
open Module Polynomial

abbrev k := ZMod 2

variable {V : Type} [AddCommGroup V] [Module k V]

theorem displacement_power (σ : Module.End k V) (n : ℕ) :
    (σ - 1)^(2^n) = σ^(2^n) - 1 := by
  have he : (X - 1 : Polynomial k)^(2^n) = X^(2^n) - 1 := by
    rw [sub_pow_expChar_pow,one_pow]
  simpa only [map_pow,map_sub,map_one,aeval_X] using! congrArg (Polynomial.aeval σ) he

theorem period_sum (σ : Module.End k V) (n : ℕ) :
    ∑ i ∈ Finset.range (2^n), σ^i = (σ-1)^(2^n-1) := by
  have h := congrArg (Polynomial.aeval σ) (MannOdd.CyclicOuterNorm.cyclic_geom_polynomial 2 n)
  simpa only [map_sum,map_pow,map_sub,map_one,aeval_X] using! h

private theorem doubled (v : V) : v+v=0 := by
  rw [← two_smul k,show (2:k) = 0 by decide,zero_smul]

theorem exists_switch (σ : Module.End k V) (n : ℕ) (hn : 0<n)
    (nil : (σ-1)^(2^n+1) = 0) :
    ∃ S : V ≃ₗ[k] V, Function.Involutive S ∧
      (∀ v, S (σ v) = (σ^(2^n+1)) (S v)) ∧
      ∀ b, (σ^(2^n)) b = b → S b = (∑ i ∈ Finset.range (2^n+1), σ^i) b := by
  classical
  let m := 2^n
  have hm : 2 ≤ m := (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  let δ := σ-1
  let T := LinearMap.ker (δ^m)
  obtain ⟨K,hK⟩ := T.exists_isCompl
  let π := (T.subtype).comp (Submodule.projectionOnto T K hK)
  have πT (v : V) : π v ∈ T := (Submodule.projectionOnto T K hK v).property
  have proj (v : V) (hv : v ∈ T) : π v = v :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hK ⟨v,hv⟩)
  have δT (v : V) : δ v ∈ T := by
    change (δ^m) (δ v) = 0
    rw [← mul_apply_eq_comp,← pow_succ,show δ^(m+1)=0 from nil,LinearMap.zero_apply]
  have hpred : m-1+1=m := by omega
  let D := (δ^(m-1)).comp π
  have δD (v : V) : δ (D v) = 0 := by
    change δ ((δ^(m-1)) (π v)) = 0
    rw [← mul_apply_eq_comp,← pow_succ',hpred]
    exact πT v
  have Dδ (v : V) : D (δ v) = (δ^m) v := by
    change (δ^(m-1)) (π (δ v)) = _
    rw [proj _ (δT _),← mul_apply_eq_comp,← pow_succ,hpred]
  have iterate_zero (r : ℕ) (hr : 0 < r) {v : V} (hv : δ v = 0) : (δ^r) v = 0 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [pow_succ,mul_apply_eq_comp,hv,map_zero]
  have DD (v : V) : D (D v) = 0 := by
    change (δ^(m-1)) (π (D v))=0
    rw [proj _ (iterate_zero m (by omega) (δD v))]
    exact iterate_zero _ (by omega) (δD v)
  let S := (1 : Module.End k V) + D
  have Sapp (v : V) : S v = v + D v := rfl
  have invS : Function.Involutive S := by
    intro v
    rw [Sapp,Sapp,map_add,DD,add_zero,add_assoc,doubled,add_zero]
  let e : V ≃ₗ[k] V := LinearEquiv.ofInvolutive S invS
  have powδ := displacement_power σ n
  have sigma (v : V) : σ v = v+δ v := by change σ v = v+(σ v-v); abel
  have sigmaM (v : V) : (σ^m) v = v+(δ^m) v := by
    have h := LinearMap.congr_fun powδ v
    change (δ^m) v = (σ^m) v-v at h
    rw [h]; abel
  refine ⟨e,invS,?_,?_⟩
  · intro v
    change S (σ v) = (σ^(m+1)) (S v)
    have term : δ ((δ^m) v) = 0 := by
      rw [← mul_apply_eq_comp,← pow_succ',show δ^(m+1)=0 from nil,LinearMap.zero_apply]
    calc
      S (σ v) = v + δ v + (D v + (δ^m) v) := by
        rw [Sapp,sigma v,map_add,Dδ]
      _ = σ ((σ^m) (S v)) := by
        have hsm : (σ^m) (S v) = (v+D v) + (δ^m) v := by
          rw [sigmaM, Sapp, (δ^m).map_add,iterate_zero m (by omega) (δD v),add_zero]
        rw [hsm,sigma ((v+D v)+(δ^m) v),δ.map_add,δ.map_add,δD,term]
        abel
      _ = (σ^(m+1)) (S v) := by rw [pow_succ', mul_apply_eq_comp]
  · intro b hb
    have hbT : b ∈ T := by
      change (δ^m) b = 0
      rw [show δ^m = σ^m-1 from powδ]
      exact sub_eq_zero.mpr hb
    change b + (δ^(m-1)) (π b) = (∑ i ∈ Finset.range (m+1), σ^i) b
    rw [proj _ hbT,Finset.sum_range_succ,LinearMap.add_apply,period_sum σ n,hb,add_comm]

end MannPeriodic.TwoCyclicSwitch
end

noncomputable section
namespace MannPeriodic.TwoSplitLinear
open Subgroup MannOdd.Transport MannOdd.RelativeCocycles MannPeriodic.TwoCyclicSwitch
variable {P : Type} [Group P]

theorem coefficient_switch (E W : Subgroup P) [E.Normal] [W.Normal]
    (hE : IsElementaryAt 2 E) (hW : IsElementaryAt 2 W)
    (hi : (E⊓W).relIndex E = 2)
    (n : ℕ) (hn : 0<n) (y : P) (hy : y^(2*2^n)=1) (hmW : y^(2^n) ∈ W) :
    ∃ S : MulAut E, Function.Involutive S ∧
      SemiconjBy S (MulAut.conjNormal (H := E) y) (MulAut.conjNormal (H := E) (y^(2^n+1))) ∧
      (∀ b : E, b.val ∈ W → (b.val*y)^(2^n+1) = (S b).val*y^(2^n+1)) ∧
      ∀ b : E, (b.val*y)^(2*2^n)=1 := by
  classical
  letI : CommGroup E := {(inferInstance : Group E) with
    mul_comm := fun b c => Subtype.ext (hE.2 _ b.property _ c.property)}
  letI : Module (ZMod 2) (Additive E) := AddCommGroup.zmodModule
    (fun v => show v.toMul ^ 2 = 1 from Subtype.ext (hE.1 _ v.toMul.property))
  let ρ := (modRepresentation (MulAut.conjNormal (H := E)) 2).ρ
  let σ : Module.End (ZMod 2) (Additive E) := ρ y
  let m := 2^n
  let emb : Additive E → P := fun b => b.toMul.val
  have muladd (b c : Additive E) : emb (b+c)=emb b*emb c := rfl
  have powerAction (b : Additive E) (i : ℕ) : emb ((σ^i) b) = y^i*emb b*(y^i)⁻¹ := by
    change emb ((ρ y ^ i) b) = _
    rw [← ρ.map_pow]
    rfl
  have normPower (b : E) (i : ℕ) : (b.val*y)^i =
      emb ((∑ j ∈ Finset.range i,σ^j) (Additive.ofMul b))*y^i := by
    induction i with
    | zero => simp; rfl
    | succ i ih =>
      rw [pow_succ, ih, Finset.sum_range_succ,LinearMap.add_apply,muladd,powerAction,pow_succ]
      change _ = (_ * (y^i*b.val*(y^i)⁻¹)) * (y^i*y)
      group
  have halfway (b : Additive E) (hb : emb b ∈ W) : (σ^m) b=b := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change emb ((σ^m) b)=emb b
    rw [powerAction, (hW.2 (y^m) hmW _ hb)]
    simp [mul_assoc]
  have dispW (v : Additive E) : emb ((σ-1) v) ∈ W := by
    let T := (E⊓W).subgroupOf E
    let u : E := (MulAut.conjNormal (H := E) y) v.toMul
    have hnz := (show y ∈ (Subgroup.normalizer W) by rw [W.normalizer_eq_top]; trivial) (emb v)
    have hin : u ∈ T ↔ v.toMul⁻¹ ∈ T := by
      constructor
      · intro h
        exact ⟨E.inv_mem v.toMul.property,W.inv_mem (hnz.mpr h.2)⟩
      · intro h
        exact ⟨u.property,hnz.mp (W.inv_mem_iff.mp h.2)⟩
    have h := (mul_mem_iff_of_index_two (show T.index=2 from hi)).mpr hin
    rw [LinearMap.sub_apply,one_apply_eq_self,sub_eq_add_neg,muladd]
    exact h.2
  have nil : (σ-1)^(m+1)=0 := by
    rw [pow_succ,show (σ-1)^m=σ^m-1 from displacement_power σ n]
    apply LinearMap.ext
    intro v
    change (σ^m) ((σ-1) v) - ((σ-1) v) = 0
    exact sub_eq_zero.mpr (halfway _ (dispW v))
  obtain ⟨L,hL,hconj,hfixed⟩ := exists_switch σ n hn nil
  let S : MulAut E := { toFun := fun w => (L (Additive.ofMul w)).toMul
                        invFun := fun w => (L (Additive.ofMul w)).toMul
                        map_mul' := fun a b => L.map_add (Additive.ofMul a) (Additive.ofMul b)
                        left_inv := fun w => hL (Additive.ofMul w)
                        right_inv := fun w => hL (Additive.ofMul w) }
  refine ⟨S,fun w => hL (Additive.ofMul w),?_,?_,?_⟩
  · apply DFunLike.ext
    intro b
    have he := hconj (Additive.ofMul b)
    change L (σ (Additive.ofMul b))=(ρ y ^ (m+1)) (L (Additive.ofMul b)) at he
    rw [← ρ.map_pow] at he
    exact he
  · intro b hb
    rw [normPower]
    exact congrArg (fun v : Additive E => emb v * y^(2^n+1)) (hfixed (Additive.ofMul b) (halfway _ hb)).symm
  · intro b
    have hm : 2 ≤ m := Nat.pow_le_pow_right (by decide:0<2) hn
    have hbig : m+1 ≤ 2*m-1 := by omega
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hbig
    have hz : (∑ j ∈ Finset.range (2*m),σ^j)=0 := by
      have hs : 2*m=2^(n+1) := by dsimp [m]; rw [pow_succ,Nat.mul_comm]
      rw [hs,period_sum σ (n+1),←hs,hc,pow_add,nil,zero_mul]
    rw [normPower,hz,LinearMap.zero_apply,hy,mul_one]
    rfl

end MannPeriodic.TwoSplitLinear
end

noncomputable section
namespace MannPeriodic.TwoSplitActors
open Subgroup MannOdd.Transport MannOdd.RelativeCocycles
variable {P : Type} [Group P]

theorem normal_forms (E : Subgroup P) (y : P) (hc : E.IsComplement' (zpowers y)) (g : P) :
    ∃ e : E, ∃ n : ℤ, e.val*y^n = g := by
  obtain ⟨⟨e,⟨_,n,rfl⟩⟩,he⟩ := hc.2 g
  exact ⟨e,n,he⟩

theorem hom_ext {Q : Type*} [Group Q] (E : Subgroup P) (y : P)
    (hc : E.IsComplement' (zpowers y)) {f g : P →* Q}
    (hE : ∀ e : E, f e.val = g e.val) (hy : f y = g y) : f = g := by
  apply MonoidHom.ext
  intro v
  obtain ⟨e,n,rfl⟩ := normal_forms E y hc v
  rw [map_mul,map_mul,hE,map_zpow,map_zpow,hy]

theorem extend_hom (E : Subgroup P) [E.Normal] (y : P) (hc : E.IsComplement' (zpowers y))
    (S : MulAut E) (Y : P) (hY : Y^(orderOf y)=1)
    (hconj : SemiconjBy S (MulAut.conjNormal (H := E) y) (MulAut.conjNormal (H := E) Y)) :
    ∃ f : P →* P, f y=Y ∧ ∀ e : E, f e.val=(S e).val := by
  classical
  let φ : Multiplicative ℤ →* MulAut E := (MulAut.conjNormal (H := E)).comp (zpowersHom P y)
  let K := SemidirectProduct E (Multiplicative ℤ) φ
  let F : K →* P := SemidirectProduct.lift E.subtype (zpowersHom P y)
    (by intro z; ext w; rfl)
  let R : K →* P := SemidirectProduct.lift (E.subtype.comp S.toMonoidHom) (zpowersHom P Y)
    (by
      intro z
      apply MonoidHom.ext
      intro w
      have h := hconj.zpow_right z.toAdd
      rw [← map_zpow,← map_zpow] at h
      exact congrArg Subtype.val (DFunLike.congr_fun h w))
  have hf : Function.Surjective F := by
    intro g
    obtain ⟨w,n,he⟩ := normal_forms E y hc g
    exact ⟨⟨w,Multiplicative.ofAdd n⟩,he⟩
  have hk : F.ker ≤ R.ker := by
    rintro ⟨w,i⟩ hw
    change w.val*y^i.toAdd=1 at hw
    change (S w).val*Y^i.toAdd=1
    have hw1 : w.val=1 := disjoint_iff_inf_le.mp hc.disjoint
      (show w.val ∈ E ⊓ zpowers y from ⟨w.property,eq_inv_of_mul_eq_one_left hw ▸
        (zpowers y).inv_mem (zpow_mem_zpowers y i.toAdd)⟩)
    have hw' : w=1 := Subtype.ext hw1
    have hyi : y^i.toAdd=1 := by simpa [hw1] using! hw
    have hYi : Y^i.toAdd=1 := zpow_eq_one_iff_modEq.mpr
      ((zpow_eq_one_iff_modEq.mp hyi).of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hY)))
    simp [hw',hYi]
  let iso := QuotientGroup.quotientKerEquivOfSurjective F hf
  let f := (QuotientGroup.lift F.ker R hk).comp iso.symm.toMonoidHom
  have hw (w : E) (i : ℤ) : f (w.val*y^i)=(S w).val*Y^i := by
    let a : K := ⟨w,Multiplicative.ofAdd i⟩
    have he : iso ((QuotientGroup.mk' F.ker) a) = F a := rfl
    change (QuotientGroup.lift F.ker R hk) (iso.symm (F a)) = R a
    rw [← he,iso.symm_apply_apply]
    rfl
  exact ⟨f,by simpa using! hw 1 1,fun w => by simpa using! hw w 0⟩

theorem extend_involution (E : Subgroup P) [E.Normal] (y : P) (hc : E.IsComplement' (zpowers y))
    (S : MulAut E) (hS : Function.Involutive S) (Y : P) (hY : Y^(orderOf y)=1)
    (hconj : SemiconjBy S (MulAut.conjNormal (H := E) y) (MulAut.conjNormal (H := E) Y))
    (hYY : ∀ f : P →* P, f y=Y → (∀ e : E, f e.val=(S e).val) → f Y=y) :
    ∃ a : MulAut P, a^2=1 ∧ a y=Y ∧ ∀ e : E, a e.val=(S e).val := by
  obtain ⟨f,hy,hE⟩ := extend_hom E y hc S Y hY hconj
  have hff : Function.Involutive f := by
    have he : f.comp f = MonoidHom.id P := hom_ext E y hc (f := f.comp f) (g := MonoidHom.id P)
      (fun e => (congrArg f (hE e)).trans ((hE (S e)).trans (congrArg Subtype.val (hS e))))
      ((congrArg f hy).trans (hYY f hy hE))
    exact fun g => DFunLike.congr_fun he g
  let a : MulAut P := {toFun := f,invFun := f,left_inv := hff,right_inv := hff,map_mul' := f.map_mul}
  exact ⟨a,DFunLike.ext _ _ (fun g => (show a (a g)=g from hff g)),hy,hE⟩

end MannPeriodic.TwoSplitActors
end

noncomputable section
namespace MannPeriodic.TwoSwitchActors
open Subgroup MannOdd.Transport MannPeriodic.TwoSplitActors
variable {P : Type} [Group P]

private theorem aut_ext (E : Subgroup P) (y : P) (hc : E.IsComplement' (zpowers y))
    {a b : MulAut P} (hE : ∀e : E, a e.val=b e.val) (hy : a y=b y) : a=b :=
  DFunLike.ext _ _ (fun x => congrArg (fun f : P →* P => f x)
    (hom_ext E y hc (f := a.toMonoidHom) (g := b.toMonoidHom) hE hy))

private def quotientFixers (E : Subgroup P) [E.Normal] : Subgroup (MulAut P) where
  carrier := {a | ∀g, QuotientGroup.mk' E (a g) = QuotientGroup.mk' E g}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb g => (ha (b g)).trans (hb g)
  inv_mem' := fun {a} ha g => (by simpa only [MulEquiv.apply_symm_apply] using! (ha (a.symm g)).symm)

private theorem fixes_quotient (E : Subgroup P) [E.Normal] (y : P) (hc : E.IsComplement' (zpowers y))
    {a : MulAut P} (hE : ∀ e : E, a e.val ∈ E)
    (hy : QuotientGroup.mk' E (a y) = QuotientGroup.mk' E y) : a ∈ quotientFixers E := by
  let q := QuotientGroup.mk' E
  have h : q.comp a.toMonoidHom = q := hom_ext E y hc (f := q.comp a.toMonoidHom) (g := q)
    (fun e => ((QuotientGroup.eq_one_iff (a e.val)).mpr (hE e)).trans
      ((QuotientGroup.eq_one_iff e.val).mpr e.property).symm) hy
  exact fun t => DFunLike.congr_fun h t

private theorem translations (E W : Subgroup P) [E.Normal] (hE : IsElementaryAt 2 E)
    (y : P) (hc : E.IsComplement' (zpowers y))
    (period : ∀b : E, (b.val*y)^(orderOf y)=1) :
    ∃ τ : ↥(E⊓W) →* MulAut P, Function.Injective τ ∧
      (∀ b, τ b y=b.val*y) ∧ ∀ b (e : E), τ b e.val=e.val := by
  classical
  let T := E ⊓ W
  have exists_translation (b : T) :
      ∃ a : MulAut P, a^2=1 ∧ a y=b.val*y ∧ ∀ e : E, a e.val=e.val := by
    let b' : E := ⟨b.val,b.property.1⟩
    apply extend_involution E y hc (MulEquiv.refl E) (fun _ => rfl) _ (period b')
    · apply DFunLike.ext
      intro e
      apply Subtype.ext
      change y * e.val * y⁻¹ = (b.val*y)*e.val*(b.val*y)⁻¹
      have hbe := hE.2 _ b.property.1 _ ((MulAut.conjNormal (H := E) y) e).property
      change b.val * (y*e.val*y⁻¹) = (y*e.val*y⁻¹) * b.val at hbe
      calc
        _ = (y*e.val*y⁻¹)*b.val*b.val⁻¹ := by group
        _ = _ := by rw [←hbe]; group
    · intro f hy hf
      change f (b.val*y)=y
      rw [map_mul,hf b',hy]
      change b.val*(b.val*y)=y
      rw [←mul_assoc,←pow_two,hE.1 _ b.property.1,one_mul]
  choose α _ hαy hαE using exists_translation
  let τ : T →* MulAut P := {
    toFun := α
    map_one' := aut_ext E y hc (hαE 1) (by simpa using! hαy 1)
    map_mul' := fun b c => by
      apply aut_ext E y hc
      · intro e
        change α (b*c) e.val= α b (α c e.val)
        rw [hαE,hαE,hαE]
      · change α (b*c) y=α b (α c y)
        rw [hαy,hαy,map_mul,hαE b ⟨c.val,c.property.1⟩,hαy]
        change b.val*c.val*y=c.val*(b.val*y)
        rw [hE.2 _ b.property.1 _ c.property.1,mul_assoc] }
  refine ⟨τ,?_,hαy,hαE⟩
  intro b c he
  exact Subtype.ext (mul_right_cancel ((hαy b).symm.trans ((DFunLike.congr_fun he y).trans (hαy c))))

theorem independent_actors [Finite P] (E W : Subgroup P) [E.Normal]
    (hE : E ∈ MaximumElementaryAt 2 P) (hW : IsElementaryAt 2 W)
    (n : ℕ) (hn : 0<n) (y : P) (hc : E.IsComplement' (zpowers y))
    (hyord : orderOf y=2*2^n) (hmW : y^(2^n) ∈ W)
    (S : MulAut E) (hS : Function.Involutive S)
    (hconj : SemiconjBy S (MulAut.conjNormal (H := E) y) (MulAut.conjNormal (H := E) (y^(2^n+1))))
    (hnorm : ∀b : E, b.val ∈ W → (b.val*y)^(2^n+1)=(S b).val*y^(2^n+1))
    (hperiod : ∀b : E, (b.val*y)^(2*2^n)=1) :
    ∃ (F : Subgroup (MulAut P)) (γ β : MulAut P),
      IsElementaryAt 2 F ∧ Nat.card F = Nat.card ↥(E⊓W) ∧
      γ^2=1 ∧ β^2=1 ∧ γ ∉ F ∧ β ∉ F ⊔ zpowers γ ∧
      (∀a∈F, Commute γ a) ∧ (∀a∈F, Commute β a) ∧ Commute β γ := by
  classical
  let m := 2^n
  let T := E⊓W
  let q := QuotientGroup.mk' E
  have hm : 2 ≤ m := Nat.pow_le_pow_right (by decide : 0<2) hn
  have hy2m : y^(2*m)=1 := by rw [←hyord,pow_orderOf_eq_one]
  have hym2 : (y^m)^2=1 := by rw [←pow_mul,Nat.mul_comm,hy2m]
  have heven : 2 ∣ m := dvd_pow_self 2 hn.ne'
  have hmM : (y^(m+1))^m = y^m := by
    obtain ⟨d,hd⟩ := heven
    rw [←pow_mul,add_mul,one_mul, pow_add]
    have hh : y^(m*m)=1 := by
      have hnum : m*m=(2*m)*d := by nth_rw 2 [hd]; ring
      rw [hnum,pow_mul,hy2m,one_pow]
    rw [hh,one_mul]
  have fullpow : (y^(m+1))^(orderOf y)=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
  have power_switch : (y^(m+1))^(m+1)=y := by
    rw [pow_succ,hmM,pow_succ,←mul_assoc,←pow_add,show m+m=2*m by omega,hy2m,one_mul]
  obtain ⟨β,hβ2,hβy,hβE⟩ := extend_involution E y hc S hS (y^(m+1)) fullpow hconj
    (fun f hy _ => by rw [map_pow,hy,power_switch])
  obtain ⟨τ,injective,hτy,hτE⟩ := translations E W hE.1 y hc (fun b => hyord ▸ hperiod b)
  let F := τ.range
  let γ := MulAut.conj (y^m)
  have γy : γ y = y := by
    change y^m*y*(y^m)⁻¹=y
    rw [((Commute.refl y).pow_left m).eq,mul_assoc,mul_inv_cancel,mul_one]
  have γE (e : E) : γ e.val = ((MulAut.conjNormal (H := E) (y^m)) e).val := rfl
  have γb (b : T) : γ b.val=b.val := by
    change y^m*b.val*(y^m)⁻¹=b.val
    rw [hW.2 _ hmW _ b.property.2,mul_assoc,mul_inv_cancel,mul_one]
  have γ2 : γ^2=1 := by
    change (MulAut.conj (y^m))^2=1
    rw [←map_pow,hym2,map_one]
  have hnm : y^m ∉ E := by
    intro h
    have he : y^m=1 := disjoint_iff_inf_le.mp hc.disjoint
      (show y^m∈E ⊓ zpowers y from ⟨h,(zpowers y).pow_mem (mem_zpowers y) m⟩)
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [hyord] at hd
    have := Nat.le_of_dvd (Nat.two_pow_pos n) hd
    change 2*m ≤ m at this
    omega
  have γnot : γ ∉ F := by
    rintro ⟨b,hb⟩
    apply hnm
    apply MannOdd.StrictTransport.mem_maximum_of_commuting hE hym2
    intro e he
    apply mul_inv_eq_iff_eq_mul.mp
    exact (DFunLike.congr_fun hb e).symm.trans (hτE b ⟨e,he⟩)
  have τfix (b : T) : τ b ∈ quotientFixers E := by
    apply fixes_quotient E y hc (fun e => by rw [hτE]; exact e.property)
    rw [hτy,map_mul]
    exact (congrArg (· * q y) (show q b.val=1 from (QuotientGroup.eq_one_iff b.val).mpr b.property.1)).trans (one_mul _)
  have γfix : γ ∈ quotientFixers E := fixes_quotient E y hc
    (fun e => ((MulAut.conjNormal (H := E) (y^m)) e).property) (congrArg q γy)
  have βnot : β ∉ F⊔zpowers γ := by
    have hle : F⊔zpowers γ ≤ quotientFixers E :=
      sup_le (by rintro _ ⟨b,rfl⟩; exact τfix b) (zpowers_le.mpr γfix)
    intro hb
    have he := (hle hb) y
    change q (β y) = q y at he
    rw [hβy,pow_succ,map_mul,mul_eq_right] at he
    exact hnm ((QuotientGroup.eq_one_iff _).mp he)
  have γτ (b : T) : Commute γ (τ b) := by
    apply aut_ext E y hc
    · intro e
      change γ (τ b e.val)=τ b (γ e.val)
      rw [hτE,γE,hτE]
    · change γ (τ b y)=τ b (γ y)
      rw [hτy,map_mul,γy,γb,hτy]
  have βτ (b : T) : Commute β (τ b) := by
    apply aut_ext E y hc
    · intro e
      change β (τ b e.val)=τ b (β e.val)
      rw [hτE,hβE,hτE]
    · change β (τ b y)=τ b (β y)
      rw [hτy,map_mul,hβE ⟨b.val,b.property.1⟩,hβy,map_pow,hτy,hnorm ⟨b.val,b.property.1⟩ b.property.2]
  have βγ : Commute β γ := by
    apply DFunLike.ext
    intro g
    change β (y^m*g*(y^m)⁻¹)=(y^m)*β g*(y^m)⁻¹
    rw [map_mul,map_mul,map_inv,map_pow,hβy,hmM]
  have hF : IsElementaryAt 2 F := by
    constructor
    · rintro _ ⟨b,rfl⟩
      rw [←map_pow,show b^2=1 from Subtype.ext (hE.1.1 _ b.property.1),map_one]
    · rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩
      rw [←map_mul,←map_mul,show b*c=c*b from Subtype.ext (hE.1.2 _ b.property.1 _ c.property.1)]
  refine ⟨F,γ,β,hF,(Nat.card_congr (Equiv.ofInjective τ injective)).symm,γ2,hβ2,γnot,βnot,?_,?_,βγ⟩
  · rintro _ ⟨b,rfl⟩; exact γτ b
  · rintro _ ⟨b,rfl⟩; exact βτ b

end MannPeriodic.TwoSwitchActors
end

namespace MannPeriodic.TwoMovingExclusion
open Subgroup MannOdd.Transport MannOdd.RelativeCocycles
variable {P : Type} [Group P] [Finite P]

theorem no_normal_outside (hP : IsPGroup 2 P) (cap : RankCap 2 P)
    (E W : Subgroup P) [E.Normal] [W.Normal]
    (hE : E ∈ MaximumElementaryAt 2 P) (hW : W ∈ MaximumElementaryAt 2 P)
    (hw : W ≤ frattini P) (hout : ¬ E ≤ frattini P)
    (hhead : Nat.card (P ⧸ frattini P) = 4) (htrace : (E ⊓ W).relIndex E = 2) : False := by
  obtain ⟨n,y,hn,_,_,hord,hmW,hcomp⟩ :=
    TwoMovingSplit.cyclic_complement_of_inside_maximum hP E W hE hW hw hout hhead htrace
  obtain ⟨S,hS,hc,hsnorm,hpn⟩ := TwoSplitLinear.coefficient_switch E W hE.1 hW.1 htrace n hn y
    (hord ▸ pow_orderOf_eq_one y) hmW
  obtain ⟨F,γ,β,hF,hcard,hγ,hβ,hγo,hβo,hγc,hβc,hβγ⟩ :=
    TwoSwitchActors.independent_actors E W hE hW.1 n hn y hcomp hord hmW S hS hc hsnorm hpn
  obtain ⟨K,hK,hlarge⟩ :=
    DirectFactors.quadruple_by_involutions F hF γ β hγ hβ hγc hβc hβγ hγo hβo
  rw [hcard] at hlarge
  have bound := cap E hE K hK
  let T := E ⊓ W
  have htracecard : 2 * Nat.card T = Nat.card E := by
    have c := (T.subgroupOf E).index_mul_card
    rw [show (T.subgroupOf E).index=2 from htrace,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show T ≤ E from inf_le_left)).toEquiv] at c
    exact c
  have hpos : 0 < Nat.card T := Nat.card_pos
  change 4*Nat.card T ≤ Nat.card K at hlarge
  omega

theorem no_moving_maximum (hP : IsPGroup 2 P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) 2 ≤ frattini P) (cap : RankCap 2 P)
    (T : MaximumElementaryAt 2 P)
    (hmoving : ∃x ∈ T.val, ∃ b : elementaryCenter (frattini P) 2, ¬ Commute x (b : P))
    (inside : ∀ E ∈ MaximumElementaryAt 2 P, E ≤ frattini P →
      ∀ F ∈ MaximumElementaryAt 2 P, F ≤ frattini P → E=F) : False := by
  let E := T.val
  let B := elementaryCenter (frattini P) 2
  let W := B ⊔ (E ⊓ frattini P)
  have hE : E ∈ MaximumElementaryAt 2 P := T.property
  obtain ⟨x,hx,b,hxb⟩ := hmoving
  have hxΦ : x ∉ frattini P := fun h => hxb ((b.property.2.1 _ h).symm)
  have ho : ¬ E ≤ frattini P := fun h => hxΦ (h hx)
  have hmiss : ¬B ≤ E := fun h => hxb (hE.1.2 _ hx _ (h b.property))
  have hdiv := FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hSoc cap E hE
  have hW : W ∈ MaximumElementaryAt 2 P := MannTwo.MovingMaximum.inside_replacement
    (frattini P) E hE (Nat.le_of_dvd (by decide:0<2) hdiv) (fun _ => hmiss)
  have hw : W ≤ frattini P := sup_le (elementaryCenter_le _ _) inf_le_right
  letI : W.Characteristic := Subgroup.characteristic_iff_map_eq.mpr fun α =>
    inside _ (maximum_map α hW) ((Subgroup.map_mono hw).trans
      (Subgroup.characteristic_iff_map_eq.mp (inferInstance : (frattini P).Characteristic) α).le) W hW hw
  have hmoving' : ∃x ∈ T.val, ∃ b : elementaryCenter (frattini P) 2, ¬ Commute x (b : P) :=
    ⟨x,hx,b,hxb⟩
  letI : E.Characteristic := TwoMovingClosure.characteristic_outside_of_moving hP hSoc cap T
    hmoving' inside hE ho
  have hhead := TwoMovingLine.frattini_quotient_card_four hP hSoc cap T hmoving'
  have heq : E ⊓ W = E ⊓ frattini P := le_antisymm
    (inf_le_inf_left _ hw) (le_inf inf_le_left le_sup_right)
  have hi : (E⊓W).relIndex E=2 := by
    let π := QuotientGroup.mk' (frattini P)
    have hker : π.ker = frattini P := QuotientGroup.ker_mk' _
    have hne : E.map π ≠ ⊥ := fun hh => ho (((Subgroup.map_eq_bot_iff E).mp hh).trans hker.le)
    rw [heq,inf_relIndex_left,← hker,relIndex_ker]
    exact ((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left fun h => hne ((E.map π).eq_bot_of_card_eq h)
  exact no_normal_outside hP cap E W hE hW hw ho hhead hi

end MannPeriodic.TwoMovingExclusion

namespace MannPeriodic.CentralProductActors
open Subgroup MannOdd MannOdd.Transport

theorem extend {P : Type*} [Group P] (D K : Subgroup P)
    (hc : D ≤ centralizer (K : Set P)) (hg : D ⊔ K = ⊤)
    (A : Subgroup (MulAut D)) (B : Subgroup (MulAut K))
    (hA : ∀ a : A, ∀ d : D, d.val ∈ K → a.val d = d)
    (hB : ∀ b : B, ∀ k : K, k.val ∈ D → b.val k = k) :
    ∃ f : A × B →* MulAut P, Function.Injective f ∧
      ∀ (u : A × B) (d : D) (k : K), f u (d.val * k.val) =
        (u.1.val d : P) * (u.2.val k : P) := by
  let c (d : D) (k : K) : Commute (D.subtype d) (K.subtype k) :=
    (mem_centralizer_iff.mp (hc d.property) k.val k.property).symm
  let m := D.subtype.noncommCoprod K.subtype c
  have hs : Function.Surjective m := by
    apply MonoidHom.range_eq_top.mp
    rwa [MonoidHom.noncommCoprod_range,range_subtype,range_subtype]
  let e := QuotientGroup.quotientKerEquivOfSurjective m hs
  let act (u : A × B) : MulAut (D × K) := u.1.val.prodCongr u.2.val
  have hker (u : A × B) (v : D × K) (hv : v ∈ m.ker) : act u v = v := by
    change v.1.val * v.2.val = 1 at hv
    have eq : v.1.val = v.2.val⁻¹ := eq_inv_of_mul_eq_one_left hv
    exact Prod.ext (hA _ _ (eq ▸ K.inv_mem v.2.property))
      (hB _ _ (D.inv_mem_iff.mp (eq ▸ v.1.property)))
  have hmap (u : A × B) : m.ker.map (act u).toMonoidHom = m.ker := by
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact (hker u v hv).symm ▸ hv
    · intro v hv
      exact ⟨v,hv,hker u v hv⟩
  let F (u : A × B) : MulAut P := (e.symm.trans
    (QuotientGroup.congr m.ker m.ker (act u) (hmap u))).trans e
  have hF (u : A × B) (v : D × K) : F u (m v) = m (act u v) := by
    have he (x : D × K) : e (QuotientGroup.mk' m.ker x) = m x := rfl
    change e ((QuotientGroup.congr m.ker m.ker (act u) (hmap u)) (e.symm (m v))) = _
    erw [← he v, e.symm_apply_apply, QuotientGroup.congr_mk', he]
  let f : A × B →* MulAut P := {
    toFun := F
    map_one' := by
      apply MulEquiv.ext
      intro x
      obtain ⟨v,rfl⟩ := hs x
      exact hF 1 v
    map_mul' := by
      intro u w
      apply MulEquiv.ext
      intro x
      obtain ⟨v,rfl⟩ := hs x
      change F (u*w) (m v) = F u (F w (m v))
      rw [hF,hF,hF]
      rfl }
  have hformula (u : A × B) (d : D) (k : K) : f u (d.val * k.val) =
      (u.1.val d : P) * (u.2.val k : P) := hF u (d,k)
  refine ⟨f,?_,hformula⟩
  intro a b hab
  apply Prod.ext
  · apply Subtype.ext
    apply MulEquiv.ext
    intro d
    apply Subtype.ext
    have h := congrArg (fun j : MulAut P => j (d.val * (1 : K).val)) hab
    change f a (d.val * (1 : K).val) = f b (d.val * (1 : K).val) at h
    rw [hformula,hformula] at h
    simpa only [map_one,coe_one,mul_one] using! h
  · apply Subtype.ext
    apply MulEquiv.ext
    intro k
    apply Subtype.ext
    have h := congrArg (fun j : MulAut P => j ((1 : D).val * k.val)) hab
    change f a ((1 : D).val * k.val) = f b ((1 : D).val * k.val) at h
    rw [hformula,hformula] at h
    simpa only [map_one,coe_one,one_mul] using! h

theorem actor_order {p : ℕ} {P : Type*} [Group P] [Finite P] (D K : Subgroup P)
    (hc : D ≤ centralizer (K : Set P)) (hg : D ⊔ K = ⊤)
    (A : Subgroup (MulAut D)) (B : Subgroup (MulAut K))
    (heA : IsElementaryAt p A) (heB : IsElementaryAt p B)
    (hA : ∀ a : A, ∀ d : D, d.val ∈ K → a.val d = d)
    (hB : ∀ b : B, ∀ k : K, k.val ∈ D → b.val k = k) :
    Nat.card A * Nat.card B ≤ maximumOrder p (MulAut P) := by
  obtain ⟨f,hi,_⟩ := extend D K hc hg A B hA hB
  have he : IsElementaryAt p (⊤ : Subgroup (A × B)) := by
    constructor
    · intro x _
      exact Prod.ext (Subtype.ext (heA.1 _ x.1.property)) (Subtype.ext (heB.1 _ x.2.property))
    · intro x _ y _
      exact Prod.ext (Subtype.ext (heA.2 _ x.1.property _ y.1.property))
        (Subtype.ext (heB.2 _ x.2.property _ y.2.property))
  have hr := elementary_map f he
  rw [← MonoidHom.range_eq_map] at hr
  rw [← Nat.card_prod, Nat.card_congr (MonoidHom.ofInjective hi).toEquiv]
  exact elementary_card_le hr

end MannPeriodic.CentralProductActors

namespace MannOdd.TwoLineCoordinates
open Subgroup LineLifting
variable {p : ℕ} [hp : Fact p.Prime]

private theorem disjoint_prime {K : Type*} [Group K] [Finite K] (H L : Subgroup K)
    (hcH : Nat.card H = p) (hcL : Nat.card L = p) (hne : H ≠ L) : Disjoint H L := by
  letI : Fact (Nat.card H).Prime := ⟨hcH.symm ▸ hp.out⟩
  have hn : L.subgroupOf H ≠ ⊤ := by
    intro h
    apply hne
    refine eq_of_le_of_card_ge (fun x hx => ?_) (hcL.le.trans hcH.ge)
    exact (show (⟨x,hx⟩ : H) ∈ L.subgroupOf H from h ▸ mem_top _)
  have hb := (L.subgroupOf H).eq_bot_or_eq_top_of_prime_card.resolve_right hn
  apply Subgroup.disjoint_def.mpr
  intro x hx hy
  have h : (⟨x,hx⟩ : H) ∈ L.subgroupOf H := hy
  rw [hb] at h
  exact congrArg Subtype.val (show (⟨x,hx⟩ : H) = 1 from h)

variable {P : Type} [Group P] [Finite P]

theorem frattini_two_lines (hP : IsPGroup p P) (L₁ L₂ : Subgroup (P ⧸ frattini P))
    (hc₁ : Nat.card L₁ = p) (hc₂ : Nat.card L₂ = p) (hne : L₁ ≠ L₂) :
    ∃ C : Submodule (ZMod p) (Additive (PeriodicAutomorphismSequences.Elementary.modPAbelianization p P)),
      ∃ e : (Line p × (Line p × Multiplicative C)) ≃* (P ⧸ frattini P),
        L₁ = (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Line p × Multiplicative C))).range ∧
        L₂ = (e.toMonoidHom.comp ((MonoidHom.inr (Line p) (Line p × Multiplicative C)).comp
          (MonoidHom.inl (Line p) (Multiplicative C)))).range := by
  let V := PeriodicAutomorphismSequences.Elementary.modPAbelianization p P
  let η := frattiniQuotientEquiv hP
  let u : Line p ≃* L₁ := mulEquivOfPrimeCardEq (Nat.card_zmod p) hc₁
  let v : Line p ≃* L₂ := mulEquivOfPrimeCardEq (Nat.card_zmod p) hc₂
  let j := η.toMonoidHom.comp (L₁.subtype.comp u.toMonoidHom)
  let k := η.toMonoidHom.comp (L₂.subtype.comp v.toMonoidHom)
  let f := j.noncommCoprod k fun x y => Commute.all (j x) (k y)
  have hf : Function.Injective f := by
    apply (MonoidHom.noncommCoprod_injective _ _ _).mpr
    refine ⟨η.injective.comp (Subtype.val_injective.comp u.injective),
      η.injective.comp (Subtype.val_injective.comp v.injective), ?_⟩
    apply Subgroup.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have hxy : (v y : P ⧸ frattini P) = (u x : P ⧸ frattini P) := η.injective hy
    have he := Subgroup.disjoint_def.mp (disjoint_prime L₁ L₂ hc₁ hc₂ hne)
      (u x).property (hxy ▸ (v y).property)
    exact (congrArg η he).trans η.map_one
  let iso := Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule p (M := Additive V))
  obtain ⟨C,hC⟩ := (iso f.range).exists_isCompl
  have hc : IsCompl f.range (iso.symm C) := iso.isCompl_iff.mpr (by simpa using! hC)
  let i : Multiplicative C →* V := {
    toFun := fun w => Additive.toMul w.toAdd.val
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hi : i.range = iso.symm C := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      exact w.toAdd.property
    · intro hx
      exact ⟨Multiplicative.ofAdd (⟨Additive.ofMul x,hx⟩ : C),rfl⟩
  let g := f.noncommCoprod i fun a c => Commute.all (f a) (i c)
  have hg : Function.Bijective g := by
    constructor
    · apply (MonoidHom.noncommCoprod_injective _ _ _).mpr
      refine ⟨hf, ?_, hi.symm ▸ hc.disjoint⟩
      intro x y he
      exact (show x.toAdd = y.toAdd from Subtype.ext he)
    · apply MonoidHom.range_eq_top.mp
      simp only [g, MonoidHom.noncommCoprod_range, hi, hc.sup_eq_top]
  let assoc : (Line p × Line p) × Multiplicative C ≃* Line p × (Line p × Multiplicative C) :=
    MulEquiv.prodAssoc
  let e := (assoc.symm.trans
    (MulEquiv.ofBijective g hg)).trans η.symm
  have ha (a : Line p) : e (a,(1,1)) = (u a : P ⧸ frattini P) := by
    change η.symm ((j a * k 1) * i 1) = _
    rw [map_one, map_one, mul_one, mul_one]
    exact η.symm_apply_apply _
  have hb (a : Line p) : e (1,(a,1)) = (v a : P ⧸ frattini P) := by
    change η.symm ((j 1 * k a) * i 1) = _
    rw [map_one, map_one, one_mul, mul_one]
    exact η.symm_apply_apply _
  refine ⟨C,e,?_,?_⟩
  · ext x
    constructor
    · intro hx
      exact ⟨u.symm ⟨x,hx⟩, (ha _).trans (congrArg Subtype.val (u.apply_symm_apply ⟨x,hx⟩))⟩
    · rintro ⟨a,rfl⟩
      change e (a,(1,1)) ∈ L₁
      rw [ha]
      exact (u a).property
  · ext x
    constructor
    · intro hx
      exact ⟨v.symm ⟨x,hx⟩, (hb _).trans (congrArg Subtype.val (v.apply_symm_apply ⟨x,hx⟩))⟩
    · rintro ⟨a,rfl⟩
      change e (1,(a,1)) ∈ L₂
      rw [hb]
      exact (v a).property

end MannOdd.TwoLineCoordinates

noncomputable section
open CategoryTheory Module groupCohomology
open MannOdd.Restriction MannOdd.LineLifting MannOdd.RelativeCocycles
open MannOdd.FrattiniLineModule MannOdd.LineImplementers MannOdd.Transport
open MannOdd.LineComparison MannOdd.RepReindex
open MannOdd
namespace MannPeriodic.LineUniqueness
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [AddCommGroup C] [Module (ZMod p) C]
variable {P : Type} [Group P] [Finite P]

private abbrev Dom (p : ℕ) (C : Type) := Line p × (Line p × Multiplicative C)

private def unpack : Multiplicative (ZMod p × C) ≃* (Line p × Multiplicative C) where
  toFun x := (Multiplicative.ofAdd x.toAdd.1,Multiplicative.ofAdd x.toAdd.2)
  invFun x := Multiplicative.ofAdd (x.1.toAdd,x.2.toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def swapLines : Dom p C ≃* Dom p C where
  toFun x := (x.2.1,(x.1,x.2.2))
  invFun x := (x.2.1,(x.1,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (e : Dom p C ≃* (P ⧸ frattini P))

private def chart : (Line p × Multiplicative (ZMod p × C)) ≃* (P ⧸ frattini P) :=
  ((MulEquiv.refl (Line p)).prodCongr unpack).trans e

private def first : Line p →* (P ⧸ frattini P) :=
  e.toMonoidHom.comp (MonoidHom.inl _ _)

private def second : Line p →* (P ⧸ frattini P) :=
  e.toMonoidHom.comp ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _))

private def tail : Multiplicative C →* (P ⧸ frattini P) :=
  e.toMonoidHom.comp ((MonoidHom.inr _ _).comp (MonoidHom.inr _ _))

private abbrev core := restrictRep (tail e) (relativeRepresentation (frattini P) p)

omit [Finite P] in
private theorem line_trivial {T : Subgroup P} (hT : T ∈ MaximumElementaryAt p P)
    (hB : elementaryCenter (frattini P) p ≤ T) {l : Line p →* (P ⧸ frattini P)}
    (hl : T.map (QuotientGroup.mk' (frattini P)) = l.range) (r : Line p)
    (v : relativeRepresentation (frattini P) p) :
    (relativeRepresentation (frattini P) p).ρ (l r) v = v := by
  have hr : l r ∈ T.map (QuotientGroup.mk' (frattini P)) := hl ▸ ⟨r,rfl⟩
  obtain ⟨g,hg,hq⟩ := hr
  let b : elementaryCenter (frattini P) p := Additive.toMul v
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [← hq]
  change g * b.val * g⁻¹ = b.val
  rw [hT.1.2 _ hg _ (hB b.property)]
  simp [mul_assoc]

private abbrev complementRep := restrictRep (MonoidHom.inr (Line p) (Multiplicative (ZMod p × C)))
  (fixedLineRep (frattiniCoefficients (chart e)))

set_option maxHeartbeats 300000 in
private theorem cohom_rank [FiniteDimensional (ZMod p) C]
    (hfirst : ∀ r v, (relativeRepresentation (frattini P) p).ρ (first e r) v = v)
    (hsecond : ∀ r v, (relativeRepresentation (frattini P) p).ρ (second e r) v = v) :
    finrank (ZMod p) (H1 (complementRep e)) =
      finrank (ZMod p) (core e).ρ.invariants + finrank (ZMod p) (H1 (core e)) := by
  let A := relativeRepresentation (frattini P) p
  let B := frattiniCoefficients (chart e)
  let W := fixedLineRep B
  let S := Multiplicative (ZMod p × C)
  let R := restrictRep (MonoidHom.inr (Line p) S) W
  haveI : Finite (Multiplicative C) := Module.finite_of_finite (ZMod p) (M := C)
  haveI : Finite S := Module.finite_of_finite (ZMod p) (M := ZMod p × C)
  haveI : Finite B := inferInstanceAs (Finite (relativeRepresentation (frattini P) p))
  haveI : Finite R := Finite.of_injective (fun w : R => (w.1 : B)) Subtype.val_injective
  haveI : Finite (core e) := inferInstanceAs (Finite (relativeRepresentation (frattini P) p))
  haveI : Finite (inflateLine (core e)) := inferInstanceAs (Finite (relativeRepresentation (frattini P) p))
  let f : R ≃ₗ[ZMod p] inflateLine (core e) :=
    LinearEquiv.ofBijective (fixedLine B).subtype ⟨Subtype.val_injective, fun v =>
      ⟨⟨v, fun r => hfirst r v⟩, rfl⟩⟩
  have equivariance (s : S) (w : R) :
      f (R.ρ s w) = (inflateLine (core e)).ρ (unpack s) (f w) := by
    let r : Line p := (unpack s).1
    let t : Multiplicative C := (unpack s).2
    have split : e (1,(r,t)) = second e r * tail e t := by
      change e (1,(r,t)) = e (1,(r,1)) * e (1,(1,t))
      rw [← map_mul]
      exact congrArg e (Prod.ext (one_mul _).symm (Prod.ext (mul_one _).symm (one_mul _).symm))
    change A.ρ (e (1,(r,t))) w.1 = A.ρ (tail e t) w.1
    rw [split, map_mul]
    exact hsecond r _
  haveI : FiniteDimensional (ZMod p) R := Module.Finite.of_finite
  haveI : FiniteDimensional (ZMod p) (core e) := Module.Finite.of_finite
  haveI : FiniteDimensional (ZMod p) (inflateLine (core e)) := Module.Finite.of_finite
  have he := H1_finrank_eq (unpack (p := p) (C := C)) R (inflateLine (core e)) f equivariance
  exact he.trans (product_H1_finrank (p := p) (S := Multiplicative C) (core e))

omit [Module (ZMod p) C] in
private theorem invariant_nonzero [Nontrivial P] (hP : IsPGroup p P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P) : 0 < finrank (ZMod p) (core e).ρ.invariants := by
  letI := hP.center_nontrivial
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p
    ((hP.to_subgroup (Subgroup.center P)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  have hzp : z.val ^ p = 1 := congrArg Subtype.val (hz ▸ pow_orderOf_eq_one z)
  have hcent (g : P) : Commute z.val g := (Subgroup.mem_center_iff.mp z.property g).symm
  have hU : z.val ∈ elementaryCenter (⊤ : Subgroup P) p :=
    ⟨Subgroup.mem_top _, fun g _ => hcent g, hzp⟩
  let b : elementaryCenter (frattini P) p := ⟨z.val, hSoc hU, fun g _ => hcent g, hzp⟩
  let v : (core e).ρ.invariants := ⟨Additive.ofMul b, fun t => by
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (frattini P) (tail e t)
    change quotientAction (frattini P) p (tail e t) b = b
    rw [← hg]
    apply Subtype.ext
    change g * z.val * g⁻¹ = z.val
    rw [(hcent g).symm.eq]
    simp [mul_assoc]⟩
  haveI : Finite (core e) := inferInstanceAs (Finite (relativeRepresentation (frattini P) p))
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨v, fun hv => ?_⟩
  have he : z.val = 1 := congrArg (fun a : (core e).ρ.invariants =>
    (Additive.toMul a.val : elementaryCenter (frattini P) p).val) hv
  have hz1 : z = 1 := Subtype.ext he
  exact hp.out.ne_one (hz.symm.trans (by rw [hz1, orderOf_one]))

private def pairMap : P ⧸ frattini P →* Multiplicative (ZMod p × ZMod p) where
  toFun q := Multiplicative.ofAdd ((e.symm q).1.toAdd,(e.symm q).2.1.toAdd)
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

private def tailKerEquiv : Multiplicative C ≃* (pairMap e).ker where
  toFun t := ⟨e (1,(1,t)), by
    change Multiplicative.ofAdd ((e.symm (e _)).1.toAdd,(e.symm (e _)).2.1.toAdd) = 1
    rw [e.symm_apply_apply]; rfl⟩
  invFun x := (e.symm x.val).2.2
  left_inv t := by
    change (e.symm (e (1,(1,t)))).2.2 = t
    rw [e.symm_apply_apply]
  right_inv x := by
    have h := x.property
    change Multiplicative.ofAdd ((e.symm x.val).1.toAdd,(e.symm x.val).2.1.toAdd) = 1 at h
    have h1 : (e.symm x.val).1 = 1 := congrArg (fun z : Multiplicative (ZMod p × ZMod p) => z.toAdd.1) h
    have h2 : (e.symm x.val).2.1 = 1 := congrArg (fun z : Multiplicative (ZMod p × ZMod p) => z.toAdd.2) h
    apply Subtype.ext
    change e (1,(1,(e.symm x.val).2.2)) = x.val
    have hdecomp : ((1,(1,(e.symm x.val).2.2)) : Dom p C) = e.symm x.val :=
      Prod.ext h1.symm (Prod.ext h2.symm rfl)
    exact (congrArg e hdecomp).trans (e.apply_symm_apply x.val)
  map_mul' a b := Subtype.ext ((congrArg e
    (Prod.ext (one_mul _).symm (Prod.ext (one_mul _).symm rfl) :
      ((1,(1,a*b)) : Dom p C) = (1,(1,a))*(1,(1,b)))).trans (map_mul e _ _))

private theorem ker_H1 [FiniteDimensional (ZMod p) C] :
    finrank (ZMod p) (H1 (restrictRep (pairMap e).ker.subtype (relativeRepresentation (frattini P) p))) =
      finrank (ZMod p) (H1 (core e)) := by
  let R := restrictRep (pairMap e).ker.subtype (relativeRepresentation (frattini P) p)
  haveI : Finite (Multiplicative C) := Module.finite_of_finite (ZMod p) (M := C)
  haveI : Finite (core e) := inferInstanceAs (Finite (relativeRepresentation (frattini P) p))
  haveI : Finite R := inferInstanceAs (Finite (relativeRepresentation (frattini P) p))
  exact (H1_finrank_eq (tailKerEquiv e) (core e) R (LinearEquiv.refl _ _) (fun _ _ => rfl)).symm

private theorem standard_pair_independent : LinearIndependent (ZMod p)
    ![((1 : ZMod p),(0 : ZMod p)),((0 : ZMod p),(1 : ZMod p))] := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  rw [Fin.sum_univ_two] at hf
  fin_cases i
  · have h := congrArg Prod.fst hf
    change f 0 * 1 + f 1 * 0 = 0 at h
    simpa using! h
  · have h := congrArg Prod.snd hf
    change f 0 * 0 + f 1 * 1 = 0 at h
    simpa using! h

omit [Module (ZMod p) C] in

private theorem center_cyclic_of_core_rank_one (hP : IsPGroup p P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P)
    (hcore : finrank (ZMod p) (core e).ρ.invariants = 1) : IsCyclic (Subgroup.center P) := by
  let U := elementaryCenter (⊤ : Subgroup P) p
  let f (u : U) : (core e).ρ.invariants := by
    let b : elementaryCenter (frattini P) p :=
      ⟨u.val, hSoc u.property, fun t _ => u.property.2.1 t (Subgroup.mem_top t), u.property.2.2⟩
    refine ⟨Additive.ofMul b, fun t => ?_⟩
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (frattini P) (tail e t)
    change quotientAction (frattini P) p (tail e t) b = b
    rw [← hg]
    apply Subtype.ext
    change g * u.val * g⁻¹ = u.val
    rw [(u.property.2.1 g (Subgroup.mem_top g)).symm.eq, mul_assoc, mul_inv_cancel, mul_one]
  have hf : Function.Injective f := fun a b hab => Subtype.ext
    (congrArg (fun t : (core e).ρ.invariants => (Additive.toMul t.val : elementaryCenter (frattini P) p).val) hab)
  haveI : Finite (core e) := inferInstanceAs (Finite (relativeRepresentation (frattini P) p))
  have hle := Nat.card_le_card_of_injective f hf
  have hcount : Nat.card (core e).ρ.invariants = p := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hcore, pow_one]
  rw [hcount] at hle
  let Z := Subgroup.center P
  let φ := (powMonoidHom p : Z →* Z)
  have hkin : Nat.card φ.ker ≤ p :=
    (Nat.card_congr (ScalarShears.elementaryTopEquivTorsion P p)).symm.trans_le hle
  have h1 := φ.ker.card_mul_index
  rw [Subgroup.index_ker] at h1
  have h2 := φ.range.index_mul_card
  have eqk := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := φ.range)) (h2.trans h1.symm)
  change Nat.card (Z ⧸ φ.range) = Nat.card φ.ker at eqk
  have hq := eqk.trans_le hkin
  have hpq := ((hP.to_subgroup Z).to_quotient φ.range).card_eq_or_dvd
  haveI : IsCyclic (Z ⧸ φ.range) := by
    rcases hpq with htriv | hdiv
    · letI : Subsingleton (Z ⧸ φ.range) := (Nat.card_eq_one_iff_unique.mp htriv).1
      infer_instance
    · exact isCyclic_of_prime_card (le_antisymm hq (Nat.le_of_dvd Nat.card_pos hdiv))
  exact PeriodicAutomorphismSequences.Elementary.isCyclic_of_cyclic_pow_quotient p (hP.to_subgroup Z)

private theorem first_lift_for_fixed_axes [Nontrivial P] [FiniteDimensional (ZMod p) C]
    (hP : IsPGroup p P) (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P) (cap : RankCap p P)
    (T T' : Subgroup P) (hT : T ∈ MaximumElementaryAt p P) (hT' : T' ∈ MaximumElementaryAt p P)
    (hB : elementaryCenter (frattini P) p ≤ T) (hB' : elementaryCenter (frattini P) p ≤ T')
    (h1 : T.map (QuotientGroup.mk' (frattini P)) = (first e).range)
    (h2 : T'.map (QuotientGroup.mk' (frattini P)) = (second e).range) :
    IsCyclic (Subgroup.center P) ∧ finrank (ZMod p) (H1 (core e)) = 0 ∧
      ∃ x : P, x ^ p = 1 ∧ (∀ a ∈ frattini P, Commute x a) ∧
        QuotientGroup.mk' (frattini P) x = e (Multiplicative.ofAdd 1,(1,1)) := by
  have hfirst := line_trivial hT hB h1
  have hsecond := line_trivial hT' hB' h2
  have rank := cohom_rank e hfirst hsecond
  have pos := invariant_nonzero e hP hSoc
  have him : T.map (QuotientGroup.mk' (frattini P)) =
      ((chart e).toMonoidHom.comp (MonoidHom.inl (Line p) (Multiplicative (ZMod p × C)))).range := h1
  have he := MannPeriodic.LineComparison.complement_H1_rank_le_one_of_socle_le (chart e) hP hSoc cap T hT him
  change finrank (ZMod p) (H1 (complementRep e)) ≤ 1 at he
  have hpos : 0 < finrank (ZMod p) (H1 (complementRep e)) := by omega
  refine ⟨center_cyclic_of_core_rank_one e hP hSoc (by omega), by omega, ?_⟩
  obtain ⟨x, _, hx, hc, hq⟩ := MannPeriodic.LineComparison.exists_generator_lift_of_complement_H1_pos_of_socle_le (chart e)
    hP hSoc cap T hT him hpos (Multiplicative.ofAdd 1)
  exact ⟨x,hx,hc,hq⟩

private theorem first_lift_and_vanishing [Nontrivial P] [FiniteDimensional (ZMod p) C]
    (hodd : 2 < p) (hP : IsPGroup p P) (hAut : IsPGroup p (MulAut P)) (cap : RankCap p P)
    (T T' : Subgroup P) (hT : T ∈ MaximumElementaryAt p P) (hT' : T' ∈ MaximumElementaryAt p P)
    (h1 : T.map (QuotientGroup.mk' (frattini P)) = (first e).range)
    (h2 : T'.map (QuotientGroup.mk' (frattini P)) = (second e).range) :
    finrank (ZMod p) (H1 (core e)) = 0 ∧
      ∃ x : P, x ^ p = 1 ∧ (∀ a ∈ frattini P, Commute x a) ∧
        QuotientGroup.mk' (frattini P) x = e (Multiplicative.ofAdd 1,(1,1)) :=
  (first_lift_for_fixed_axes e hP (elementaryCenter_le_frattini (by omega : p ≠ 2) hP hAut) cap T T' hT hT'
    (MannPeriodic.LineComparison.frattiniCenter_le_every_maximum hodd hP hAut cap T hT)
    (MannPeriodic.LineComparison.frattiniCenter_le_every_maximum hodd hP hAut cap T' hT') h1 h2).2

omit [Module (ZMod p) C] [Finite P] in
private theorem pairMap_apply (a b : Line p) (t : Multiplicative C) :
    pairMap e (e (a,(b,t))) = Multiplicative.ofAdd (a.toAdd,b.toAdd) := by
  change Multiplicative.ofAdd ((e.symm (e _)).1.toAdd,(e.symm (e _)).2.1.toAdd) = _
  rw [e.symm_apply_apply]

theorem normalized_fixed_axes_with_cyclic_center [Nontrivial P] (hP : IsPGroup p P)
    (hSoc : elementaryCenter (⊤ : Subgroup P) p ≤ frattini P) (cap : RankCap p P)
    (T T' : Subgroup P) (hT : T ∈ MaximumElementaryAt p P) (hT' : T' ∈ MaximumElementaryAt p P)
    (hB : elementaryCenter (frattini P) p ≤ T) (hB' : elementaryCenter (frattini P) p ≤ T')
    (hn : T.map (QuotientGroup.mk' (frattini P)) ≠ ⊥)
    (hn' : T'.map (QuotientGroup.mk' (frattini P)) ≠ ⊥)
    (hne : T.map (QuotientGroup.mk' (frattini P)) ≠ T'.map (QuotientGroup.mk' (frattini P))) :
    IsCyclic (Subgroup.center P) ∧ ∃ (π : P →* Multiplicative (ZMod p × ZMod p)) (x y : P),
      Function.Surjective π ∧ frattini P ≤ π.ker ∧ x ^ p = 1 ∧ y ^ p = 1 ∧
      π x = Multiplicative.ofAdd (1,0) ∧ π y = Multiplicative.ofAdd (0,1) ∧
      (∀ t ∈ π.ker, Commute x t ∧ Commute y t) ∧
      Subgroup.closure (insert x (insert y (π.ker : Set P))) = ⊤ := by
  let head := QuotientGroup.mk' (frattini P)
  have size (R : Subgroup P) (hR : R ∈ MaximumElementaryAt p P) (hm : R.map head ≠ ⊥) :
      Nat.card (R.map head) = p := by
    have h := FrattiniImage.card_frattini_image_dvd_prime_of_socle_le hP hSoc cap R hR
    haveI := (R.map head).nontrivial_iff_ne_bot.mpr hm
    exact ((Nat.dvd_prime hp.out).mp h).resolve_left Finite.one_lt_card.ne'
  obtain ⟨C,e,h1,h2⟩ := MannOdd.TwoLineCoordinates.frattini_two_lines hP _ _
    (size T hT hn) (size T' hT' hn') hne
  obtain ⟨hcyclic,hz,x,hx,hcx,hqx⟩ := first_lift_for_fixed_axes e hP hSoc cap T T' hT hT' hB hB' h1 h2
  let swap := (swapLines (p := p) (C := C)).trans e
  obtain ⟨_,_,y,hy,hcy,hqy⟩ := first_lift_for_fixed_axes swap hP hSoc cap T' T hT' hT hB' hB h2 h1
  change head y = e (1,(Multiplicative.ofAdd 1,1)) at hqy
  let σ := pairMap e
  let π := σ.comp head
  have hz' := (ker_H1 e).trans hz
  obtain ⟨b,hb,hbx,hbc⟩ := AdjustRepresentatives.adjust_frattini hP σ.ker x hx hcx hz'
  obtain ⟨c,hc,hcy',hcc⟩ := AdjustRepresentatives.adjust_frattini hP σ.ker y hy hcy hz'
  have hπx : π ((b:P)*x) = Multiplicative.ofAdd (1,0) := by
    change pairMap e (head ((b:P)*x)) = _
    rw [show head ((b:P)*x) = head x from hb, hqx, pairMap_apply]
    rfl
  have hπy : π ((c:P)*y) = Multiplicative.ofAdd (0,1) := by
    change pairMap e (head ((c:P)*y)) = _
    rw [show head ((c:P)*y) = head y from hc, hqy, pairMap_apply]
    rfl
  have hsur : Function.Surjective π := by
    intro a
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (frattini P)
      (e (Multiplicative.ofAdd a.toAdd.1, (Multiplicative.ofAdd a.toAdd.2,1)))
    exact ⟨g, (congrArg σ hg).trans (pairMap_apply e _ _ _)⟩
  have hker (t : P) (ht : t ∈ frattini P) : t ∈ π.ker := by
    change σ (head t) = 1
    rw [show head t = 1 from (QuotientGroup.eq_one_iff t).mpr ht, map_one]
  refine ⟨hcyclic,π, (b:P)*x, (c:P)*y, hsur, fun {t} ht => hker t ht, hbx, hcy', hπx, hπy, fun t ht => ⟨hbc t ht, hcc t ht⟩, ?_⟩
  apply SimultaneousInversion.closure_pair_ker π _ _ (p := p)
    (by rw [Module.finrank_prod, finrank_self])
  rw [hπx,hπy]
  exact standard_pair_independent

theorem incompatible_coordinates [Nontrivial P] [FiniteDimensional (ZMod p) C]
    (hodd : 2 < p) (hP : IsPGroup p P) (hAut : IsPGroup p (MulAut P)) (cap : RankCap p P)
    (T T' : Subgroup P) (hT : T ∈ MaximumElementaryAt p P) (hT' : T' ∈ MaximumElementaryAt p P)
    (h1 : T.map (QuotientGroup.mk' (frattini P)) =
      (e.toMonoidHom.comp (MonoidHom.inl (Line p) (Line p × Multiplicative C))).range)
    (h2 : T'.map (QuotientGroup.mk' (frattini P)) =
      (e.toMonoidHom.comp ((MonoidHom.inr (Line p) (Line p × Multiplicative C)).comp
        (MonoidHom.inl (Line p) (Multiplicative C)))).range) : False := by
  obtain ⟨hz, x, hx, hcx, hqx⟩ := first_lift_and_vanishing e hodd hP hAut cap T T' hT hT' h1 h2
  let e' := (swapLines (p := p) (C := C)).trans e
  obtain ⟨_, y, hy, hcy, hqy⟩ := first_lift_and_vanishing e' hodd hP hAut cap T' T hT' hT h2 h1
  have hoddAut : Odd (Nat.card (MulAut P)) := by
    obtain ⟨n, hn⟩ := hAut.exists_card_eq
    rw [hn]
    exact (hp.out.odd_of_ne_two (by omega)).pow
  apply MannOdd.AdjustRepresentatives.independent_frattini_pair_obstruction hP hoddAut hodd
    (V := ZMod p × ZMod p) (by rw [Module.finrank_prod, finrank_self])
    (pairMap e) x y hx hy hcx hcy _ ((ker_H1 e).trans hz)
  change QuotientGroup.mk' (frattini P) y = e (1,(Multiplicative.ofAdd 1,1)) at hqy
  rw [hqx, hqy, pairMap_apply, pairMap_apply]
  exact standard_pair_independent

theorem common_image (hodd : 2 < p) (hP : IsPGroup p P) (hAut : IsPGroup p (MulAut P)) (cap : RankCap p P) :
    MannOdd.CommonLine.CommonImage p (frattini P) := by
  classical
  intro T hT T' hT' hn hn'
  cases subsingleton_or_nontrivial P with
  | inl hs =>
    haveI := hs
    haveI : Subsingleton (P ⧸ frattini P) := Function.Surjective.subsingleton (QuotientGroup.mk'_surjective _)
    ext z
    rw [Subsingleton.elim z 1]
    exact ⟨fun _ => (T'.map _).one_mem, fun _ => (T.map _).one_mem⟩
  | inr hnP =>
    letI := hnP
    apply Classical.byContradiction
    intro hne
    let q := QuotientGroup.mk' (frattini P)
    have size (R : Subgroup P) (hR : R ∈ MaximumElementaryAt p P) (hr : R.map q ≠ ⊥) :
        Nat.card (R.map q) = p := by
      have h := FrattiniImage.card_frattini_image_dvd_prime (by omega : p ≠ 2) hP hAut cap R hR
      haveI := (R.map q).nontrivial_iff_ne_bot.mpr hr
      exact ((Nat.dvd_prime hp.out).mp h).resolve_left Finite.one_lt_card.ne'
    obtain ⟨K, d, hd, hd'⟩ := MannOdd.TwoLineCoordinates.frattini_two_lines hP
      (T.map q) (T'.map q) (size T hT hn) (size T' hT' hn') hne
    exact incompatible_coordinates d hodd hP hAut cap T T' hT hT' hd hd'

end MannPeriodic.LineUniqueness
end

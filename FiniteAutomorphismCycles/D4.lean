import FiniteAutomorphismCycles.Imports

/-! Explicit marking of the dihedral group of order eight, including its inner subgroup. -/

namespace MannTwo.D4
open DihedralGroup

abbrev G := DihedralGroup 4

private def act : G → G → G
  | r _,  r x  => r x
  | r a,  sr x => sr (x + a)
  | sr _, r x  => r (-x)
  | sr a, sr x => sr (-x - a)

set_option maxRecDepth 8192 in
private theorem act_product : ∀ (a b x : G), act (a*b) x = act a (act b x) := by decide

set_option maxRecDepth 8192 in
private theorem act_hom : ∀ (a x y : G), act a (x*y) = act a x * act a y := by decide

private theorem act_one : ∀ x : G, act 1 x = x := by decide

private def aut (g : G) : MulAut G where
  toFun := act g
  invFun := act g⁻¹
  left_inv x := by rw [← act_product, inv_mul_cancel, act_one]
  right_inv x := by rw [← act_product, mul_inv_cancel, act_one]
  map_mul' := act_hom g

def actorHom : G →* MulAut G where
  toFun := aut
  map_one' := MulEquiv.ext act_one
  map_mul' a b := MulEquiv.ext fun x => act_product a b x

private theorem rotation (i : ZMod 4) : r i = (r 1 : G)^i.val := by
  rw [r_one_pow, ZMod.natCast_zmod_val]

theorem aut_ext {a b : MulAut G} (hr : a (r 1) = b (r 1)) (hs : a (sr 0) = b (sr 0)) :
    a = b := by
  have h (i : ZMod 4) : a (r i) = b (r i) := by rw [rotation i, map_pow, map_pow, hr]
  apply MulEquiv.ext
  rintro (i | i)
  · exact h i
  · rw [show sr i = sr 0 * r i by simp, map_mul, map_mul, h, hs]

private theorem distinguish : ∀ a b : G,
    act a (r 1) = act b (r 1) → act a (sr 0) = act b (sr 0) → a = b := by decide

set_option maxRecDepth 8192 in
private theorem permissible_pair : ∀ x y : G, x ^ 2 ≠ 1 → y ^ 2 = 1 → x*y ≠ y*x →
    ∃ a : G, act a (r 1) = x ∧ act a (sr 0) = y := by decide

noncomputable def marking : G ≃* MulAut G := MulEquiv.ofBijective actorHom (by
  constructor
  · intro a b h
    exact distinguish a b (congrArg (fun t : MulAut G => t (r 1)) h)
      (congrArg (fun t : MulAut G => t (sr 0)) h)
  · intro a
    have hr : (a (r 1))^2 ≠ 1 := fun h => (by decide : (r 1 : G)^2 ≠ 1)
      (a.injective ((map_pow a _ 2).trans (h.trans a.map_one.symm)))
    have hs : (a (sr 0))^2 = 1 := by rw [← map_pow, show (sr 0 : G)^2 = 1 by decide, map_one]
    have hc : a (r 1) * a (sr 0) ≠ a (sr 0) * a (r 1) := fun h =>
      (by decide : (r 1 : G) * sr 0 ≠ sr 0 * r 1)
        (a.injective ((a.map_mul _ _).trans (h.trans (a.map_mul _ _).symm)))
    obtain ⟨g,h1,h2⟩ := permissible_pair _ _ hr hs hc
    exact ⟨g, aut_ext h1 h2⟩)

def step : G → G
  | r i => r (-2*i)
  | sr i => sr (-2*i)

private theorem conjugation_table : ∀ a x : G, act (step a) x = a*x*a⁻¹ := by decide

@[simp] theorem marking_step (a : G) : marking (step a) = MulAut.conj a :=
  MulEquiv.ext (conjugation_table a)

end MannTwo.D4

namespace MannTwo.D4
open DihedralGroup Subgroup

def Elementary {X : Type*} [Group X] (E : Subgroup X) : Prop :=
  (∀ x ∈ E, x^2 = 1) ∧ ∀ x ∈ E, ∀ y ∈ E, x*y = y*x

def klein (i : ZMod 4) : Subgroup G := centralizer ({sr i} : Set G)

theorem mem_klein_iff (i : ZMod 4) (g : G) : g ∈ klein i ↔ sr i * g = g * sr i := by
  simp [klein, Subgroup.mem_centralizer_iff]

instance (i : ZMod 4) (x : G) : Decidable (x ∈ klein i) :=
  decidable_of_iff _ (mem_klein_iff i x).symm

private theorem klein_exp : ∀ (i : ZMod 4) (x : G), x ∈ klein i → x^2 = 1 := by decide

private theorem klein_comm : ∀ (i : ZMod 4) (x y : G), x ∈ klein i → y ∈ klein i → x*y = y*x := by
  decide

theorem klein_elementary (i : ZMod 4) : Elementary (klein i) :=
  ⟨klein_exp i, fun x hx y hy => klein_comm i x y hx hy⟩

private theorem count_klein : ∀ i : ZMod 4, Fintype.card (klein i) = 4 := by decide

theorem card_klein (i : ZMod 4) : Nat.card (klein i) = 4 := Nat.card_eq_fintype_card.trans (count_klein i)

abbrev Inners := (MulAut.conj : G →* MulAut G).range

private theorem inner_test : ∀ g : G, (∃ x : G, step x = g) ↔ g ∈ klein 0 := by decide

theorem marking_mem_inners (g : G) : marking g ∈ Inners ↔ g ∈ klein 0 := by
  constructor
  · rintro ⟨x,hx⟩
    exact (inner_test g).mp ⟨x, marking.injective ((marking_step x).trans hx)⟩
  · intro hg
    obtain ⟨x,rfl⟩ := (inner_test g).mpr hg
    exact ⟨x,(marking_step x).symm⟩

theorem inners_eq : Inners = (klein 0).map marking.toMonoidHom := by
  ext a
  obtain ⟨g,rfl⟩ := marking.surjective a
  rw [marking_mem_inners]
  exact ⟨fun h => ⟨g,h,rfl⟩, fun ⟨y,hy,he⟩ => marking.injective he ▸ hy⟩

theorem inners_elementary : Elementary Inners := by
  constructor
  · intro a ha
    obtain ⟨g,rfl⟩ := marking.surjective a
    rw [← map_pow, (klein_elementary 0).1 g ((marking_mem_inners g).mp ha), map_one]
  · intro a ha b hb
    obtain ⟨x,rfl⟩ := marking.surjective a
    obtain ⟨y,rfl⟩ := marking.surjective b
    rw [← map_mul, ← map_mul, (klein_elementary 0).2 x ((marking_mem_inners x).mp ha)
      y ((marking_mem_inners y).mp hb)]

theorem card_inners : Nat.card Inners = 4 := by
  rw [inners_eq]
  exact (Nat.card_congr (marking.subgroupMap (klein 0)).toEquiv).symm.trans (card_klein 0)

end MannTwo.D4

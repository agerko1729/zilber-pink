import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.Ring

/-! # Choosing independent vectors from prescribed sets -/

namespace ZilberPink.Filtered

open Module Set

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype ι]

omit [Fintype ι] in
private theorem change_one (b : Basis ι K E) {i : ι} {x : E} (hx : b.coord i x ≠ 0) :
    ∃ c : Basis ι K E, c i = x ∧ ∀ j ≠ i, c j = b j := by
  classical
  let f := LinearMap.id + (b.coord i).smulRight (x - b i)
  have he (y : E) : f y = y + b.coord i y • (x - b i) := rfl
  have ha : b.coord i (b i) = 1 := by simp [Basis.coord_apply]
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro y hy
    change f y = 0 at hy
    rw [he] at hy
    have hh := congrArg (b.coord i) hy
    rw [map_add,map_smul,map_sub,smul_eq_mul,ha,map_zero] at hh
    have hz : b.coord i y * b.coord i x = 0 := by rw [← hh];ring
    rwa [(mul_eq_zero.mp hz).resolve_right hx,zero_smul,add_zero] at hy
  let u := LinearEquiv.ofBijective f ⟨hi,LinearMap.surjective_of_injective hi⟩
  refine ⟨b.map u,?_,fun j hj => ?_⟩
  · change f (b i) = x
    rw [he,ha,one_smul,add_sub_cancel]
  change f (b j) = b j
  simp [he,Basis.coord_apply,hj]

theorem select_basis (b : Basis ι K E) (S : ι → Set E) (h : ∀ i, b i ∈ Submodule.span K (S i)) :
    ∃ c : Basis ι K E, ∀ i, c i ∈ S i := by
  classical
  have aux (s : Finset ι) : ∃ c : Basis ι K E, (∀ i ∈ s, c i ∈ S i) ∧ ∀ i ∉ s, c i = b i := by
    induction s using Finset.induction with
    | empty => exact ⟨b,by simp,fun _ _ => rfl⟩
    | @insert i s hi ih =>
      obtain ⟨c,hc,hb⟩ := ih
      have hx : ∃ x ∈ S i, c.coord i x ≠ 0 := by
        by_contra! hn
        have hu : Submodule.span K (S i) ≤ (c.coord i).ker := Submodule.span_le.mpr hn
        have hz := hu (h i)
        change c.coord i (b i) = 0 at hz
        simp only [← hb i hi,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,one_ne_zero] at hz
      obtain ⟨x,hx,he⟩ := hx
      obtain ⟨d,hd,hd'⟩ := change_one c he
      refine ⟨d,fun j hj => ?_,fun j hj => ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hs
        · rwa [hd]
        rw [hd' j (fun hji => hi (hji ▸ hs))]
        exact hc j hs
      simp only [Finset.mem_insert,not_or] at hj
      exact (hd' j hj.1).trans (hb j hj.2)
  obtain ⟨c,hc,_⟩ := aux Finset.univ
  exact ⟨c,fun i => hc i (Finset.mem_univ _)⟩

end ZilberPink.Filtered

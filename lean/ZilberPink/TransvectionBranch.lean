import ZilberPink.TransvectionCrossing
import ZilberPink.TransvectionLoops

/-!
# An elliptic branch point disjoint from a second system
-/

namespace ZilberPink.Legendre.Parameter

open Set Filter Coordinates AffineLine
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : Parameter (model P)} {W : Variation (model P) r}

private theorem loop_of_travel {x y : Space P} (γ δ : Path ((model P).point x) ((model P).point y))
    (he : W.transportChange γ = W.transportChange δ) (hd : (A.variation.transportChange δ).l = 1)
    (hg : (A.variation.transportChange γ).l ≠ 1 ∧ ((A.variation.transportChange γ).l-1)^2 = 0) :
    A.variation.HasUnipotentLoop W x := by
  let V := A.variation
  apply (V.hasUnipotentLoop_iff_path W).mpr
  refine ⟨γ.trans δ.symm,?_,?_⟩
  · rw [W.transportChange_trans_mul,W.transportChange_symm,he,inv_mul_cancel]
    rfl
  rw [V.transportChange_trans_mul,V.transportChange_symm,
    show V.transportChange δ = 1 from RationalChange.eq_of_left_eq hd,inv_one,one_mul]
  exact hg

theorem loop_of_branch {p a b : ℂ} (ha : a ≠ 0) (hf : ∀ x, A.f x = a * coord x + b)
    (hfo : a*p+b = 0 ∨ a*p+b = 1) {i : Space P}
    (hW : ∀ᶠ t in 𝓝 p, ∀ h : t ∉ P, of t h ∈ W.patch i) (z : Space P) :
    A.variation.HasUnipotentLoop W z := by
  let q := a*p+b
  have hA : A.Affine := ⟨a,b,ha,hf⟩
  obtain ⟨ε,x,y,hε,h₁,hx,hy,h⟩ := exists_crossings P p ha hW
  choose γ hγ using h
  have hU (d : Bool) : ∀ t, (model P).value (γ d t) ∈ W.patch i := fun t =>
    (hγ d t).2 (coord_notMem _)
  have hx' : x ∈ W.patch i := by simpa using hU true 0
  have hy' : y ∈ W.patch i := by simpa using hU true 1
  have he : W.transportChange (γ false) = W.transportChange (γ true) := by
    rw [W.transportChange_in _ (hU false) hx' hy',W.transportChange_in _ (hU true) hx' hy']
  have h₀ (v : ℂ) : a*(p+v/a)+b = q+v := by rw [mul_add,mul_div_cancel₀ _ ha]; unfold q; ring
  have hu : A.f x = q + ε*Complex.I := by rw [hf,hx,h₀]
  have hv : A.f y = q - ε*Complex.I := by rw [hf,hy,sub_eq_add_neg,← neg_div,h₀,sub_eq_add_neg]
  have ht (d : Bool) : (A.variation.transportChange (γ d)).l =
      (Patch.pick (q + ε * (if d then 1 else -1))).travel := by
    refine hA.travel hfo hε hu hv d (γ d) ?_
    intro t
    rw [hf,(hγ d t).1,h₀]
  have hL := ht false
  have hR := ht true
  change q = 0 ∨ q = 1 at hfo
  rcases hfo with hq | hq
  · have hl : (A.variation.transportChange (γ false)).l = Patch.left.travel := by
      simpa [hq,Patch.pick,hε] using hL
    have hr : (A.variation.transportChange (γ true)).l = 1 := by
      simpa [hq,Patch.pick,not_lt.mpr hε.le,not_lt.mpr h₁.le,Patch.middle_travel] using hR
    exact (loop_of_travel _ _ he hr (hl.symm ▸ Patch.left_unipotent)).change_point z
  have hl : (A.variation.transportChange (γ false)).l = 1 := by
    simp only [Bool.false_eq_true,↓reduceIte,mul_neg_one,hq,Patch.pick,Complex.add_re,Complex.one_re,
      Complex.neg_re,Complex.ofReal_re] at hL
    rw [if_neg (by linarith),if_neg (by linarith),Patch.middle_travel] at hL
    exact hL
  have hr : (A.variation.transportChange (γ true)).l = Patch.right.travel := by
    simp only [↓reduceIte,mul_one,hq,Patch.pick,Complex.add_re,Complex.one_re,Complex.ofReal_re] at hR
    rw [if_neg (by linarith),if_pos (by linarith)] at hR
    exact hR
  exact (loop_of_travel _ _ he.symm hl (hr.symm ▸ Patch.right_unipotent)).change_point z

end
end ZilberPink.Legendre.Parameter

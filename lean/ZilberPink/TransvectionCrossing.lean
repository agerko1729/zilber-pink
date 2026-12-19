import ZilberPink.TransvectionAffine
import ZilberPink.TransvectionBypass
import ZilberPink.LegendreShears

/-!
# Local transport across an elliptic branch point
-/

namespace ZilberPink.Legendre.Parameter

open Set Coordinates AffineLine
noncomputable section
variable {P : Finset ℂ} {x y : Space P} {A : Parameter (model P)}

theorem Affine.travel (h : A.Affine) {q : ℂ} (hq : q = 0 ∨ q = 1) {ε : ℝ} (hp : 0 < ε)
    (hx : A.f x = q + ε * Complex.I) (hy : A.f y = q - ε * Complex.I)
    (d : Bool) (γ : Path ((model P).point x) ((model P).point y))
    (he : ∀ t, A.f ((model P).value (γ t)) = q + ε * crossing d t.val) :
    (A.variation.transportChange γ).l = (Patch.pick (q + ε * (if d then 1 else -1))).travel := by
  let w := q + ε * (if d then 1 else -1)
  obtain ⟨a,b,ha,hf⟩ := h
  obtain ⟨i,hi⟩ := sheet_available ha hf w
  have hq' : q.im = 0 := by rcases hq with rfl | rfl <;> simp
  have hs : ∀ t, (model P).value (γ t) ∈ A.variation.patch i := by
    intro t
    let z := (model P).value (γ t)
    change A.f z ∈ (A.sheet i).region
    by_cases hn : (A.f z).im = 0
    swap
    · exact Patch.nonreal hn _
    have h₀ : (crossing d t.val).im = 0 := by
      rw [he,Complex.add_im,hq',zero_add,Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero] at hn
      exact (mul_eq_zero.mp hn).resolve_left hp.ne'
    have hw : A.f z = w := by rw [he,crossing_real h₀]
    rw [hi,← hw]
    exact Patch.covers (A.nonzero z) (A.ne_one z)
  have h₁ := hs 0
  have h₂ := hs 1
  rw [Path.source] at h₁
  rw [Path.target] at h₂
  rw [A.variation.transportChange_in γ hs h₁ h₂]
  change (Patch.transition (A.sheet y) (A.sheet i) (A.f y) : Patch.ZMat).map _ *
    (Patch.transition (A.sheet i) (A.sheet x) (A.f x) : Patch.ZMat).map _ = _
  have hu : A.sheet x = .middle := by
    change Patch.pick _ = _
    rw [hx]
    rcases hq with rfl | rfl <;> simp [Patch.pick]
  have hv : A.sheet y = .middle := by
    change Patch.pick _ = _
    rw [hy]
    rcases hq with rfl | rfl <;> simp [Patch.pick]
  have hm : Patch.shift (A.f x) = unit := by rw [hx]; simp [Patch.shift,hq',hp]
  have hn : Patch.shift (A.f y) = -unit := by rw [hy]; simp [Patch.shift,hq',hp.le]
  rw [hu,hv,hi,Patch.transition,Patch.transition,hm,hn,
    show Patch.sheet unit .middle = 1 from rfl,show Patch.sheet (-unit) .middle = 1 from rfl,
    one_mul,inv_one,mul_one,← Matrix.map_mul,← Matrix.SpecialLinearGroup.coe_mul]
  rfl

end
end ZilberPink.Legendre.Parameter

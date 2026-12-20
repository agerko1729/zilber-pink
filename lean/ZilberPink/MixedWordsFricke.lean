import ZilberPink.MixedWordsQuat
import ZilberPink.MixedWordsScalar

/-!
# Recovering the two missing pair traces from exchanged circuits
-/

namespace ZilberPink.Fuchsian.MixedWords

open Quaternion FrickeSpin
noncomputable section

variable {a b c : H}

theorem recover_pairs (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1)
    (ha' : IsAlgebraic ℚ a.re) (hb' : IsAlgebraic ℚ b.re) (hc' : IsAlgebraic ℚ c.re)
    (ht : IsAlgebraic ℚ (a*b*c).re) (hf : IsAlgebraic ℚ (b*star c).re)
    (hg : IsAlgebraic ℚ (c*a*star b*star a).re) :
    IsAlgebraic ℚ (a*b).re ∧ IsAlgebraic ℚ (a*c).re ∧ IsAlgebraic ℚ (b*c).re := by
  have hd : IsAlgebraic ℚ (b*c).re := by
    rw [show (b*c).re = 2*c.re*b.re-(b*star c).re by rw [re_reverse];ring]
    exact ((two.mul hc').mul hb').sub hf
  have hp : IsAlgebraic ℚ ((a*b).re*(a*c).re) := by
    rw [show (a*b).re*(a*c).re = ((c*a*star b*star a).re-(b*c).re+2*a.re*(a*b*c).re)*(2:ℂ)⁻¹ by
      rw [re_exchange a b c ha];ring]
    exact ((hg.sub hd).add ((two.mul ha').mul ht)).mul two.inv
  let u := 2*(a.re*b.re+c.re*(a*b*c).re)
  let v := 2*(a.re*c.re+b.re*(a*b*c).re)
  let w := (2*a.re*(b*c).re-4*a.re*b.re*c.re-(a*b*c).re)*(a*b*c).re
  have hu : IsAlgebraic ℚ u := two.mul ((ha'.mul hb').add (hc'.mul ht))
  have hv : IsAlgebraic ℚ v := two.mul ((ha'.mul hc').add (hb'.mul ht))
  have hw : IsAlgebraic ℚ w := ((((two.mul ha').mul hd).sub (((four.mul ha').mul hb').mul hc')).sub ht).mul ht
  have he : (a*b).re^2+(a*c).re^2-u*(a*b).re-v*(a*c).re =
      w-2*(b*c).re*((a*b).re*(a*c).re)-(b*c).re^2+2*b.re*c.re*(b*c).re-a.re^2-b.re^2-c.re^2+1 := by
    unfold u v w
    linear_combination (a*b*c).re * re_switch a b c - re_product a b c ha hb hc
  have hi : IsAlgebraic ℚ ((a*b).re^2+(a*c).re^2-u*(a*b).re-v*(a*c).re) := by
    rw [he]
    have hz := ((hw.sub ((two.mul hd).mul hp)).sub (hd.pow 2)).add (((two.mul hb').mul hc').mul hd)
    exact (((hz.sub (ha'.pow 2)).sub (hb'.pow 2)).sub (hc'.pow 2)).add isAlgebraic_one
  obtain ⟨h₁,h₂⟩ := algebraic_product hu hv hp hi
  exact ⟨h₁,h₂,hd⟩

end
end ZilberPink.Fuchsian.MixedWords

import ZilberPink.BraidTwistCircles
import ZilberPink.BraidTwistMatrices

/-! Monodromy around the inner and outer clusters in the polynomial Legendre pullback. -/

namespace ZilberPink.BraidTwist

open Set Function Matrix Coordinates Module
noncomputable section

open AffineLine PathCover Energy.Characters Legendre Filter unitInterval
open scoped Topology

theorem travel_circle_like {x : Surface} (γ : Path x x) (b : Bool)
    (he : ∀ t, param (γ t).val = param (arc b t.val)) :
    travel γ = if b then up h else -down h := by
  let a : I := ⟨1/4,by norm_num⟩
  let m : I := ⟨1/2,by norm_num⟩
  let d : I := ⟨3/4,by norm_num⟩
  have hs : tag x = .right := by
    have ht := he 0
    rw [γ.source] at ht
    change param x.val = param (arc b 0) at ht
    rw [tag,ht,arc_zero]
    norm_num [Patch.pick,param,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  have hm : tag (γ m) = if b then .middle else .left := by
    rw [tag,he,show m.val = 1/2 from rfl,arc_half]
    cases b <;> norm_num [Patch.pick,param,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  have ha : 0 < (param (γ a).val).im := by
    rw [he]
    exact upper b (by norm_num [a]) (by norm_num [a])
  have hd : (param (γ d).val).im < 0 := by
    rw [he]
    exact lower b (by norm_num [d]) (by norm_num [d])
  have h₀ (t : I) (ht : t ∈ Icc 0 a) : param (γ t).val ∈ (tag x).region := by
    rcases ht.1.eq_or_lt with rfl|hh
    · rw [γ.source]
      exact tag_covers x
    rw [he]
    exact Patch.nonreal (upper b hh (lt_of_le_of_lt (show t.val ≤ 1/4 from ht.2) (by norm_num))).ne' _
  have h₁ (t : I) (ht : t ∈ Icc d 1) : param (γ t).val ∈ (tag x).region := by
    rcases ht.2.eq_or_lt with rfl|hh
    · rw [γ.target]
      exact tag_covers x
    rw [he]
    exact Patch.nonreal (lower b (lt_of_lt_of_le (by norm_num) (show 3/4 ≤ t.val from ht.1)) hh).ne _
  have hmid (t : I) (ht : t ∈ Icc a d) : param (γ t).val ∈ (tag (γ m)).region := by
    by_cases ht' : t = m
    · rw [ht']
      exact tag_covers _
    rw [he]
    exact Patch.nonreal (nonreal_arc b (lt_of_lt_of_le (by norm_num) (show 1/4 ≤ t.val from ht.1))
      (lt_of_le_of_lt (show t.val ≤ 3/4 from ht.2) (by norm_num)) (fun h' => ht' (Subtype.ext h'))) _
  rw [travel_round γ a d (show (1/4:ℝ) ≤ 3/4 by norm_num) (γ m) h₀ hmid h₁ ha hd,hs,hm,shear]

theorem travel_circle (b) : travel (circle b) = if b then up h else -down h :=
  travel_circle_like _ b (fun _ => rfl)

theorem travel_mirror : travel ((circle true).map mirror.continuous) = up h :=
  travel_circle_like _ true (fun t => param_flip (arc true t.val))

end
end ZilberPink.BraidTwist

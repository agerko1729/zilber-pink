import ZilberPink.ADGReal

/-!
# Convergence of the difference of the two logarithmic parameters
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Ultrafilter α} {X : α → Mat r}

theorem ratio_slope {l : Filter α} [l.NeBot] {u v : α → ℝ} {b d A B : ℝ}
    (hu : Tendsto v l atTop) (hr : Tendsto (fun x => u x/v x) l (𝓝 b))
    (he : Tendsto (fun x => u x*A-v x*B) l (𝓝 d)) : b*A = B := by
  have hm := he.mul (tendsto_inv_atTop_zero.comp hu)
  rw [mul_zero] at hm
  have hz : Tendsto (fun x => (u x/v x)*A-B) l (𝓝 0) := by
    refine hm.congr' ?_
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with x hx
    change (u x*A-v x*B)*(v x)⁻¹ = _
    field_simp
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hr.mul_const A).sub_const B) hz)

theorem real_ultralimit {u : α → ℝ} (hb : ∀ x, |u x| ≤ 1) :
    ∃ d, Tendsto u (l:Filter α) (𝓝 d) := by
  have hh : Icc (-1:ℝ) 1 ∈ l.map u := (show ∀ᶠ x in (l:Filter α), u x ∈ Icc (-1:ℝ) 1 from
    .of_forall fun x => abs_le.mp (hb x))
  obtain ⟨d,_,hd⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map u) (le_principal_iff.mpr hh)
  exact ⟨d,hd⟩

theorem align_heights {z t : α → ℂ} {b d A B : ℝ} (hb : b ≠ 0) (hB : B ≠ 0)
    (ht : Tendsto (fun x => (t x).im) (l:Filter α) atTop)
    (hr : Tendsto (fun x => (z x).im / (t x).im) (l:Filter α) (𝓝 b))
    (hzr : ∀ x, |(z x).re| ≤ 1) (htr : ∀ x, |(t x).re| ≤ 1)
    (he : Tendsto (fun x => (z x).im*A-(t x).im*B) (l:Filter α) (𝓝 d)) :
    ∃ c, Tendsto (fun x => t x-(↑b⁻¹:ℂ)*z x) (l:Filter α) (𝓝 c) := by
  have hs := ratio_slope ht hr he
  obtain ⟨u,hu⟩ := real_ultralimit (l := l) htr
  obtain ⟨v,hv⟩ := real_ultralimit (l := l) hzr
  have h1 := (Complex.continuous_ofReal.tendsto _).comp (hu.sub (hv.const_mul b⁻¹))
  have h2 := (Complex.continuous_ofReal.tendsto _).comp (he.neg.div_const B)
  refine ⟨_,(h1.add (h2.mul_const Complex.I)).congr' (.of_forall fun x => ?_)⟩
  have hx : -((z x).im*A-(t x).im*B)/B = (t x).im-b⁻¹*(z x).im := by
    field_simp
    rw [← hs]
    ring
  change (↑((t x).re-b⁻¹*(z x).re):ℂ) + ↑(-((z x).im*A-(t x).im*B)/B)*Complex.I = _
  rw [hx]
  apply Complex.ext <;> simp

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd

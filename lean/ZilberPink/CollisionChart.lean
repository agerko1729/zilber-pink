import ZilberPink.CollisionDecay

/-!
# Finding a bounded affine chart near a divisor

When a denominator gives unbounded ratios, hyperplanes
tending to that coordinate hyperplane have nearby zeros.
It suffices to rule out power decay of all coordinates
along one transverse line.
-/

namespace ZilberPink.Coordinates.WeightedDisk

open Filter Set Metric
open scoped Topology

noncomputable section

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I]
    (v : E → I → ℂ) (D : E → ℝ) (g : E → ℂ) (b : E)

def relativeTest (i j : I) (p : (ℂ × E) × ℂ) : ℝ :=
  let x := p.1.2 + p.2 • b
  ‖v x i - p.1.1 * v x j‖ ^ 2 / D x

def relativeFactor (p : (ℂ × E) × ℂ) := g (p.1.2 + p.2 • b)

def Slow (n : ℕ) : Prop := ∃ i, ∀ C : ℝ, ∃ᶠ t in 𝓝[≠] (0:ℂ),
  C * ‖t‖ < (‖v (t • b) i‖ ^ 2 / D (t • b)) ^ (n+1)

theorem exists_bounded_chart {n : ℕ} (hg : ∀ t : ℂ, g (t • b) = t^n)
    (ha : ∀ i j, ∀ᶠ p in 𝓝 (0:(ℂ × E) × ℂ), Absorbs (relativeTest v D b i j)
      (relativeFactor g b) (n+1) p.1 p.2)
    (hs : Slow v D b n) :
    ∃ (i : I) (C : ℝ), ∀ᶠ x in 𝓝 (0:E), g x ≠ 0 → v x i ≠ 0 ∧ ∀ j, ‖v x j / v x i‖ ≤ C := by
  obtain ⟨i,hi⟩ := hs
  have hh (j : I) : ∀ᶠ q in 𝓝 (0:ℂ × E), g q.2 ≠ 0 → v q.2 i ≠ q.1 * v q.2 j := by
    by_contra! hf
    have hu : ∃ᶠ q in 𝓝 (0:ℂ × E), relativeFactor g b (q,0) ≠ 0 ∧ relativeTest v D b i j (q,0) = 0 := by
      refine hf.mono fun q hq => ?_
      simp [relativeTest,relativeFactor,hq.1,hq.2]
    have ht : ∀ t, relativeFactor g b ((0:ℂ × E),t) = t^n := by simp [relativeFactor,hg]
    obtain ⟨C,hC⟩ := decay_of_collision ht (ha i j) hu
    obtain ⟨t,ht,hb⟩ := ((hi C).and_eventually hC).exists
    exact ht.not_ge (by simpa [relativeTest] using hb)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (eventually_all.mpr hh)
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨i,1/ε,?_⟩
  filter_upwards [hV] with x hx hg
  have he (c : ℂ) (hc : ‖c‖ < ε) (j : I) : v x i ≠ c * v x j :=
    hUV (show (c,x) ∈ U ×ˢ V from ⟨hε' (by simpa using hc),hx⟩) j hg
  have hn : v x i ≠ 0 := by simpa using he 0 (by simpa using hε) i
  refine ⟨hn,fun j => ?_⟩
  by_cases hj : v x j = 0
  · simp only [hj,zero_div,norm_zero];positivity
  have hle : ε ≤ ‖v x i / v x j‖ := le_of_not_gt fun h => he _ h j (div_mul_cancel₀ _ hj).symm
  rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr hj)] at hle
  rw [norm_div,div_le_div_iff₀ (norm_pos_iff.mpr hn) hε,mul_comm,one_mul]
  exact hle

end
end ZilberPink.Coordinates.WeightedDisk

import ZilberPink.ZMLift
import ZilberPink.ZMStationary
import ZilberPink.ZMHarmonic
import ZilberPink.YPPlane

/-!
# The Hodge potential at integral periods

Pull a single real vector back to the half plane,
compare the potential with a harmonic barrier and
evaluate along the horizontal line of periods.
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Filter FixedPart PathCover Energy.Hermitian.EndCover
open scoped Topology

variable {P : Finset ℂ} {d : ℕ} (V : Variation (model P) d) {w : punctured P}
    {D : Pencil V.weight V.label} (hD : D.Good) {v : Vec d} (hv : star v = v) (hn : v ≠ 0)
    {a : FundamentalGroup (punctured P) w} {p : ℂ} {r k : ℝ}
    (L : ParameterLift (puncturedCover P w) p r k a)

include hD hv hn

theorem comparison_of_periods :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      V.coverPotential D (classicalLine P) ((V.loopMatrices (classicalLine P) w (a^n)).mulVec v) (L.L Complex.I) ≤
        -(c / (1+|(n : ℝ)*stride k|)^2) := by
  let u := V.coverPotential D (classicalLine P) v ∘ L.L
  have hc (z : ℂ) (hz : 0 < z.im) : ContinuousAt L.L z :=
    (L.cont z hz).continuousAt (isOpen_upper.mem_nhds hz)
  have hu (z : ℂ) (hz : 0 < z.im) : ContinuousAt u z :=
    (V.continuous_coverPotential (classicalLine P) hD hv hn (smooth P)).continuousAt.comp (hc z hz)
  have hv' (z : ℂ) (_ : 0 < z.im) : u z < 0 :=
    V.coverPotential_neg (classicalLine P) hD hv hn _
  have hm (z : ℂ) (hz : 0 < z.im) : PuncturedLine.MaximumGerm u z := by
    refine cover_maximum V hD hv hn (hc z hz) ((analytic p r k z).congr ?_)
    filter_upwards [isOpen_upper.mem_nhds hz] with y hy
    exact (L.coord y hy).symm
  obtain ⟨c,hc',hh⟩ := PuncturedLine.bound_of_halfplane hu hv' hm
  refine ⟨c,hc',fun n => ?_⟩
  have he := hh ((n : ℝ) * stride k)
  dsimp only [u,Function.comp_apply] at he
  rw [L.period (punctured_rightDeck P w)] at he
  rw [← V.coverPotential_deck]
  exact he

end ZilberPink.Coordinates.AffineLine

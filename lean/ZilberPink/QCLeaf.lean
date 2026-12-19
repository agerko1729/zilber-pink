import ZilberPink.QCReparam
import ZilberPink.QCRegularImage

/-!
# Separated points in the regular image of an immersed leaf

No constant-rank assumption on the image map is required.
We change coordinates on the leaf and retain its full
parametrization while adjoining the image coordinates.
-/

namespace ZilberPink.Separation.Curve

open Filter Function Coordinates MvPolynomial
open scoped Topology

variable {d n m : ℕ} {g : Point d → Point n} {F : Point d → Point m} {S : Set (Point m)}

/-- Affine zero set of all algebraic-coefficient polynomial
relations on the germ of the tuple. -/
def algebraicGermClosure (F : Point d → Point m) : Set (Point m) :=
  {y | ∀ p : MvPolynomial (Fin m) ℂ, (∀ j, IsAlgebraic ℚ (p.coeff j)) →
    (∀ᶠ t in 𝓝 0, eval (F t) p = 0) → eval y p = 0}

theorem eventually_mem_algebraicGermClosure (hf : AnalyticAt ℂ F 0) :
    ∀ᶠ t in 𝓝 0, F t ∈ algebraicGermClosure F := by
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds _ hr] with t ht p _ he
  have hp : AnalyticOnNhd ℂ (fun t => eval (F t) p) (Metric.ball 0 r) :=
    fun x hx => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (ha hx)) p
  exact hp.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr) he ht

theorem TangentFrame.exists_separatedOn (h : TangentFrame g) (ha : AnalyticAt ℂ g 0)
    (hx : ∀ i, IsAlgebraic ℚ (g 0 i)) (hf : ∀ i, RegularOverAlgebraics g (fun t => F t i))
    (hd : DenseChart S F) (hs : ∀ᶠ t in 𝓝 0, F t ∈ S) {U : Set (Point d)} (hU : U ∈ 𝓝 0) :
    ∃ t ∈ U, SeparatedOn S (F t) := by
  obtain ⟨L,J,hL,h₀,hj,hl,hg⟩ := h.regular_coordinates ha
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [h₀] using hL.continuousAt.tendsto
  have hh : ∀ i, IsAlgebraic ℚ ((g ∘ L) 0 i) := by simpa only [comp_apply,h₀] using hx
  have he : DenseChart S (F ∘ L) := by
    intro p hp he
    apply hd p hp
    filter_upwards [hj.eventually he,hl] with t he hl
    simpa only [comp_apply,hl] using he
  obtain ⟨t,hu,hy⟩ := hg.exists_regular_separatedOn (ha.comp_of_eq hL h₀) hh
    (fun i => regular_comp (hf i) ht) he (ht.eventually hs) (ht hU)
  exact ⟨L t,hu,hy⟩

/-- In every neighborhood of the algebraic starting point
on the leaf, some parameter has image separated relative
to the affine algebraic closure of the image germ. -/
theorem TangentFrame.exists_separatedOn_closure (h : TangentFrame g) (ha : AnalyticAt ℂ g 0)
    (hx : ∀ i, IsAlgebraic ℚ (g 0 i)) (hf : ∀ i, RegularOverAlgebraics g (fun t => F t i))
    {U : Set (Point d)} (hU : U ∈ 𝓝 0) :
    ∃ t ∈ U, SeparatedOn (algebraicGermClosure F) (F t) :=
  h.exists_separatedOn (S := algebraicGermClosure F) ha hx hf (fun p hp he _ hy => hy p hp he)
    (eventually_mem_algebraicGermClosure (analyticAt_pi_iff.mpr fun i => (hf i).analyticAt ha)) hU

end ZilberPink.Separation.Curve

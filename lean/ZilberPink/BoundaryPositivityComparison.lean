import ZilberPink.BoundaryPositivityResidue
import ZilberPink.BoundaryPositivityStratum

/-! Near an end, the positivity of a presented filtration can be tested
using its own residue. The comparison only needs to be given off the end. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Set WeightEstimate HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E}
  {A B G F : ℂ × E → Mat r} {R : E → Mat r} {c : ℂ}

theorem Comparisons.positive (h : Comparisons s A B G) (P : LogPencil w a Q)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix P.N = P.N) (hc : c ≠ 0)
    (hA : Residues A s R) (hB : Residues B s (fun _ => c • P.N))
    (ha : ∀ᶠ t in 𝓝 (0,s), t.1 ≠ 0 → AnalyticAt ℂ G t)
    (hf : AnalyticAt ℂ F (0,s)) (hd : (F (0,s)).det ≠ 0)
    (h₀ : ∀ᶠ q in 𝓝[≠] (0:ℂ), ∀ p, step a (G (q,s) * F (q,s)) p = step a (P.A q) p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ y in 𝓝 s, Stratum a (R s) (F (0,s)) (R y) (F (0,y)) →
      ∀ z, ‖disk z‖ < ε → Isotropic w a Q (G (disk z,y)*F (disk z,y)) →
        phase P.N z * (G (disk z,y)*F (disk z,y)) ∈ polarizedFrames w a Q := by
  obtain ⟨C,hC,he,hR⟩ := h.residue_gauge ha hA hB
  have hs : AnalyticAt ℂ (fun q : ℂ => (q,s)) 0 := analyticAt_id.prod analyticAt_const
  have hg : ∀ p, step a (C (0,s)*F (0,s)) p = step a (P.A 0) p := by
    have ht : (C (0,s)*F (0,s)).det ≠ 0 := by rw [det_mul];exact mul_ne_zero hR.self_of_nhds.1 hd
    apply step_eq_center ((Relative.analytic_mul hC hf).comp_of_eq hs rfl) P.analytic ht P.det
    filter_upwards [(hs.continuousAt.eventually he).filter_mono nhdsWithin_le_nhds,h₀,self_mem_nhdsWithin]
      with q hq hh hn
    change ∀ p, step a (C (q,s)*F (q,s)) p = step a (P.A q) p
    rwa [hq hn]
  have hp := stratum_end P hr hc hC hf hd hR hg
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp (hp.and he)
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε,he,?_⟩
  filter_upwards [hV] with y hy ht z hz hi
  obtain ⟨hh,he⟩ := h (show (disk z,y) ∈ U ×ˢ V from ⟨hb (mem_ball_zero_iff.mpr hz),hy⟩)
  rw [he (Complex.exp_ne_zero _)] at hh
  exact hh ht hi z rfl

end
end ZilberPink.Coordinates.BoundaryPositivity

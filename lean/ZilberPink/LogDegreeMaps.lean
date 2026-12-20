import ZilberPink.LogDegreeVariation
import ZilberPink.PlaneVariationPolynomial
import ZilberPink.PlaneBundleProfile

/-!
# Polynomial degree of a flat map between split variation frames
-/

namespace ZilberPink.Coordinates.PlaneVariation

open Matrix Filter LogDegree PlaneBundle
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d e : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {V : Variation M d} {W : Variation M e} {hf : Curve M P f}
    {A : ℂ → Matrix (Fin e) (Fin d) ℂ} (D : (V.planeAtlas hf).Splitting) (E : (W.planeAtlas hf).Splitting)

theorem flat_map_degrees (hA : FlatMap V W P f A) :
    ∃ Q : Matrix (Fin e) (Fin d) (Polynomial ℂ),
      (∀ z ∉ P, Q.map (Polynomial.evalRingHom z) = Global.map D.frame E.frame A z) ∧
      ∀ i j, Q i j ≠ 0 → ((Q i j).natDegree:ℤ) ≤ E.degree i - D.degree j := by
  let F : Global V hf := D.frame
  let G : Global W hf := E.frame
  obtain ⟨Q,hQ⟩ := F.polynomial_map G hA
  obtain ⟨B,hB⟩ := F.map_at_end G hA none
  refine ⟨Q,hQ,fun i j hn => ?_⟩
  let b := fun z => ((E.K z)⁻¹ * B * D.K z) i j
  have ha : AnalyticAt ℂ b 0 := by
    have hE := (analytic_inv_frame_at E.invertible).comp E.regular.1
    simp only [b,Matrix.mul_apply]
    refine Finset.analyticAt_fun_sum _ fun l _ => AnalyticAt.mul ?_
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp D.regular.1 l) j)
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hE i) k).mul analyticAt_const
  have hh : Leading (Q i j).eval (D.degree j - E.degree i) b := by
    filter_upwards [D.scaled,E.scaled,self_mem_nhdsWithin,Pole.near_back (none : Pole P),
      ((analytic_det E.regular.1).continuousAt.eventually_ne E.invertible).filter_mono nhdsWithin_le_nhds]
      with t hd he ht hp hk
    have hi : t⁻¹ ∈ W.logChart P f (.inr none) := hp.1
    have hu : E.K t * diagonal (fun k => t^(E.degree k)) * Q.map (Polynomial.evalRingHom t⁻¹) =
        B * (D.K t * diagonal (fun k => t^(D.degree k))) := by
      rw [← hd,← he,hQ t⁻¹ hp.2,hB t⁻¹ hp.1 hp.2,← G.gauge_inv hi]
      change G.gauge (.inr none) t⁻¹ * ((G.gauge (.inr none) t⁻¹)⁻¹ * B * F.gauge (.inr none) t⁻¹) =
        B * F.gauge (.inr none) t⁻¹
      rw [Matrix.mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (G.gauge_det hi))]
    exact scaled_entry ht hk hu i j
  simpa only [neg_sub] using hh.poly_bound hn ha

theorem bounded_flat_map (hA : FlatMap V W P f A) :
    ∃ Q : Matrix (Fin e) (Fin d) (Polynomial ℂ),
      (∀ z ∉ P, Q.map (Polynomial.evalRingHom z) = Global.map D.frame E.frame A z) ∧
      ∀ i j, (Q i j).natDegree ≤ (d+e)*(3*P.card+2) := by
  obtain ⟨Q,hQ,hd⟩ := flat_map_degrees D E hA
  refine ⟨Q,hQ,fun i j => ?_⟩
  by_cases hz : Q i j = 0
  · simp [hz]
  have h := hd i j hz
  have hi := (abs_le.mp (degree_bound E i)).2
  have hj := (abs_le.mp (degree_bound D j)).1
  have hh : ((Q i j).natDegree:ℤ) ≤ ((d:ℤ)+e)*(3*P.card+2) := by linarith
  exact_mod_cast hh

end
end ZilberPink.Coordinates.PlaneVariation

import ZilberPink.GenericFilter
import Mathlib.Analysis.Analytic.Polynomial
import ZilberPink.AnalyticCritical
import ZilberPink.ProjectedSheets
import Mathlib.Analysis.Convex.PathConnected

/-!
# Paths through generic complex open sets

A neighborhood can be shrunk to a ball in which the
exceptional set lies in one proper analytic zero set.
-/

namespace ZilberPink.PathCover

open Coordinates Set Filter ComplexGerms Metric
open scoped Topology

variable {n : ℕ} {U : Set (Vec n)} {x : Vec n}

theorem pathConnected_analytic_open {B : Set (Vec n)} (hb : IsOpen B) (hc : Convex ℝ B)
    {f : Vec n → ℂ} (hf : AnalyticOnNhd ℂ f B) (hne : ∃ t ∈ B, f t ≠ 0)
    (hu : IsOpen U) (hsub : ∀ y ∈ B, f y ≠ 0 → y ∈ U) :
    IsPathConnected (B ∩ U) := by
  obtain ⟨b,hb',hn⟩ := hne
  let E := {t ∈ B | ∀ _ : Unit, f t = 0}
  have hi : interior E = ∅ := by
    refine not_nonempty_iff_eq_empty.mp ?_
    rintro ⟨u,hu⟩
    have hz : f =ᶠ[𝓝 u] 0 := mem_of_superset (mem_interior_iff_mem_nhds.mp hu) (fun _ ht => ht.2 ())
    exact hn (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc.isPreconnected (interior_subset hu).1 hz hb')
  obtain ⟨D,hD,hD'⟩ := (analytic_zero_parametrizations hb (fun _ : Unit => hf)).exists_thin_boundary
  change E \ interior E ⊆ D at hD'
  rw [hi,diff_empty] at hD'
  have hs : B \ U ⊆ D := fun t ht => hD' ⟨ht.1,fun _ => by_contra fun h => ht.2 (hsub t ht.1 h)⟩
  have he : B \ (B \ U) = B ∩ U := by ext; simp
  exact (hb.inter hu).isConnected_iff_isPathConnected.mp
    ⟨⟨b,hb',hsub b hb' hn⟩,he ▸ hD.isPreconnected_diff hs (he.symm ▸ hb.inter hu) hc⟩

theorem generic_path_ball (hu : IsOpen U) (h : U ∈ generic x) {W : Set (Vec n)} (hW : W ∈ 𝓝 x) :
    ∃ B ∈ 𝓝 x, B ⊆ W ∧ IsPathConnected (B ∩ U) := by
  obtain ⟨f,hf,hn,he⟩ := h
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (hf.eventually_analyticAt.and he))
  let B := ball x r
  have hb : B ∈ 𝓝 x := ball_mem_nhds _ hr
  obtain ⟨y,hy,hy'⟩ := (hn.and_eventually hb).exists
  exact ⟨B,hb,(fun _ ht => (hs ht).1),pathConnected_analytic_open isOpen_ball (convex_ball _ _)
    (fun _ ht => (hs ht).2.1) ⟨y,hy',hy⟩ hu fun _ ht => (hs ht).2.2⟩

theorem pathConnected_polynomial {p : MvPolynomial (Fin n) ℂ} (hx : MvPolynomial.eval x p ≠ 0) :
    IsPathConnected {y | MvPolynomial.eval y p ≠ 0} := by
  have hf : AnalyticOnNhd ℂ (fun y => MvPolynomial.eval y p) univ :=
    fun _ _ => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  have ho : IsOpen {y | MvPolynomial.eval y p ≠ 0} := isOpen_ne_fun (continuousOn_univ.mp hf.continuousOn) continuous_const
  simpa only [univ_inter] using pathConnected_analytic_open isOpen_univ convex_univ hf ⟨x,mem_univ _,hx⟩ ho fun _ _ h => h

end ZilberPink.PathCover

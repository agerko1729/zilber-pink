import ZilberPink.ADHGauge
import ZilberPink.ACSEquation
import ZilberPink.ACKGerm
import ZilberPink.CountEquations
import ZilberPink.ClassCounts

/-!
# One equation for a class count on a plot of period rank at most one

Perform the finite tests on the normalized filtration, in coordinates
where the plot has the same derivative rank as the period map.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter ComplexGerms LowerGauge Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Z : Subvariety X} {g : Vec d → X}

private def unpackGauge (v : Vec (r*r)) : Mat r := fun i j => v (finProdFinEquiv (i,j))

private theorem unpackGauge_pack (B : Mat r) : unpackGauge (pack B) = B := Matrix.ext (pack_apply B)

private theorem analytic_gauge_frame {b : Vec (r*r)} (C : Mat r) (hb : (unpackGauge b).det ≠ 0)
    (i j : Fin r) : AnalyticAt ℂ (fun z => (C * (unpackGauge z)⁻¹) i j) b := by
  let A := fun z => unpackGauge (b + z)
  have ha (i j : Fin r) : AnalyticAt ℂ (fun z => A z i j) 0 :=
    analyticAt_const.fun_add (analyticAt_pi_iff.mp analyticAt_id (finProdFinEquiv (i,j)))
  have h := analytic_mul_frame (A := fun _ => C) (fun _ _ => analyticAt_const)
    (analytic_inverse_frame ha (by simpa only [A, add_zero] using hb)) i j
  have hs : AnalyticAt ℂ (fun z : Vec (r*r) => z - b) b := analyticAt_id.fun_sub analyticAt_const
  simpa only [A, Function.comp_def, add_sub_cancel] using h.comp_of_eq hs (sub_self b)

theorem exists_classCount_equation (hw : V.weight = 0) (hp : V.data.p Z ≤ 1)
    (hg : M.Plot g) (hz : ∀ᶠ t in 𝓝 0, g t ∈ (Z : Set X)) (K l : ℕ) :
    ∃ b : Vec d → ℂ, AnalyticAt ℂ b 0 ∧ ∀ᶠ t in 𝓝 0, l ≤ V.classCount K (g t) ↔ b t = 0 := by
  let i := g 0
  let C := V.H i i
  have hi := V.covers i
  obtain ⟨R, hF, h₀, hm⟩ := V.exists_ranked_gauge hg hi hz
  let F := pack ∘ R
  let A := fun z => C * (unpackGauge z)⁻¹
  have he (t) : A (F t) = C * (R t)⁻¹ := by simp only [A, F, Function.comp_apply, unpackGauge_pack]
  have hv : ∀ᶠ t in 𝓝 0, A (F t) ∈ polarizedFrames 0 V.label (V.Q i) ∧
      V.classCount K (g t) = (boundedVectors V.label (V.Q i) (A (F t)) K).ncard := by
    filter_upwards [hm] with t ht
    rw [he, V.classCount_eq K ht.1]
    have hd : (C * (R t)⁻¹).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero (V.polarized _ _ hi).basis
        ((R t).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr ht.2.1)).ne_zero
    exact ⟨⟨hd, _, hw ▸ V.polarized _ _ ht.1, fun p => (ht.2.2.1 p).symm⟩,
      congrArg Set.ncard (boundedVectors_eq_of_step_eq (ht.2.2.1 0) K)⟩
  have hd : (unpackGauge (F 0)).det ≠ 0 := by simp [F, unpackGauge_pack, h₀]
  obtain ⟨S, hS, hs⟩ := exists_count_equations (analytic_gauge_frame C hd) hv.self_of_nhds.1 K l
  have h : ∀ᶠ t in 𝓝 0, l ≤ V.classCount K (g t) ↔ F t ∈ S := by
    filter_upwards [hv, hF.continuousAt.tendsto.eventually hs] with t ht hs
    rw [ht.2]
    exact (hs ht.1).symm
  by_cases hx : F 0 ∈ S
  · have hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ F t).toLinearMap.range ≤ 1 := by
      filter_upwards [hm] with t ht
      exact_mod_cast ht.2.2.2.trans hp
    obtain ⟨b, hb, he⟩ := exists_equation_of_rank_le_one hF hr hS hx
    exact ⟨b ∘ F, hb.comp hF, (h.and he).mono fun _ ht => ht.1.trans ht.2⟩
  have hn : F 0 ∉ closure S := mt hS.near_closed.self_of_nhds hx
  refine ⟨fun _ => 1, analyticAt_const, ?_⟩
  filter_upwards [h, hF.continuousAt.tendsto.eventually (isClosed_closure.isOpen_compl.mem_nhds hn)] with t ht hu
  exact iff_of_false (fun hy => hu (subset_closure (ht.mp hy))) one_ne_zero

end ZilberPink.Coordinates.Variation

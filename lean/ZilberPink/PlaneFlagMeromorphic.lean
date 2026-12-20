import ZilberPink.PlaneFlagGlue
import ZilberPink.PlaneBundleDegrees
import ZilberPink.ACHWeight
import ZilberPink.EAInverse
import ZilberPink.ACXEnds

/-!
# Meromorphic columns from local representatives of a flag
-/

namespace ZilberPink.Coordinates.PlaneFlag

open Function Set Filter PlaneBundle
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} (a : Fin r → ℤ) (P : Finset ℂ) (H : ℂ → Mat r)

structure LocalFrames : Prop where
  basis : ∀ z ∉ P, (H z).det ≠ 0
  localFrame : ∀ z, ∃ F : ℂ → Mat r, AnalyticAt ℂ F z ∧ (F z).det ≠ 0 ∧
    ∀ᶠ t in 𝓝 z, t ∉ P → ∀ p, step a (F t) p = step a (H t) p
  infinity : ∃ F : ℂ → Mat r, (∀ i j, MeromorphicAt (fun t => F t i j) 0) ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), (F t).det ≠ 0 ∧ ∀ p, step a (F t) p = step a (H t⁻¹) p

variable {F G : ℂ → Mat r} {z : ℂ}

theorem mero_mul (h : ∀ i j, MeromorphicAt (fun t => F t i j) z)
    (h' : ∀ i j, MeromorphicAt (fun t => G t i j) z) (i j) :
    MeromorphicAt (fun t => (F t * G t) i j) z := by
  simp only [Matrix.mul_apply]
  exact MeromorphicAt.fun_sum fun k _ => (h i k).mul (h' k j)

theorem mero_normal (h : ∀ i j, MeromorphicAt (fun t => F t i j) z) (B : Mat r) :
    MeromorphicAt (fun t => normal a (F t) B) z := by
  have hf (p : ℤ) (C : Mat r) (i j) : MeromorphicAt (fun t => glue a p (F t) C i j) z := by
    unfold glue
    split
    · exact h i j
    · exact MeromorphicAt.const _ _
  apply mero_matrix
  intro i j
  exact mero_mul (mero_mul (hf (a j) 0) (mero_inv (hf (a j) B))) (G := fun _ => B)
    (fun _ _ => MeromorphicAt.const _ _) i j

theorem analytic_normal (h : AnalyticAt ℂ F z) (hn : (F z).det ≠ 0) :
    AnalyticAt ℂ (fun t => normal a (F t) (F z)) z := by
  have hf (p : ℤ) (C : Mat r) : AnalyticAt ℂ (fun t => glue a p (F t) C) z := by
    refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
    unfold glue
    split
    · exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h i) j
    · exact analyticAt_const
  have hg (p : ℤ) : AnalyticAt ℂ (fun t => project a p (F t) (F z) * F z) z := by
    refine HodgeMinors.analytic_matrix_mul (HodgeMinors.analytic_matrix_mul (hf p 0) ?_) analyticAt_const
    exact (analytic_inv_frame_at hn).comp_of_eq (hf p (F z)) (glue_self ..)
  exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hg (a j)) i) j

variable {a P H} (h : LocalFrames a P H)

include h in
theorem LocalFrames.mero (B : Mat r) (z : ℂ) : MeromorphicAt (fun t => normal a (H t) B) z := by
  obtain ⟨F,ha,hn,he⟩ := h.localFrame z
  have hm (i j) := (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) j).meromorphicAt
  apply (mero_normal a hm B).congr
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,Fuchsian.eventually_off P z,
    ((analytic_det ha).continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with t ht ho hi
  exact normal_eq a B hi (h.basis t ho) (ht ho)

include h in
theorem LocalFrames.mero_infinity (B : Mat r) : MeromorphicAt (fun t : ℂ => normal a (H t⁻¹) B) 0 := by
  obtain ⟨F,ha,he⟩ := h.infinity
  obtain ⟨R,hR⟩ := Fuchsian.off_large P
  apply (mero_normal a ha B).congr
  filter_upwards [he,large_inv R] with t ht ho
  exact normal_eq a B ht.1 (h.basis _ (hR _ ho.le)) ht.2

include h in
theorem LocalFrames.normal_center : ∃ (B : Mat r) (z : ℂ), ∀ᶠ t in 𝓝 z, (normal a (H t) B).det ≠ 0 := by
  obtain ⟨z,hz⟩ := (Fuchsian.eventually_off P 0).exists
  obtain ⟨F,ha,hn,he⟩ := h.localFrame z
  have hb : (normal a (F z) (F z)).det ≠ 0 := by rwa [normal_self a hn]
  refine ⟨F z,z,?_⟩
  filter_upwards [he,P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz,
    (analytic_det ha).continuousAt.eventually_ne hn,
    (analytic_det (analytic_normal a ha hn)).continuousAt.eventually_ne hb] with t ht hp hd hb
  rwa [normal_eq a (F z) hd (h.basis t hp) (ht hp)] at hb

end
end ZilberPink.Coordinates.PlaneFlag

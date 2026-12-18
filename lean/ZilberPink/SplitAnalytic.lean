import ZilberPink.PeriodFrame
import ZilberPink.TorusOperator
import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Real analyticity of the Hodge torus in a flat marking

A pointwise splitting frame need not even be continuous. For each
filtration index we transport the splitting basis at the center by
the holomorphic frame on the upper part and by its conjugate on the
lower part. At the center the resulting matrix is the original
splitting frame, hence invertible nearby. Its two blocks determine
the projection onto the filtration step along the opposite conjugate
step. Differences of consecutive projections isolate the Hodge types.
-/

namespace ZilberPink.SplitAnalytic

open ZilberPink.Coordinates Set Filter Matrix
open scoped Topology

variable {r d : ℕ} (a : Fin r → ℤ)

/-- Act by the chosen scalar on each Hodge summand. -/
noncomputable def op (H : Mat r) (s : ℤ → ℂ) : Mat r :=
  H * diagonal (fun j => s (a j)) * H⁻¹

def above (p q : ℤ) : ℂ := if p ≤ q then 1 else 0

noncomputable def projector (H : Mat r) (p : ℤ) : Mat r := op a H (above p)

theorem op_columns (H : Mat r) (h : H.det ≠ 0) (s : ℤ → ℂ) (i j : Fin r) :
    (op a H s * H) i j = H i j * s (a j) := by
  rw [op, mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), mul_one, mul_diagonal]

theorem projector_fixes (H : Mat r) (h : H.det ≠ 0) (p : ℤ) {v : Vec r}
    (hv : v ∈ step a H p) : (projector a H p).mulVec v = v := by
  obtain ⟨u, hu, rfl⟩ := hv
  rw [mulVec_mulVec]
  ext i
  change (∑ j, (op a H (above p) * H) i j * u j) = ∑ j, H i j * u j
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : p ≤ a j
  · rw [op_columns a H h, above, if_pos hj, mul_one]
  · rw [hu j hj, mul_zero, mul_zero]

variable {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

/-- The conjugate of the complementary filtration step is killed by
the projection. Only the conjugation symmetry of the pieces is used. -/
theorem projector_kills (H : Mat r) (h : Polarized w a Q H) (p : ℤ) {v : Vec r}
    (hv : v ∈ step a H (w + 1 - p)) : (projector a H p).mulVec (star v) = 0 := by
  obtain ⟨u, hu, rfl⟩ := hv
  let C := H.map (starRingEnd ℂ)
  have hc : star (H.mulVec u) = C.mulVec (star u) := by
    funext i
    exact (starRingEnd ℂ).map_mulVec H u i
  rw [hc, mulVec_mulVec]
  ext i
  change (∑ j, (projector a H p * C) i j * star (u j)) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : w + 1 - p ≤ a j
  · have hv := h.realForm _ _ (column_in_piece a H j)
    have he := (column_action_iff a H (projector a H p) (above p)).mp
      (op_columns a H h.basis (above p)) _ _ hv
    rw [above, if_neg (by omega : ¬ p ≤ w - a j), zero_smul] at he
    have hij : (projector a H p * C) i j = 0 := congrFun he i
    rw [hij, zero_mul]
  · rw [hu j hj, star_zero, mul_zero]

/-- Column transport using two frames of the filtration sends each
step at the source to the corresponding step at the target. -/
theorem transport_step (B₀ B : Mat r) (h : B₀.det ≠ 0) {p : ℤ} {v : Vec r}
    (hv : v ∈ step a B₀ p) : (B * B₀⁻¹).mulVec v ∈ step a B p := by
  obtain ⟨u, hu, rfl⟩ := hv
  rw [mulVec_mulVec, mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), mul_one]
  exact ⟨u, hu, rfl⟩

/-- The two blocks transport the center columns by the frame change
or its conjugate, according to their original Hodge indices. -/
noncomputable def adapted (p : ℤ) (H₀ T : Mat r) : Mat r := fun i j =>
  if p ≤ a j then T.mulVec (H₀.col j) i else star (T.mulVec (star (H₀.col j)) i)

theorem adapted_one (p : ℤ) (H₀ : Mat r) : adapted a p H₀ 1 = H₀ := by
  ext i j
  simp [adapted, col]

theorem adapted_columns (p : ℤ) (H₀ H B₀ B : Mat r)
    (h₀ : Polarized w a Q H₀) (h : Polarized w a Q H)
    (hb : B₀.det ≠ 0) (he₀ : ∀ q, step a B₀ q = step a H₀ q)
    (he : ∀ q, step a B q = step a H q) :
    projector a H p * adapted a p H₀ (B * B₀⁻¹) =
      adapted a p H₀ (B * B₀⁻¹) * diagonal (fun j => above p (a j)) := by
  let T := B * B₀⁻¹
  let A := adapted a p H₀ T
  have maps : ∀ q v, v ∈ step a H₀ q → T.mulVec v ∈ step a H q := by
    intro q v hv
    rw [← he₀] at hv
    rw [← he]
    exact transport_step a B₀ B hb hv
  ext i j
  rw [mul_diagonal]
  change (projector a H p).mulVec (A.col j) i = (A.col j) i * above p (a j)
  by_cases hj : p ≤ a j
  · have hc : A.col j = T.mulVec (H₀.col j) := by funext k; exact if_pos hj
    have hv := maps p (H₀.col j) (piece_le_step hj (column_in_piece a H₀ j))
    rw [hc, projector_fixes a H h.basis p hv, above, if_pos hj, mul_one]
  · have hc : A.col j = star (T.mulVec (star (H₀.col j))) := by funext k; exact if_neg hj
    have hv := h₀.realForm _ _ (column_in_piece a H₀ j)
    have hq := maps (w + 1 - p) (star (H₀.col j))
      (piece_le_step (by omega : w + 1 - p ≤ w - a j) hv)
    rw [hc, projector_kills a H h p hq, above, if_neg hj, mul_zero]
    rfl


/-- Entrywise real analyticity of a matrix on a complex coordinate space. -/
def AnalyticMatrix (A : Vec d → Mat r) (u : Vec d) : Prop :=
  ∀ i j, AnalyticAt ℝ (fun t => A t i j) u

variable {A B H : Vec d → Mat r} {u : Vec d}

namespace AnalyticMatrix

theorem const (C : Mat r) : AnalyticMatrix (fun _ => C) u :=
  fun _ _ => analyticAt_const

theorem mul (ha : AnalyticMatrix A u) (hb : AnalyticMatrix B u) :
    AnalyticMatrix (fun t => A t * B t) u := by
  intro i j
  simp_rw [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (ha i k).fun_mul (hb k j)

theorem det (ha : AnalyticMatrix A u) : AnalyticAt ℝ (fun t => (A t).det) u := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  exact Finset.analyticAt_fun_prod _ fun i _ => ha (σ i) i

theorem inv (ha : AnalyticMatrix A u) (hn : (A u).det ≠ 0) :
    AnalyticMatrix (fun t => (A t)⁻¹) u := by
  intro i j
  have hadj : AnalyticAt ℝ (fun t => (A t).adjugate i j) u := by
    simp_rw [Matrix.adjugate_apply]
    apply AnalyticMatrix.det
    intro k l
    simp_rw [Matrix.updateRow_apply]
    by_cases h : k = j
    · simp only [if_pos h]; exact analyticAt_const
    · simp only [if_neg h]; exact ha k l
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (ha.det.inv hn).mul hadj

theorem mulVec (ha : AnalyticMatrix A u) (v : Vec r) (i : Fin r) :
    AnalyticAt ℝ (fun t => (A t).mulVec v i) u := by
  change AnalyticAt ℝ (fun t => ∑ j, A t i j * v j) u
  exact Finset.analyticAt_fun_sum _ fun j _ => (ha i j).fun_mul analyticAt_const

theorem adapted (ha : AnalyticMatrix A u) (p : ℤ) (H₀ : Mat r) :
    AnalyticMatrix (fun t => SplitAnalytic.adapted a p H₀ (A t)) u := by
  intro i j
  by_cases h : p ≤ a j
  · simp only [SplitAnalytic.adapted, if_pos h]
    exact ha.mulVec _ _
  · simp only [SplitAnalytic.adapted, if_neg h]
    exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
      (ha.mulVec (star (H₀.col j)) i)

theorem op (ha : AnalyticMatrix A u) (hn : (A u).det ≠ 0) (s : ℤ → ℂ) :
    AnalyticMatrix (fun t => SplitAnalytic.op a (A t) s) u :=
  (ha.mul (const _)).mul (ha.inv hn)

end AnalyticMatrix

/-- It is enough to have a regular frame for the filtration and
pointwise opposed Hodge pieces. The splitting frame is arbitrary. -/
theorem analytic_projector (hB : AnalyticMatrix B u) (hb : (B u).det ≠ 0)
    (hf : ∀ᶠ t in 𝓝 u, ∀ q, step a (B t) q = step a (H t) q)
    (hpol : ∀ᶠ t in 𝓝 u, Polarized w a Q (H t)) (p : ℤ) :
    AnalyticMatrix (fun t => projector a (H t) p) u := by
  let A := fun t => adapted a p (H u) (B t * (B u)⁻¹)
  have he : A u = H u := by
    unfold A
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb), adapted_one]
  have h₀ := hpol.self_of_nhds
  have ha₀ : (A u).det ≠ 0 := he.symm ▸ h₀.basis
  have ha : AnalyticMatrix A u := (hB.mul (AnalyticMatrix.const _)).adapted a p (H u)
  have hu : ∀ᶠ t in 𝓝 u, (A t).det ≠ 0 := ha.det.continuousAt.eventually_ne ha₀
  have heq : (fun t => op a (A t) (above p)) =ᶠ[𝓝 u] (fun t => projector a (H t) p) := by
    filter_upwards [hu, hf, hpol] with t ht hf' hpol'
    have hcols : projector a (H t) p * A t = A t * diagonal (fun j => above p (a j)) :=
      adapted_columns a p _ _ _ _ h₀ hpol' hb hf.self_of_nhds hf'
    rw [op, ← hcols, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht), mul_one]
  intro i j
  exact (ha.op a ha₀ (above p) i j).congr
    (heq.mono (fun _ ht => congrArg (fun T : Mat r => T i j) ht))


theorem op_entry (H : Mat r) (s : ℤ → ℂ) (i j : Fin r) :
    op a H s i j = ∑ k, s (a k) * (H i k * H⁻¹ k j) := by
  rw [op, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_diagonal, mul_comm (H i k), mul_assoc]

/-- Recover the action of any scalar function of the Hodge index
from the nested projections. Missing indices contribute nothing. -/
theorem op_eq_sum (H : Mat r) (s : ℤ → ℂ) (i j : Fin r) :
    op a H s i j = ∑ p ∈ Finset.univ.image a,
      s p * (projector a H p i j - projector a H (p + 1) i j) := by
  simp only [projector, op_entry, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (a k)]
  · simp [above]
  · intro p _ hp
    have he : above p (a k) = above (p + 1) (a k) := by
      by_cases h : p ≤ a k
      · rw [above, above, if_pos h, if_pos (by omega)]
      · rw [above, above, if_neg h, if_neg (by omega)]
    rw [he, sub_self, mul_zero]
  · exact fun h => (h (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)).elim

theorem analytic_op (hB : AnalyticMatrix B u) (hb : (B u).det ≠ 0)
    (hf : ∀ᶠ t in 𝓝 u, ∀ q, step a (B t) q = step a (H t) q)
    (hpol : ∀ᶠ t in 𝓝 u, Polarized w a Q (H t)) (s : ℤ → ℂ) :
    AnalyticMatrix (fun t => op a (H t) s) u := by
  intro i j
  simp_rw [op_eq_sum]
  apply Finset.analyticAt_fun_sum
  intro p _
  exact analyticAt_const.mul ((analytic_projector a hB hb hf hpol p i j).sub
    (analytic_projector a hB hb hf hpol (p + 1) i j))

/-- The neighborhood is independent of the scalar function on the
Hodge indices, hence in particular of the torus parameter. -/
theorem eventually_analytic_op (hB : AnalyticMatrix B u)
    (hf : ∀ᶠ t in 𝓝 u, (B t).det ≠ 0 ∧ ∀ q, step a (B t) q = step a (H t) q)
    (hpol : ∀ᶠ t in 𝓝 u, Polarized w a Q (H t)) :
    ∀ᶠ t in 𝓝 u, ∀ s, AnalyticMatrix (fun x => op a (H x) s) t := by
  have ha : ∀ᶠ t in 𝓝 u, AnalyticMatrix B t :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => (hB i j).eventually_analyticAt))
  filter_upwards [ha, hf.eventually_nhds, hpol.eventually_nhds] with t ht hft hpt
  exact analytic_op a ht hft.self_of_nhds.1 (hft.mono fun _ h => h.2) hpt

end ZilberPink.SplitAnalytic

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r d : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {B H : Vec d → Mat r}

/-- A holomorphic frame of the flag suffices even though the splitting
columns themselves have no assumed regularity. -/
theorem HorizontalFrame.eventually_torusOperator_analyticAt (hb : HorizontalFrame a H B)
    (hp : ∀ᶠ t in 𝓝 (0 : Vec d), Polarized w a Q (H t)) :
    ∀ᶠ u in 𝓝 (0 : Vec d), ∀ (z : ℂ) (k l : Fin r),
      AnalyticAt ℝ (fun t => torusOperator w a (H t) z k l) u := by
  have ha : SplitAnalytic.AnalyticMatrix B 0 := fun i j => (hb.analytic i j).restrictScalars
  filter_upwards [SplitAnalytic.eventually_analytic_op a ha hb.flags hp] with u hu z k l
  exact hu (fun p => z ^ p * (star z) ^ (w - p)) k l

namespace Variation

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {i : X} {f : Vec d → X}

/-- One ball works for every torus parameter. The determinant of the
pointwise splitting frame is nonzero there by `V.polarized`. -/
theorem exists_ball_torusOperator (hf : M.Plot f) (hi : f 0 ∈ V.patch i) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ t ∈ Metric.ball 0 ε, f t ∈ V.patch i) ∧
      (∀ z k l, AnalyticOnNhd ℝ (fun t => torusOperator V.weight V.label (V.H i (f t)) z k l)
        (Metric.ball 0 ε)) := by
  have hpatch := hf.eventually_of_near (V.openPatch i _ hi)
  obtain ⟨B, hb⟩ := V.transversality i d f hf hpatch
  have hp : ∀ᶠ t in 𝓝 (0 : Vec d), Polarized V.weight V.label (V.Q i) (V.H i (f t)) :=
    hpatch.mono (fun t ht => V.polarized i (f t) ht)
  obtain ⟨ε, he, hε⟩ :=
    Metric.mem_nhds_iff.mp (hpatch.and (hb.eventually_torusOperator_analyticAt hp))
  exact ⟨ε, he, fun _ ht => (hε ht).1, fun z k l _ ht => (hε ht).2 z k l⟩

theorem torusOperator_analyticAt (hf : M.Plot f) (hi : f 0 ∈ V.patch i)
    (z : ℂ) (k l : Fin r) :
    AnalyticAt ℝ (fun t => torusOperator V.weight V.label (V.H i (f t)) z k l) 0 := by
  obtain ⟨ε, he, _, h⟩ := V.exists_ball_torusOperator hf hi
  exact h z k l 0 (Metric.mem_ball_self he)

/-- A plot defined around every point of a region in one marking gives
real-analytic operators throughout the region. -/
theorem torusOperator_analyticOnNhd {U : Set (Vec d)}
    (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v))) (hi : ∀ t ∈ U, f t ∈ V.patch i)
    (z : ℂ) (k l : Fin r) :
    AnalyticOnNhd ℝ (fun t => torusOperator V.weight V.label (V.H i (f t)) z k l) U := by
  intro t ht
  have h := V.torusOperator_analyticAt (i := i) (hf t ht) (by simpa using hi t ht) z k l
  have hsub : AnalyticAt ℝ (fun x : Vec d => x - t) t := analyticAt_id.sub analyticAt_const
  have h' := h.comp_of_eq hsub (sub_self t)
  simpa [Function.comp_def] using h'

end Variation
end ZilberPink.Coordinates

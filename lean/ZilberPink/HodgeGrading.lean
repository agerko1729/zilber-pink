import ZilberPink.SplitAnalytic

/-!
# The grading of the Hodge circle

The eigenvalue on the summand with Hodge indices `(p,w-p)` is
their difference. Although the splitting columns need not be
holomorphic, the grading is real analytic on holomorphic plots.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r d : ℕ}

/-- The grading acts by the circle weights in the splitting frame. -/
noncomputable def grade (w : ℤ) (a : Fin r → ℤ) (B : Mat r) : Mat r :=
  B * Matrix.diagonal (fun j => ((2 * a j - w : ℤ) : ℂ)) * B⁻¹

variable {w : ℤ} {a b : Fin r → ℤ} {B D : Mat r}

theorem grade_piece (w : ℤ) (hB : B.det ≠ 0) {p : ℤ} {v : Vec r}
    (hv : v ∈ piece a B p) : (grade w a B).mulVec v = ((2 * p - w : ℤ) : ℂ) • v := by
  apply (column_action_iff a B _ (fun q => ((2 * q - w : ℤ) : ℂ))).mp _ p v hv
  intro i j
  rw [grade, mul_assoc, B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB), mul_one, Matrix.mul_diagonal]

/-- A change of marking transports the grading by conjugation. -/
theorem RationalChange.act_grade (e : RationalChange r) (w : ℤ)
    (hB : B.det ≠ 0) (hD : D.det ≠ 0)
    (hm : ∀ p, e.l.mulVec '' piece a B p = piece b D p) :
    e.act (grade w a B) = grade w b D := by
  have he : e.act (grade w a B) * D = D * Matrix.diagonal (fun j => ((2 * b j - w : ℤ) : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    apply (column_action_iff b D _ (fun q => ((2 * q - w : ℤ) : ℂ))).mpr _ i j
    intro p v hv
    rw [← hm] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [Matrix.mulVec_mulVec, RationalChange.act, mul_assoc, e.vl, mul_one, ← Matrix.mulVec_mulVec,
      grade_piece w hB hu, Matrix.mulVec_smul]
  have h := congrArg (· * D⁻¹) he
  dsimp only at h
  rw [mul_assoc, D.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hD), mul_one] at h
  exact h

theorem HorizontalFrame.eventually_grade_analyticAt {H S : Vec d → Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} (hb : HorizontalFrame a H S)
    (hp : ∀ᶠ t in 𝓝 (0 : Vec d), Polarized w a Q (H t)) :
    ∀ᶠ u in 𝓝 (0 : Vec d), ∀ i j, AnalyticAt ℝ (fun t => grade w a (H t) i j) u := by
  have ha : SplitAnalytic.AnalyticMatrix S 0 := fun i j => (hb.analytic i j).restrictScalars
  filter_upwards [SplitAnalytic.eventually_analytic_op a ha hb.flags hp] with u hu i j
  exact hu (fun p => ((2 * p - w : ℤ) : ℂ)) i j

theorem Variation.grade_analyticAt {X : Type*} [TopologicalSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {i : X} {f : Vec d → X}
    (hf : M.Plot f) (hi : f 0 ∈ V.patch i) (j k : Fin r) :
    AnalyticAt ℝ (fun t => grade V.weight V.label (V.H i (f t)) j k) 0 := by
  have h := hf.eventually_of_near (V.openPatch i _ hi)
  obtain ⟨S, hS⟩ := V.transversality i d f hf h
  exact (hS.eventually_grade_analyticAt (h.mono fun _ ht => V.polarized i _ ht)).self_of_nhds j k

end ZilberPink.Coordinates

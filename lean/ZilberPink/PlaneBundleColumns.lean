import ZilberPink.PlaneBundleFrame

/-!
# Column and determinant operations in a bundle atlas
-/

namespace ZilberPink.Coordinates.PlaneBundle.Atlas

open Function Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {r : ℕ} (A : Atlas r)

def RegularMatrix (F : ℂ → Mat r) : Prop := ∀ j, A.RegularSection (fun t i => F t i j)

def localDet (F : ℂ → Mat r) (i : A.ι) (z : ℂ) : ℂ := ((A.B i z)⁻¹ * F z).det

theorem localDet_ne_iff (F : ℂ → Mat r) {i : A.ι} {z : ℂ} (h : z ∈ A.U i) :
    A.localDet F i z ≠ 0 ↔ (F z).det ≠ 0 := by
  rw [localDet,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,mul_ne_zero_iff]
  exact and_iff_right (inv_ne_zero (A.basis i z h))

variable {A} {F : ℂ → Mat r} {z : ℂ}

theorem RegularMatrix.analytic (h : A.RegularMatrix F) {i : A.ι} (hz : z ∈ A.U i) :
    AnalyticAt ℂ (fun t => (A.B i t)⁻¹ * F t) z :=
  analyticAt_pi_iff.mpr fun u => analyticAt_pi_iff.mpr fun v => analyticAt_pi_iff.mp ((h v).1 i z hz) u

theorem RegularMatrix.det (h : A.RegularMatrix F) {i : A.ι} (hz : z ∈ A.U i) :
    AnalyticAt ℂ (A.localDet F i) z := analytic_det (h.analytic hz)

theorem RegularMatrix.mero (h : A.RegularMatrix F) (i j : Fin r) :
    MeromorphicAt (fun t : ℂ => ((A.B A.last t⁻¹)⁻¹ * F t⁻¹) i j) 0 := (h j).2 i

theorem RegularMatrix.mero_inv (h : A.RegularMatrix F) (i j : Fin r) :
    MeromorphicAt (fun t : ℂ => ((F t⁻¹)⁻¹ * A.B A.last t⁻¹) i j) 0 := by
  apply (PlaneBundle.mero_inv h.mero i j).congr
  filter_upwards [A.exterior_inv] with t ht
  rw [Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A.basis _ _ ht))]

theorem RegularMatrix.combine (h : A.RegularMatrix F) (v : Vec r) :
    A.RegularSection (fun t => (F t).mulVec v) := by
  have he (i : A.ι) (t : ℂ) :
      A.coord i (fun u => (F u).mulVec v) t = ((A.B i t)⁻¹ * F t).mulVec v := Matrix.mulVec_mulVec ..
  constructor
  · intro i t ht
    apply analyticAt_pi_iff.mpr
    intro j
    simp_rw [he,Matrix.mulVec,dotProduct]
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (h.analytic ht) j) k).mul analyticAt_const
  intro j
  simp_rw [he,Matrix.mulVec,dotProduct]
  exact MeromorphicAt.fun_sum fun k _ => (h.mero j k).mul (MeromorphicAt.const _ _)

theorem RegularMatrix.update (h : A.RegularMatrix F) {f : ℂ → Vec r} (hf : A.RegularSection f) (k : Fin r) :
    A.RegularMatrix (fun t => (F t).updateCol k (f t)) := by
  intro j
  simp_rw [Matrix.updateCol_apply]
  by_cases he : j = k
  · simp only [if_pos he]; exact hf
  · simp only [if_neg he]; exact h j

def RegularMatrix.frame (h : A.RegularMatrix F) (he : ∀ z, (F z).det ≠ 0) : A.Frame :=
  ⟨F,he,fun _ _ ht => h.analytic ht,h.mero,h.mero_inv⟩

end
end ZilberPink.Coordinates.PlaneBundle.Atlas

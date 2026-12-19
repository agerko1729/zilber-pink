import ZilberPink.ACVGradedForm
import ZilberPink.ACVGrowth

/-!
# The weight filtration of the nilpotent grading
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix Filter
open scoped Topology

noncomputable section

variable {r : ℕ} {N : Mat r} (D : Chains N)

def Below (k : ℤ) (v : Vec r) : Prop := ∀ s, k < D.grade s → D.B.coord s v = 0

theorem coord_ext {u v : Vec r} (h : ∀ s, D.B.coord s u = D.B.coord s v) : u = v :=
  D.B.repr.injective (Finsupp.ext h)

theorem project_coord (k : ℤ) (s : D.Index) (v : Vec r) :
    D.B.coord s ((D.project k).mulVec v) = if D.grade s = k then D.B.coord s v else 0 := by
  simp only [project,D.graded_coord,ite_mul,one_mul,zero_mul]

theorem project_sum (v : Vec r) : ∑ k ∈ D.weights, (D.project k).mulVec v = v := by
  apply D.coord_ext
  intro s
  simp [map_sum,D.project_coord,D.grade_mem]

theorem Y_project (k : ℤ) (v : Vec r) : D.Y.mulVec ((D.project k).mulVec v) = (k:ℂ) • (D.project k).mulVec v := by
  apply D.coord_ext
  intro s
  simp only [Y,D.graded_coord,D.project_coord,map_smul,smul_eq_mul]
  split <;> simp_all

theorem project_N (k : ℤ) : D.project k * N = N * D.project (k+2) := by
  rw [project,D.graded_shift]
  have he : (fun j : ℤ => if j-2 = k then (1:ℂ) else 0) = fun j => if j = k+2 then 1 else 0 := by
    funext j
    simp only [sub_eq_iff_eq_add]
  rw [he]
  rfl

theorem project_above {k b : ℤ} {v : Vec r} (h : D.Below k v) (hb : k < b) : (D.project b).mulVec v = 0 := by
  apply D.coord_ext
  intro s
  rw [D.project_coord,map_zero]
  split
  · rename_i he
    exact h s (he.symm ▸ hb)
  rfl

theorem below_of_project {k : ℤ} {v : Vec r} (h : ∀ b, k < b → (D.project b).mulVec v = 0) : D.Below k v := by
  intro s hs
  have he := congrArg (D.B.coord s) (h _ hs)
  simpa only [D.project_coord,ite_true,map_zero] using he

theorem N_below {k : ℤ} {v : Vec r} (h : D.Below k v) : D.Below (k-2) (N.mulVec v) := by
  refine D.below_of_project fun b hb => ?_
  rw [mulVec_mulVec,D.project_N,← mulVec_mulVec,D.project_above h (by omega : k < b+2),mulVec_zero]

theorem leading_limit (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)
    {k : ℤ} {v : Vec r} (h : D.Below k v) :
    Tendsto (fun n => (radius n:ℂ)^(-k) • (D.change hr n).l.mulVec v) atTop (𝓝 ((D.project k).mulVec v)) := by
  apply D.tendsto_coord
  intro s
  simp only [map_smul,change,dilation,D.graded_coord,smul_eq_mul,← mul_assoc,
    ← zpow_add₀ (radius_ne _),D.project_coord]
  rcases lt_trichotomy (D.grade s) k with he | he | he
  · rw [if_neg he.ne]
    simpa only [zero_mul] using (negative_power (by omega : -k + D.grade s < 0)).mul_const (D.B.coord s v)
  · simp [he]
  simp [h s he]

end
end ZilberPink.Coordinates.WeightEstimate.Chains

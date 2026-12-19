import ZilberPink.RayDegreeSize
import ZilberPink.RayDegreeEstimate

/-!
# Frozen ray tests on a strip with a bounded transverse parameter
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Tower
variable {k d : ℕ}

abbrev Expr (k d : ℕ) := Args k d → (Fin k → ℝ) → ℂ

def Y (z : Vec k) : Fin k → ℝ := fun i => (z i).im

def OnStrip (z : Vec k) (R D : ℝ) := (∀ i, |(z i).re| ≤ R) ∧ ∀ i, D ≤ Y z i

def Tests (f : Expr k d) (ν : Index k → ℤ) (R D δ : ℝ) (v : ℕ → ℝ)
    (E : Set (Index k)) : Prop :=
  ∀ I ∈ E, I.Nonempty → ∀ z, OnStrip z R D → ∀ u, ‖u‖ ≤ δ →
    ∀ m : Fin k → ℕ, (∀ i, 0 < m i) → ∃ C : ℝ, ∀ᶠ n in atTop,
      ‖f (freeze I (arg z u)) (along I (Y z) (fun i => m i) (v n))‖ ≤ C * v n ^ ν I

/-- The implicit last face is the full set. An empty face cannot yield
    a positive degree, but its weight must be nonnegative if it is tested. -/
def Allowed (ν : Index k → ℤ) (T : List (Index k)) :=
  0 ≤ ν ∅ ∨ ∀ I, I = Finset.univ ∨ I ∈ T → I.Nonempty

def Bound (f : Expr k d) (ν : Index k → ℤ) (R : ℝ) (E : Set (Index k)) : Prop :=
  ∃ B C ε : ℝ, 1 < B ∧ 0 < C ∧ 0 < ε ∧ ∀ T : List (Index k),
    T.Pairwise (· ⊆ ·) → Allowed ν T → (∀ I, I = Finset.univ ∨ I ∈ T → I ∈ E) → ∀ y, admissible y B T →
      ∀ z, InStrip z y T R → ∀ u, ‖u‖ ≤ ε → ‖f (arg z u) (Y z)‖ ≤ C * factor y ν T

theorem OnStrip.box {z : Vec k} {R B ε : ℝ} (h : OnStrip z R B) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (he : Real.exp (-B) ≤ ε) {u : Vec d} (hu : ‖u‖ ≤ ε) :
    arg z u ∈ RayDegree.box k d R ε := by
  have ha : ‖down z‖ ≤ ε := (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hu)).mpr
    fun i => (down_bound z i hB (h.2 i)).trans he
  have hx : ‖fun i => (z i).re‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr h.1
  simpa [arg,RayDegree.box,Prod.norm_def] using And.intro (max_le ha hu) hx
end
end ZilberPink.Coordinates.JointCusp.RayDegree

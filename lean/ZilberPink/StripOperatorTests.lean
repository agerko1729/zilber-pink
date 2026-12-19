import ZilberPink.TowerBasisTower
import ZilberPink.StripOperatorTube
import ZilberPink.StripOperatorNumerator
import ZilberPink.StripOperatorPolynomial

/-!
# Extrapolating the estimates for the operator numerator over a chain of faces
-/

namespace ZilberPink.Coordinates.JointCusp.StripOperator

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix StepFrame RayDegree WeightEstimate
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

variable {w : ℤ} {a : Fin r → ℤ} {τ : Equiv.Perm (Fin r)}
  {Q : Matrix (Fin r) (Fin r) ℚ} {N : Fin k → Mat r} {H F : Vec k × Vec d → Mat r}
  (h : Pencils w a Q H (fun i => NormedSpace.exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)
  (D : FaceSystem N) (hτ : ∀ i, a (τ i) = w-a i)
  {e : ℤ → Tower.Index k → ℤ} {T : List (Tower.Index k)}
def Upper (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (N : Fin k → Mat r)
    (F : Vec k × Vec d → Mat r) (e : ℤ → Tower.Index k → ℤ) :=
  ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ (I : Finset (Fin k)) (m : Fin k → ℕ),
    (∀ i, i ∈ I ↔ 0 < m i) → ∀ z : Vec k, (∀ i, if i ∈ I then 0 ≤ (z i).im else 0 < (z i).im) →
      JointCusp.freeze I (down z) = x.1 → ∀ p : ℤ, ∃ C : ℝ, ∀ᶠ n in atTop,
        ‖(matrix a τ p (action N (z + vertical n • index m) * F x)).det‖^2 ≤ C * height n ^ e p I

def total (a : Fin r → ℤ) (e : ℤ → Tower.Index k → ℤ) := fun I => ∑ p ∈ levels a, e p I

include h hn hF hτ

theorem scalar_bound (hg : Upper a τ N F e) {R : ℝ} (hR : 0 ≤ R)
    (q : Bool) (v : Vec r) (j : Tower.Index k → ℤ)
    (hj : ∀ I ∈ T ++ [Finset.univ], if q then v ∈ (D.chains I).level (j I) else j I = 0) (l : Fin r) :
    Bound (scalar w a τ q N F v l) (fun I => total a e I + j I) R {I | I ∈ T ++ [Finset.univ]} := by
  obtain ⟨B,δ,hB,hδ,he⟩ := tube ((h.face_limit_weighted hn hF).and hg) hR
  apply Tests.bound (D := B) _ (poly_scalar hn hF q v l R) hR hδ height_large
  intro I hI _ z hz u hu m hm
  let m' := cut I m
  let z' := anchor I z
  let x := (RayDegree.freeze I (arg z u)).1
  have he' := he z hz u hu I
  have ht : ∀ i, i ∈ I ↔ 0 < m' i := support I m hm
  have hs := anchor_height I z fun i => (zero_lt_one.trans hB).trans_le (hz.2 i)
  have hx := anchor_freeze I z u
  obtain ⟨L⟩ := exists_chains (hn.rational_ray m') (nilpotent_generator hn.commute hn.nilp _)
  have hh : if q then v ∈ L.level (j I) else j I = 0 := by
    rw [← h.weighted_level hn ht (D.chains I) L]
    exact hj I hI
  have ha := he'.1 I m' ht z' hs hx L
  have hb := he'.2 I m' ht z' hs hx
  obtain ⟨C,_,hC⟩ := probe_growth hn hτ ha hb q v hh
  refine ⟨C,hC.mono fun n hn' => ?_⟩
  rw [scalar,orbit,translate]
  exact (norm_le_pi_norm _ l).trans hn'
end
end ZilberPink.Coordinates.JointCusp.StripOperator

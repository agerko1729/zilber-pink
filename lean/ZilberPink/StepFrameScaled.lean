import ZilberPink.StepFrameTransport
import ZilberPink.StepFrameLog

/-!
# Bounds on basis changes and logarithms after normalizing the face weights
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open Module Tower
variable {k : ℕ} {N : Fin k → Mat r} {D : FaceSystem N}
  {b c : Basis (Fin r) ℂ (Vec r)} {T : List (Index k)} {m : Fin r → Index k → ℤ}
  (hb : D.Adapted (T ++ [Finset.univ]) b m) (hc : D.Adapted (T ++ [Finset.univ]) c m)
  {y : Index k → ℝ} (hy : admissible y 1 T)

def weights (m : Fin r → Index k → ℤ) (y : Index k → ℝ) (T : List (Index k)) :=
  fun i => factor y (m i) T

include hb hc hy

theorem scaled (A : Mat r) (d : Index k → ℤ) {x : ℝ} (hx : 0 ≤ x) (he : factor y d T = x^2)
    (hA : ∀ I ∈ T ++ [Finset.univ], ∀ j,
      MapsTo A.mulVec ((D.chains I).level j) ((D.chains I).level (j - d I)))
    (i j : Fin r) :
    ‖transfer b c (weights m y T) A i j‖ * x ≤ ‖c.coord i (A.mulVec (b j))‖ := by
  refine transfer_bound _ _ _ (fun _ => factor_pos _ hy zero_lt_one) _ _ _ hx fun hn => ?_
  change factor y (m i) T * x^2 ≤ factor y (m j) T
  rw [← he,← factor_product hy]
  refine factor_comp hy fun I hI => ?_
  have hv := hA I hI _ ((hb I hI).column j)
  exact (le_sub_iff_add_le).mp (le_of_not_gt fun hi => hn (((hc I hI) _ _).mp hv _ hi))

theorem scaled_log (hn : Logs N) (ht : T.Pairwise (· ⊆ ·)) (t : Fin k) (i j : Fin r) :
    ‖transfer b c (weights m y T) (N t) i j‖ * height y T t ≤ ‖c.coord i ((N t).mulVec (b j))‖ :=
  scaled hb hc hy (N t) _ (zero_le_one.trans (height_ge hy t)) (factor_height hy t 2 ht)
    (fun I _ j => shift D hn t I j) i j
end
end ZilberPink.Coordinates.JointCusp.StepFrame

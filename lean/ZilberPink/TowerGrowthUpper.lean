import ZilberPink.TowerGrowthEqual
import ZilberPink.TowerGrowthString

/-! # Sharp upper estimates with arbitrary relative rates of growth -/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Matrix NormedSpace WeightEstimate DiskMetric Tower

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (D : FaceSystem N)
    {T : List (Tower.Index k)} (ht : T.Pairwise (· ⊆ ·)) (m : Tower.Index k → ℤ) (R : ℝ)

include hn ht

theorem tower_upper : D.intersection (T ++ [Finset.univ]) m ≤ h.growth T m R := by
  induction T generalizing m R with
  | nil => exact h.tower_initial hn D m R
  | cons I T ih =>
    have hg := pairwise ht
    obtain ⟨hi,hh⟩ := List.pairwise_cons.mp hg
    refine D.real_strings hn hg fun l n hl hg v hv hr hk => ?_
    refine h.tower_string hn (hi _ (first_mem T)) hl hg hr hk fun i _ => ?_
    apply ih (List.pairwise_cons.mp ht).2
    simpa only [add_sub_assoc] using D.power_mem hi i hv

end ZilberPink.Coordinates.JointCusp.Pencils

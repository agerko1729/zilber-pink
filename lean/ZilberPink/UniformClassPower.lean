import ZilberPink.UniformClassStrip
import ZilberPink.CuspEquationsData

/-!
# Bounded classes at independently powered normal crossings

No relation among face filtrations or approach rates is assumed.
-/

namespace ZilberPink.Coordinates

open Matrix NormedSpace Filter WeightDescent HodgeMinors
open scoped Topology

namespace JointCusp

variable {r k d : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

theorem Pencils.boundedOffsets (h : Pencils 0 a Q H (fun i => exp (N i))) (hn : Logs N)
    (hF : Unwinds a H N F) (hk : 0 < k) : BoundedOffsets a Q H N := by
  intro K
  obtain ⟨B,C,S,hh⟩ := h.finite_strip hn hF (p := 0) (by simp) hk zero_le_one K
  refine ⟨C,S,?_⟩
  filter_upwards [hh,lifts_large B] with x hx hz he v hv
  exact hx _ (down_lifts (divisor_ne.mp he)) (hz he) (fun _ => logCoord_re _) v hv.1 hv.2.1 hv.2.2

end JointCusp

theorem Variation.PowerCusp.bounded {X : Type} [TopologicalSpace X] {r k d n : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {f : Vec k × Vec d → X} (P : V.PowerCusp f)
    (hw : V.weight = 0) (hk : 0 < k) : P.Bounded :=
  (hw ▸ P.pencils).boundedOffsets P.logs P.unwinds hk

end ZilberPink.Coordinates

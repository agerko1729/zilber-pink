import ZilberPink.BKUFieldParallelChart
import ZilberPink.BKUFieldParallel

/-!
# First-order reality is equivalent to local constancy under conjugation
-/

namespace ZilberPink.Coordinates.FieldTransport

open Function Set Filter
open scoped Topology
noncomputable section

open Specialization Matrix
variable {m n d r : ℕ}

variable {w : Vec n} {A S : Vec d → Mat r} {C : Chart w d} {u : Vec r}

/-- This concerns the simultaneous arithmetic orbit of the base
and one de Rham column. The acted-on tuple is restricted to a
neighborhood of the initial tuple. -/
theorem firstOrderReal_iff_parallel (D : BaseDeRham C.g A S)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hi : (A 0).det ≠ 0) (hu : star u = u) :
    FirstOrderReal C A u ↔ Parallel C A u := by
  refine ⟨fun h => ?_,fun h => h.firstOrderReal hu⟩
  obtain ⟨_,F,hF⟩ := exists_regular_chart (origin w A u)
  obtain ⟨p,hp,h₀,he,_⟩ := F.exists_append_projection C
  exact parallel_of_chart F hp h₀ he
    (flat_eq_const F hF D ha hi hp h₀ he (h.zero_speed ha hi hu F hp h₀ he))

end
end ZilberPink.Coordinates.FieldTransport

import ZilberPink.ProjectionMotionLow
import ZilberPink.StrataTubeObstruction
import ZilberPink.StrataTubeUniform

/-!
# Full trace preservation rules out every universally exceptional configuration
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open PathCover Fuchsian Fuchsian.Infinitesimal Equations.Filtered

open ScottMotion

theorem dimension_of_exceptionalTuple (h : ∀ P, OmissionTest P) {u : Vec q}
    (hu : u ∈ exceptionalTuples d q) (A : Specialization.Chart u k) : k < d := by
  simp only [exceptionalTuples,mem_iUnion] at hu
  obtain ⟨n,j,s,t,ht,rfl⟩ := hu
  exact (dimension_of_low h ht s A).trans_le (Nat.lt_succ_iff.mp j.isLt)

theorem not_exceptional_of_omissions (h : ∀ P, OmissionTest P) (P : Finset ℂ) : ¬ AlwaysExceptional P := by
  intro hp
  obtain ⟨k,⟨C⟩⟩ := Specialization.exists_chart (numbered P)
  have he := hp.projection (isolates_chart C) (numbered P) (fun i => (numbering P i).property)
  exact Nat.lt_irrefl _ (dimension_of_exceptionalTuple h he C)

end TubeModel
end
end ZilberPink.Coordinates

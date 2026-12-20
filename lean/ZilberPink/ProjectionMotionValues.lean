import ZilberPink.ProjectionMotionEnvelope
import ZilberPink.ProjectionMotionOmission
import ZilberPink.MotionNormalizedUniversal

/-!
# Failure of the trace test forces an exceptional set of coefficient values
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

open ScottMotion FrameTuple

theorem omissions_of_nonexceptional (h : ∀ P, ¬ AlwaysExceptional P) (P : Finset ℂ) : OmissionTest P := by
  apply (omissionTest_iff_all P).mpr
  intro r V
  let x := defaultMark P
  have hx := defaultMark_algebraic P
  obtain ⟨d,Y,Z,T,e,b,L,N,n,C,S,hS,H⟩ := exists_hodge_chart V x hx (0 : Vec 0)
  letI := hS
  let s := fun i : Fin P.card => Fintype.equivFin (Packet d P.card (count r b 0)) (.inr (.inl i))
  apply H.omissions_of_integral s rfl hx
  exact realizesNearby_of_nonexceptional (s:=s) H.based hx
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) (h _)

end TubeModel
end
end ZilberPink.Coordinates

import ZilberPink.TensorMotionConclusion
import ZilberPink.JointDominanceSum
import ZilberPink.MotionSitesSplit

/-!
# Disk omission and sums of ordinary characters
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Matrix AffineLine PathCover Infinitesimal Equations.Filtered Tannakian Arithmetic ConjugateReturn
namespace PrimitiveMotion
variable {P : Finset ℂ} {r s t : ℕ} {z : Space P} {V : Variation (model P) r} {W : Variation (model P) s}

def Good (z : Space P) :=
  {v : Σ n, Variation (model P) n // OmitsDisks v.2 (planePoint z)}

def allCoefficients (z : Space P) :=
  joint (fun i : Good z => i.val.2.piMatrices ((model P).point z))

theorem iff_character : OmitsDisks V (planePoint z) ↔
    matrixTrace (V.piMatrices ((model P).point z)) ∈ allCoefficients z := by
  let B := allCoefficients z
  constructor
  · intro h
    let i : Good z := ⟨⟨r,V⟩,h⟩
    have hu (k j : Fin r) : (fun g => V.piMatrices ((model P).point z) g k j) ∈ B :=
      coefficients_le_joint (fun i : Good z => i.val.2.piMatrices ((model P).point z)) i
        (Tannakian.entry_mem _ (true,k,j))
    exact Tannakian.trace_mem B.toSubmodule _ hu
  intro h
  have he : powerTrace 1 (V.piMatrices ((model P).point z)) = matrixTrace (V.piMatrices ((model P).point z)) :=
    funext fun _ => by rw [powerTrace,pow_one];rfl
  exact MovingSystem.of_joint_power (fun i : Good z => i.val.2) V (fun i => i.property) one_pos (he.symm ▸ h)

theorem omits_sum (hw : V.weight = W.weight)
    (hV : OmitsDisks V (planePoint z)) (hW : OmitsDisks W (planePoint z)) :
    OmitsDisks (V.directSum W hw) (planePoint z) := by
  rw [iff_character] at hV hW ⊢
  have he : matrixTrace ((V.directSum W hw).piMatrices ((model P).point z)) =
      matrixTrace (V.piMatrices ((model P).point z)) + matrixTrace (W.piMatrices ((model P).point z)) := by
    funext g
    rw [matrixTrace,V.directSum_pi (A:=ClosedFamily.plane P) W hw g,HodgeSum.trace_block]
    rfl
  rw [he]
  exact (allCoefficients z).add_mem hV hW
end PrimitiveMotion
end
end ZilberPink.Fuchsian

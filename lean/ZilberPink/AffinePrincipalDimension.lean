import ZilberPink.AffinePrincipalModel
import ZilberPink.PeriodExcessPiece
import ZilberPink.GOTransport

/-!
# Dimension of a principal open in affine space
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

variable (hp : p ≠ 0)

def piece : SmoothPiece (E d) (whole (E d).X) where
  B := obj p hp
  val := Subtype.val
  regular := ((E d).M.sameCoordinates_restrictOpen (open_part p)).regular
  embedding := Topology.IsEmbedding.subtypeVal
  U := part p
  isOpen := open_part p
  range_val := by change range (Subtype.val : part p → _) = part p ∩ univ; rw [Subtype.range_val,inter_univ]

theorem dimension : sdim (whole (obj p hp).X) = d := by
  let S := piece p hp
  change sdim (whole S.B.X) = _
  rw [← S.regular.sdim_imageClosure_eq_of_injOn _ S.embedding.injective.injOn,
    S.regular.imageClosure_whole (dense_iff_closure_eq.mpr S.closure_range)]
  have h : (E d).M.SmoothOfDim d := Ambient.smoothOfDim d
  exact (congrArg Int.ofNat h.eq_height).symm

end AffinePrincipal
end
end ZilberPink.Coordinates

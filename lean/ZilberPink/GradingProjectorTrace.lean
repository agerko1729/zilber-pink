import ZilberPink.GradingProjector
import ZilberPink.ENPolarization
import Mathlib.LinearAlgebra.Trace

/-!
# The polarization cost of a scaled orthogonal projector is its rank times the squared scale
-/

namespace ZilberPink.Coordinates.GradingProjector

open Function Set Filter
open scoped Topology
noncomputable section

open Module Matrix
variable {r : ℕ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

open EndHodge Segre
variable {U : Submodule ℂ (Vec r)}

theorem pack_trace (X Y : Mat r) : dotProduct (pack X) (pack Y.transpose) = (X*Y).trace := by
  unfold dotProduct
  rw [←Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  change (∑ i, ∑ j, pack X (index i j)*pack Y.transpose (index i j)) = ∑ i, (X*Y) i i
  simp only [pack_index,transpose_apply,Matrix.mul_apply]

theorem adjoint_pack {X : Mat r} (h : Polarized 0 a Q B) (hx : Adj Q X) :
    ((form Q).map (algebraMap ℚ ℂ)).mulVec (pack X) = pack X.transpose := by
  rw [form_map h.nondegenerate]
  apply (unpackEquiv r).injective
  change unpack ((pair (Q.map (algebraMap ℚ ℂ)) _).mulVec (pack X)) = unpack (pack X.transpose)
  rw [unpack_mulVec,unpack_pack,unpack_pack,hx,mul_assoc,mul_nonsing_inv _ h.form_unit,mul_one]

theorem Projector.square (P : Projector Q U) : P.val*P.val = P.val := by
  refine Matrix.ext_iff_mulVec.mpr fun u => ?_
  rw [←mulVec_mulVec,P.fixes _ (P.lands _)]

theorem Projector.trace (P : Projector Q U) : P.val.trace = finrank ℂ U := by
  have h : LinearMap.IsProj U P.val.toLin' := ⟨P.lands,P.fixes⟩
  simpa only [Matrix.trace_toLin'_eq] using h.trace

theorem Projector.pairing (P : Projector Q U) (h : Polarized 0 a Q B) (c : ℂ) :
    Coordinates.pairing (form Q) (pack (c • P.val)) (pack (c • P.val)) = c^2 * finrank ℂ U := by
  have hs : pack (c • P.val) = c • pack P.val := rfl
  rw [hs,pairing_eq_dotProduct,mulVec_smul,smul_dotProduct,dotProduct_smul,adjoint_pack h P.adj,pack_trace,
    P.square,P.trace]
  simp only [smul_eq_mul,pow_two,mul_assoc]

end
end ZilberPink.Coordinates.GradingProjector

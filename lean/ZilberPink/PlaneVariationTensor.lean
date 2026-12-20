import ZilberPink.PlaneVariationGlobal
import ZilberPink.HodgeResidueGrowth

/-! Transporting a flat bilinear operation to new fiber coordinates. -/

namespace ZilberPink.Coordinates.PlaneVariation

open Matrix Filter HodgeMinors Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {d : ℕ}

abbrev Operation (d : ℕ) := Vec d →ₗ[ℂ] Mat d

namespace Operation

variable (J : Operation d)

def transform (C : Mat d) (v : Vec d) := C * J (C⁻¹.mulVec v) * C⁻¹

def Invariant (e : RationalChange d) : Prop := ∀ v, J (e.l.mulVec v) * e.l = e.l * J v

theorem transform_mul {e : RationalChange d} (h : J.Invariant e) (C : Mat d) (v : Vec d) :
    J.transform (C * e.l) v = J.transform C v := by
  have he (u : Vec d) : e.l * J (e.v.mulVec u) * e.v = J u := by
    rw [← h,mulVec_mulVec,e.lv,one_mulVec,mul_assoc,e.lv,mul_one]
  rw [transform,transform,Matrix.mul_inv_rev,inv_eq_right_inv e.lv,← mulVec_mulVec,
    ← mul_assoc,mul_assoc C,mul_assoc C,he]

def coefficient (v : Vec d) : Mat d →ₗ[ℂ] Mat d where
  toFun B := J (B.mulVec v)
  map_add' _ _ := by rw [add_mulVec,map_add]
  map_smul' _ _ := by rw [smul_mulVec,map_smul];rfl

theorem analytic_transform {C : ℂ → Mat d} {z : ℂ} (v : Vec d) (hc : AnalyticAt ℂ C z)
    (hd : AnalyticAt ℂ (fun t => (C t)⁻¹) z) :
    AnalyticAt ℂ (fun t => J.transform (C t) v) z :=
  (hc.fun_mul (((J.coefficient v).toContinuousLinearMap.analyticAt _).comp hd)).fun_mul hd

private theorem bound_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {C : ℂ → E} {z : ℂ} (h : PowerBoundAt C z) (L : E →L[ℂ] E) : PowerBoundAt (L ∘ C) z := by
  obtain ⟨n,D,hD⟩ := h
  refine ⟨n,‖L‖ * D,?_⟩
  filter_upwards [hD] with t ht
  calc
    _ ≤ ‖t-z‖^n * (‖L‖ * ‖C t‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (by positivity)
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem bound_transform {C : ℂ → Mat d} {z : ℂ} (v : Vec d) (hc : PowerBoundAt C z)
    (hd : PowerBoundAt (fun t => (C t)⁻¹) z) : PowerBoundAt (fun t => J.transform (C t) v) z :=
  (hc.mul (bound_linear hd (J.coefficient v).toContinuousLinearMap)).mul hd

theorem transformed_sum (C : Mat d) (u v : Vec d) :
    C.mulVec ((J (C⁻¹.mulVec u)).mulVec (C⁻¹.mulVec v)) =
      ∑ i, u i • ((J.transform C (Pi.single i 1)).mulVec v) := by
  have he : u = ∑ i, u i • Pi.single i (1:ℂ) := by ext j; simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he]
  simp only [mulVec_sum,mulVec_smul,map_sum,map_smul,sum_mulVec,smul_mulVec,transform,← mulVec_mulVec]

end Operation
end
end ZilberPink.Coordinates.PlaneVariation

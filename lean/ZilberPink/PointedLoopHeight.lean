import ZilberPink.QuadraticSliceVariation
import ZilberPink.MUBased
import ZilberPink.ARTorusHull

/-!
# Equal based loop matrices determine intrinsic point heights
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section
variable {A : ModelObj} {z : A.X} {r : ℕ} {V W : Variation A.M r}

private theorem eq_group {w : ℤ} {a : Fin r → ℤ} {B C : Mat r} (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (he : ∀ t ≠ 0, torusOperator w a B t = torusOperator w a C t) :
    pointGroup w a B = pointGroup w a C := by
  rw [← torusHull_torusOperator w a hB,← torusHull_torusOperator w a hC]
  exact Subset.antisymm (fun _ h G hG hC => h G hG (fun t ht => (he t ht).symm ▸ hC t ht))
    (fun _ h G hG hB => h G hG (fun t ht => he t ht ▸ hB t ht))

theorem intrinsicHeight_point_eq_of_loops
    (hv : V.FullMonodromyLie A.smooth z) (hw : W.FullMonodromyLie A.smooth z)
    (he : V.weight = W.weight) (ha : V.label = W.label) (hQ : V.Q z = W.Q z)
    (hl : V.piMatrices (A.M.point z) = W.piMatrices (A.M.point z)) (x : A.X) :
    V.intrinsicHeight (A.M.pointsOf (fun _ => x) 0) = W.intrinsicHeight (A.M.pointsOf (fun _ => x) 0) := by
  let Y := A.M.pointsOf (fun _ => x) 0
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point x) (A.M.point z)
  have hf : V.LoopMap W z (sandwich 1 (1 : Mat r)⁻¹) := by
    intro δ
    change 1 * (V.transportChange δ).l * 1⁻¹ = (W.transportChange δ).l
    rw [inv_one,one_mul,mul_one]
    exact DFunLike.congr_fun hl (FundamentalGroup.fromPath (.mk δ))
  let B := (V.transportedFrame γ).val
  let C := (W.transportedFrame γ).val
  have hh (t : ℂ) (ht : t ≠ 0) : torusOperator W.weight W.label B t = torusOperator W.weight W.label C t := by
    have h := hf.transported_torus_unique he (by simp) hv hw γ ht
    simpa only [he,ha,one_mul,mul_one] using h
  have hB : Polarized W.weight W.label (W.Q z) B := by
    rw [←he,←ha,←hQ]; exact V.polarized_transportedFrame γ
  have hC : Polarized W.weight W.label (W.Q z) C := W.polarized_transportedFrame γ
  have ht := eq_group hB.basis hC.basis hh
  have h (k : ℕ) : V.IntrinsicBound Y k ↔ W.IntrinsicBound Y k := by
    rw [V.intrinsicBound_transport_iff A.smooth (Z := Y) (mem_singleton _) (Legendre.CM.maximal_at_singleton _ x)
        (V.transportChange γ) (V.transportChange_integral γ) (V.transportChange_isometry γ),
      W.intrinsicBound_transport_iff A.smooth (Z := Y) (mem_singleton _) (Legendre.CM.maximal_at_singleton _ x)
        (W.transportChange γ) (W.transportChange_integral γ) (W.transportChange_isometry γ)]
    change Tensor.LengthBound V.weight V.label (V.Q z) B k ↔ Tensor.LengthBound W.weight W.label (W.Q z) C k
    rw [he,ha,hQ]
    exact ⟨fun h => h.of_group_eq hB hC ht,fun h => h.of_group_eq hC hB ht.symm⟩
  exact le_antisymm (V.intrinsicHeight_le Y ((h _).mpr (W.intrinsicHeight_spec Y)))
    (W.intrinsicHeight_le Y ((h _).mp (V.intrinsicHeight_spec Y)))

end
end ZilberPink.Coordinates.Variation

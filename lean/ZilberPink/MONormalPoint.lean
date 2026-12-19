import ZilberPink.MONormalizer
import ZilberPink.MOCircle
import ZilberPink.MOTensor
import ZilberPink.MOFixedPart

/-!
# The point torus normalizes algebraic monodromy under the fixed part hypothesis

The fixed part theorem is applied in a weight-zero tensor
variation to the projected square of a line detector. The
Hodge circle preserves the monodromy action on that vector.
Connectedness recovers the signs of its individual entries.
-/

namespace ZilberPink.Coordinates

open Tensor Set

variable {r : ℕ}

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (h : M.FixedPart) (z : X)

include h in
theorem circleConj_fixes_square (D : LineDetector (V.algebraicMonodromy z))
    (e : RationalChange r) (he : e ∈ V.monodromyGroup z) (t : ℂ) (ht : ‖t‖ = 1) :
    Twist.proj D.m (D.k + D.k) V.weight
      (square ((rho D.m D.k (circleConj V.weight V.label e.l (V.H z z) t)).mulVec D.v)) =
        Twist.proj D.m (D.k + D.k) V.weight (square D.v) := by
  have hn : t ≠ 0 := fun he => by simp [he] at ht
  have ht' : star t = t⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, ht]
    simp
  let W := V.tensorVariation D.m (D.k + D.k)
  let v := Twist.proj D.m (D.k + D.k) V.weight (square D.v)
  let g := torusOperator V.weight V.label (V.H z z)
  let F := Twist.rep (r := r) D.m (D.k + D.k) V.weight
  have hB := (V.polarized z z (V.covers z)).basis
  have hF : F (g t⁻¹) = torusOperator W.weight W.label (W.H z z) t⁻¹ :=
    Twist.rep_circle V.weight V.label hB (inv_ne_zero hn) (by rw [star_inv₀, ht'])
  have hfix : ∀ f ∈ W.monodromyGroup z, f.l.mulVec v = v := by
    rintro _ ⟨η, rfl⟩
    rw [show (W.transportChange η).l = F (V.transportChange η).l from V.tensor_transport _ _ η]
    exact V.monodromy_fixes_square z D _ ⟨η, rfl⟩
  obtain ⟨γ, rfl⟩ := he
  have hW := h.fixed W rfl hfix (W.transportChange γ) ⟨γ, rfl⟩ t⁻¹
  have heq : (W.transportChange γ).l = F (V.transportChange γ).l := V.tensor_transport _ _ γ
  rw [← hF, heq] at hW
  rw [← rep_proj_square, circleConj, Twist.rep_mul, Twist.rep_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  change (F (g t)).mulVec ((F (V.transportChange γ).l).mulVec ((F (g t⁻¹)).mulVec v)) = v
  rw [hW, Matrix.mulVec_mulVec]
  have hi : g t * g t⁻¹ = 1 := by
    rw [← torusOperator_mul V.weight V.label _ hB, mul_inv_cancel₀ hn, torusOperator_one _ _ _ hB]
  unfold F
  rw [← Twist.rep_mul, hi, Twist.rep_one, Matrix.one_mulVec]

include h in
theorem circle_normalizes (t : ℂ) (ht : ‖t‖ = 1) :
    torusOperator V.weight V.label (V.H z z) t ∈ groupNormalizer (V.algebraicMonodromy z) := by
  have hB := (V.polarized z z (V.covers z)).basis
  have hn : t ≠ 0 := fun h => by simp [h] at ht
  have hd := torus_invertible _ _ _ hB (torusOperator_mem V.weight V.label _ hB hn)
  obtain ⟨D⟩ := exists_lineDetector (V.rational_algebraicMonodromy z)
  refine mem_groupNormalizer_matrixClosure _ hd (fun e he => (D.detects _).mpr ⟨?_, ?_⟩)
  · rw [det_conjugate hd]
    exact e.det_left_ne_zero
  have he' := circleConj_constant V.weight V.label hB e.l D.v (V.circleConj_fixes_square h z D e he) ht
  rw [torusOperator_inverse _ _ hB hn]
  obtain ⟨_, c, hc, hv⟩ := (D.detects e.l).mp (mem_matrixClosure _ he)
  exact ⟨c, hc, he'.trans hv⟩

include h in
theorem point_normalizes_monodromy :
    V.markedGroup z z ⊆ groupNormalizer (V.algebraicMonodromy z) := by
  have hB := (V.polarized z z (V.covers z)).basis
  have hG := (V.rational_algebraicMonodromy z).rational_groupNormalizer
  apply pointGroup_le _ _ _ hG
  rw [hodgeTorus_eq_range _ _ _ hB]
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have hc : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  let g := torusOperator V.weight V.label (V.H z z)
  have hd : (g ‖t‖).det ≠ 0 := torus_invertible _ _ _ hB (torusOperator_mem _ _ _ hB hc)
  have hu : g ‖t‖ ∈ groupNormalizer (V.algebraicMonodromy z) := by
    refine ⟨hd, fun A hA => ?_⟩
    have he : g ‖t‖ * A = A * g ‖t‖ := by
      rw [show g ‖t‖ = _ from torusOperator_real V.weight V.label _ hB _ hn]
      simp
    rwa [he, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), mul_one]
  have h := hG.mul_mem _ (V.circle_normalizes h z (t / (‖t‖ : ℂ)) (by simp [hn])) _ hu
  unfold g at h
  rwa [← torusOperator_mul _ _ _ hB, div_mul_cancel₀ _ hc] at h

end Variation
end ZilberPink.Coordinates

import ZilberPink.RHCharacters
import ZilberPink.RHFrame

/-!
# From parallel rotations to a holomorphic transverse filtration

In a flat marking, parallelism for the connection obtained by
subtracting two one-forms means that the derivative of each
rotation is the commutator with their sum. The rotation weights
of those forms determine their grading shifts. No regularity
of the chosen pointwise frames is needed.
-/

namespace ZilberPink.Coordinates

open Filter HodgeRotation
open scoped Matrix.Norms.Elementwise Topology

variable {d r : ℕ} {a : Fin r → ℤ} {H : Vec d → Mat r}
    {θ : Vec d → Vec d →ₗ[ℂ] Mat r} {η : Vec d → Vec d → Mat r}

/-- Infinitesimal rotation data in a flat marking.
The lowering form is complex-linear. Conjugate linearity
of the raising form is unnecessary for the filtration. -/
structure RotationDifferential (a : Fin r → ℤ) (H : Vec d → Mat r)
    (θ : Vec d → Vec d →ₗ[ℂ] Mat r) (η : Vec d → Vec d → Mat r) : Prop where
  basis : ∀ᶠ t in 𝓝 0, (H t).det ≠ 0
  parallel : ∀ z : Circle, ∀ᶠ t in 𝓝 0, let U := fun s => matrix a (H s) z
    DifferentiableAt ℝ U t ∧ ∀ v, fderiv ℝ U t v = (θ t v + η t v) * U t - U t * (θ t v + η t v)
  lowering : ∀ᶠ t in 𝓝 0, ∀ (v : Vec d) (z : Circle),
    matrix a (H t) z * θ t v = (z : ℂ) • (θ t v * matrix a (H t) z)
  raising : ∀ᶠ t in 𝓝 0, ∀ (v : Vec d) (z : Circle),
    matrix a (H t) z * η t v = (z : ℂ)⁻¹ • (η t v * matrix a (H t) z)

namespace RotationDifferential

private theorem step_eq {B F : Mat r} (hb : B.det ≠ 0) (hf : F.det ≠ 0)
    (ha : ∀ i j, a i ≠ a j → (B⁻¹ * F) i j = 0) : ∀ p, step a B p = step a F p := by
  apply (flagMatch_eq_zero a hb hf).mp
  funext ⟨i, j⟩
  change (if a i < a j then (B.adjugate * F) i j else 0) = 0
  by_cases hij : a i < a j
  · rw [if_pos hij]
    have hh := ha i j hij.ne
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hb)
  · exact if_neg hij

private theorem shifted_conjugate {B F T : Mat r} (hF : F.det ≠ 0)
    (he : ∀ z, matrix a B z = matrix a F z) (k : ℤ)
    (ht : ∀ z : Circle, matrix a B z * T = (z : ℂ)^k • (T * matrix a B z))
    {i j} (hn : a i + k ≠ a j) : (F⁻¹ * (T * F)) i j = 0 := by
  refine shift_entries hF k ?_ hn
  intro z
  rw [← he, ← mul_assoc, ht, smul_mul_assoc, mul_assoc, he, matrix, mul_assoc,
    F.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hF), mul_one, mul_assoc]

variable (h : RotationDifferential a H θ η)
include h

/-- Project the central columns to the moving summands by
finitely many rotations. The resulting real-differentiable
frame has the required logarithmic derivative. -/
theorem exists_adapted : ∃ S : Vec d → Mat r, S 0 = H 0 ∧ HorizontalDifferential a S ∧
    ∀ᶠ t in 𝓝 0, ∀ p, step a (S t) p = step a (H t) p := by
  obtain ⟨n, z, D, hD⟩ := exists_graded_projection a
  let U := fun k t => matrix a (H t) (z k)
  let P := fun t A => ∑ k, U k t * (A * D k)
  let S := fun t => P t (H 0)
  have h₀ : S 0 = H 0 := by
    have hu := isUnit_iff_ne_zero.mpr h.basis.self_of_nhds
    have he : (H 0)⁻¹ * S 0 = 1 := by
      ext i j
      rw [show ((H 0)⁻¹ * S 0) i j = _ from hD (H 0) hu.ne_zero (H 0) i j,
        (H 0).nonsing_inv_mul hu]
      by_cases hij : i = j <;> simp [hij]
    simpa only [← mul_assoc, (H 0).mul_nonsing_inv hu, one_mul, mul_one] using congrArg (H 0 * ·) he
  have hS : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ S t ∧ ∀ v,
      fderiv ℝ S t v = (θ t v + η t v) * S t - P t ((θ t v + η t v) * H 0) := by
    filter_upwards [eventually_all.mpr (fun k => h.parallel (z k))] with t ht
    let L := fun k => LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ (H 0 * D k))
    have he : HasFDerivAt S (∑ k, (L k).comp (fderiv ℝ (U k) t)) t :=
      HasFDerivAt.fun_sum (fun k _ => (L k).hasFDerivAt.comp t (ht k).1.hasFDerivAt)
    refine ⟨he.differentiableAt, fun v => ?_⟩
    rw [he.fderiv, ContinuousLinearMap.sum_apply]
    simp only [S, P, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change fderiv ℝ (U k) t v * (H 0 * D k) = _
    rw [show fderiv ℝ (U k) t v = _ from (ht k).2 v, sub_mul]
    simp only [U, mul_assoc]
  have hb : (S 0).det ≠ 0 := h₀ ▸ h.basis.self_of_nhds
  have hi := (continuous_id.matrix_det.continuousAt.comp hS.self_of_nhds.1.continuousAt).eventually_ne hb
  have he : ∀ᶠ t in 𝓝 0,
      (∀ p, step a (S t) p = step a (H t) p) ∧
      (∀ v i j, a i < a j → frameLogDerivative S t v i j = ((S t)⁻¹ * (θ t v * S t)) i j) ∧
      (∀ v i j, a i < a j - 1 → ((S t)⁻¹ * (θ t v * S t)) i j = 0) := by
    filter_upwards [h.basis, hi, hS, h.lowering, h.raising] with t ht hs hd hl hu
    change (S t).det ≠ 0 at hs
    have hp (A : Mat r) (i j) (hij : a i ≠ a j) : ((H t)⁻¹ * P t A) i j = 0 :=
      (hD _ ht A i j).trans (if_neg hij)
    have hrot (w : Circle) : matrix a (H t) w = matrix a (S t) w := by
      have hh := rotate_columns ht (hp (H 0)) w
      change matrix a (H t) w * S t = S t * _ at hh
      change matrix a (H t) w = S t * _ * (S t)⁻¹
      rw [← hh, mul_assoc, (S t).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hs), mul_one]
    refine ⟨fun p => (step_eq ht hs (hp (H 0)) p).symm, ?_, ?_⟩
    · intro v i j hij
      have hu' : ((S t)⁻¹ * (η t v * S t)) i j = 0 :=
        shifted_conjugate hs hrot (-1) (by simpa only [zpow_neg_one] using hu v) (by omega)
      have hp' (A : Mat r) : ((S t)⁻¹ * P t A) i j = 0 := by
        refine shift_entries (a := a) hs 0 ?_ (by omega)
        intro w
        rw [← hrot, zpow_zero, one_smul]
        exact rotate_columns ht (hp A) w
      rw [frameLogDerivative, hd.2, add_mul, mul_sub, mul_add, Matrix.sub_apply, Matrix.add_apply,
        hu', hp', add_zero, sub_zero]
    · intro v i j hij
      exact shifted_conjugate hs hrot 1 (by simpa only [zpow_one] using hl v) (by omega)
  refine ⟨S, h₀, ⟨hb, hS.mono fun _ ht => ht.1, ?_, ?_⟩, he.mono fun _ ht => ht.1⟩
  · filter_upwards [he] with t ht c v i j hij
    rw [ht.2.1 _ _ _ hij, ht.2.1 _ _ _ hij, map_smul, smul_mul_assoc, mul_smul_comm,
      Matrix.smul_apply, smul_eq_mul]
  · intro v i j hij
    rw [he.self_of_nhds.2.1 v i j (by omega), he.self_of_nhds.2.2 v i j hij]

theorem exists_horizontalFrame : ∃ F, HorizontalFrame a H F := by
  obtain ⟨S, _, hs, he⟩ := h.exists_adapted
  exact hs.exists_horizontalFrame he

end RotationDifferential
end ZilberPink.Coordinates

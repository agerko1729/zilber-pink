import ZilberPink.ComparisonTensorRect
import ZilberPink.HodgeBasisSemantics
import ZilberPink.ComplexRational

/-!
# Integral Hodge vectors under a rectangular torus map

Clearing one denominator suffices in any fixed format. The
character of the Hodge torus records both balance and total
weight.
-/

namespace ZilberPink.Coordinates.Tensor

open Matrix Set
noncomputable section

variable {r s m k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s}

theorem mem_hodgeVectors_iff_eigen (hB : B.det ≠ 0) (v : Word r m k → ℂ) :
    v ∈ hodgeVectors w a B m k p ↔ IntegralVec v ∧ ∀ z : ℂ, z ≠ 0 →
      (rho m k (torusOperator w a B z)).mulVec v = (‖z‖ : ℂ)^p • v := by
  refine ⟨fun h => ⟨h.1,fun _ hz => h.2.1.torus_eigen hB h.2.2 hz⟩,?_⟩
  rintro ⟨hi,he⟩
  refine ⟨hi,(unit_circle_fixed_iff w a hB v).mp ?_,fun t ht => ?_⟩
  · intro z hz
    rw [he z (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)),hz,Complex.ofReal_one,_root_.one_zpow,one_smul]
  have h := congrFun (he ((2 : ℝ) : ℂ) (by norm_num)) t
  rw [torusOperator_real _ _ _ hB _ (by norm_num),rho_scalar,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,
    Complex.norm_real,Real.norm_of_nonneg (by norm_num)] at h
  have hu : ((2 : ℝ) : ℂ)^(w * degree t) = ((2 : ℝ) : ℂ)^p := by
    rw [_root_.zpow_mul,_root_.zpow_natCast]
    exact mul_right_cancel₀ ht h
  apply zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  exact_mod_cast hu

namespace Rectangular

private theorem integral_scale {I J : Type} [Finite I] [Finite J] (A : Matrix I J ℂ)
    (h : ∀ σ : ℂ ≃+* ℂ, A.map σ = A) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, ∃ t : ℤ, (t : ℂ) = (c • A) i j := by
  have hf (i j) : ∃ q : ℚ, (q : ℂ) = A i j := rational_of_fixed fun σ => congrFun (congrFun (h σ) i) j
  choose q hq using hf
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun z : I × J => q z.1 z.2)
  refine ⟨(d : ℤ),by exact_mod_cast nonZeroDivisors.ne_zero d.property,fun i j => ?_⟩
  obtain ⟨t,ht⟩ := hd (i,j)
  have he : (t : ℚ) = (d : ℤ) * q i j := by simpa [zsmul_eq_mul] using ht
  refine ⟨t,?_⟩
  change (t : ℂ) = ((d : ℤ) : ℂ) * A i j
  rw [← hq]
  exact_mod_cast he

variable (m k : ℕ) (A : Matrix (Fin s) (Fin r) ℂ)

theorem exists_integral_action (h : ∀ σ : ℂ ≃+* ℂ, A.map σ = A) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (v : Word r m k → ℂ), IntegralVec v → IntegralVec ((c • action m k A A).mulVec v) := by
  obtain ⟨c,hc,ht⟩ := integral_scale _ (fun σ => map_action m k A σ (h σ))
  refine ⟨c,hc,fun v hv i => ?_⟩
  choose T hT using ht i
  choose z hz using hv
  exact ⟨∑ j, T j*z j,by simp only [Int.cast_sum,Int.cast_mul,hT,hz]; rfl⟩

theorem maps_vectors {c : ℂ} (hi : ∀ v, IntegralVec v → IntegralVec ((c • action m k A A).mulVec v))
    (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (he : ∀ z : ℂ, z ≠ 0 → A * torusOperator w a B z = torusOperator w b C z * A) :
    MapsTo (c • action m k A A).mulVec (hodgeVectors w a B m k p) (hodgeVectors w b C m k p) := by
  intro v hv
  apply (mem_hodgeVectors_iff_eigen hC _).mpr
  refine ⟨hi v hv.1,fun z hz => ?_⟩
  rw [mulVec_mulVec,Matrix.mul_smul,← intertwines m k (he z hz),← Matrix.smul_mul,← mulVec_mulVec,
    hv.2.1.torus_eigen hB hv.2.2 hz,mulVec_smul]

end Rectangular
end
end ZilberPink.Coordinates.Tensor

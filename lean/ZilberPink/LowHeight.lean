import ZilberPink.HeightEmbedding
import ZilberPink.LowPolynomial

/-!
# Evaluation under low affine heights and field degrees

The coefficient heights are individual logarithmic heights in
base two per field degree, as in `HeightBox.forms_of_logHeight_coeffs`.
The fields and embeddings may vary. The bound uses the coefficients
in the given normalization. It also controls their reciprocals.
-/

namespace ZilberPink.Precision

open Filter MvPolynomial

variable {I : Type}

/-- Subpower bounds on total degree, field degree and the absolute
affine logarithmic heights of all coefficients. -/
def LowHeight (l : Filter ℕ) (u : ℕ → ℕ) (f : ℕ → MvPolynomial I ℂ) : Prop :=
  ∃ D d h : ℕ → ℕ, Subpower l D u ∧ Subpower l d u ∧ Subpower l h u ∧
    ∀ᶠ n in l, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (σ : K →+* ℂ) (q : MvPolynomial I K),
      Module.finrank ℚ K ≤ d n ∧ q.totalDegree ≤ D n ∧
      (∀ e, Height.logHeight₁ (q.coeff e) ≤ (h n : ℝ) * Module.finrank ℚ K * Real.log 2) ∧ f n = map σ q

theorem norm_le_of_logHeight {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {d h : ℕ} {x : K} (hd : Module.finrank ℚ K ≤ d)
    (hh : Height.logHeight₁ x ≤ (h : ℝ) * Module.finrank ℚ K * Real.log 2) :
    ‖σ x‖ ≤ ((2 : ℝ) ^ h) ^ d := by
  apply (HeightBox.norm_embedding_le_mulHeight₁ σ x).trans
  apply (Real.log_le_log_iff (Height.mulHeight₁_pos _) (by positivity)).mp
  rw [← pow_mul, Real.log_pow, Nat.cast_mul, ← Height.logHeight₁_eq_log_mulHeight₁]
  refine hh.trans ?_
  gcongr

variable {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ} {f : ℕ → MvPolynomial I ℂ}

theorem LowHeight.degree (hf : LowHeight l u f) :
    Subpower l (fun n => (f n).totalDegree) u := by
  obtain ⟨D, d, h, hD, _, _, hrep⟩ := hf
  intro k
  filter_upwards [hrep, hD k] with n hr hk
  obtain ⟨K, hK, hF, σ, q, _, hd, _, hq⟩ := hr
  letI := hK
  letI := hF
  have he : (f n).totalDegree ≤ q.totalDegree := by
    rw [hq]
    unfold totalDegree
    exact Finset.sup_mono (support_map_subset _ _)
  exact (Nat.pow_le_pow_left (he.trans hd) k).trans hk

variable (hu : 0 ≤ g ∧ Tendsto u l atTop)
include hu

/-- The bound is uniform over all monomials. The reciprocal uses
the totalized inverse and is zero for a zero coefficient. -/
theorem LowHeight.coefficients (hf : LowHeight l u f) :
    ∃ c : ℕ → ℂ, Moderate l u g c ∧ ∀ᶠ n in l, ∀ e,
      ‖(f n).coeff e‖ ≤ ‖c n‖ ∧ ‖((f n).coeff e)⁻¹‖ ≤ ‖c n‖ := by
  obtain ⟨D, d, h, _, hd, hh, hrep⟩ := hf
  let c := fun n => ((2 : ℂ) ^ h n) ^ d n
  refine ⟨c, ((moderate_const hu 2).pow_subpower hu hh).pow_subpower hu hd, ?_⟩
  filter_upwards [hrep] with n hr e
  obtain ⟨K, hK, hF, σ, q, hd', _, hh', hq⟩ := hr
  letI := hK
  letI := hF
  have hc : ‖c n‖ = ((2 : ℝ) ^ h n) ^ d n := by simp [c]
  rw [hc, hq, coeff_map, ← map_inv₀]
  exact ⟨norm_le_of_logHeight σ hd' (hh' e), norm_le_of_logHeight σ hd'
    (by rw [Height.logHeight₁_inv]; exact hh' e)⟩

theorem LowHeight.eval [Fintype I] (hf : LowHeight l u f) {z w : ℕ → I → ℂ}
    (hz : ∀ i, Moderate l u g (fun n => z n i))
    (hdiff : ∀ i, Negligible l u g (fun n => z n i - w n i)) :
    Moderate l u g (fun n => MvPolynomial.eval (z n) (f n)) ∧
      Negligible l u g (fun n => MvPolynomial.eval (z n) (f n) - MvPolynomial.eval (w n) (f n)) := by
  obtain ⟨c, hc, hcoeff⟩ := hf.coefficients hu
  exact eval_low_polynomial hu hf.degree hc (hcoeff.mono (fun _ hn e => (hn e).1)) hz hdiff

theorem LowHeight.moderate_eval [Fintype I] (hf : LowHeight l u f) {z : ℕ → I → ℂ}
    (hz : ∀ i, Moderate l u g (fun n => z n i)) :
    Moderate l u g (fun n => MvPolynomial.eval (z n) (f n)) := by
  obtain ⟨c, hc, hcoeff⟩ := hf.coefficients hu
  exact Precision.moderate_eval hu hf.degree hc (hcoeff.mono (fun _ hn e => (hn e).1)) hz

end ZilberPink.Precision

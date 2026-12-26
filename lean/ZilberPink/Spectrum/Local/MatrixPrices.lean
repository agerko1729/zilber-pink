import ZilberPink.Spectrum.Local.MatrixHeight
import ZilberPink.Spectrum.Local.DirectSum
import ZilberPink.Spectrum.Local.Entries

/-!
# Exact prices of identity matrices

At the common labels the weighted upper bounds add up to the
distribution's lower bound. Their nonnegative logarithmic shortfalls
therefore vanish almost everywhere, at any specified place.
-/

namespace ZilberPink.Spectrum.Local
open NumberField MeasureTheory
open private diagonal_entry from ZilberPink.Spectrum.Semiring
open private gain sum_gain from ZilberPink.Spectrum.Local.MatrixHeight
noncomputable section
variable {K : Type*} [Field K] {k : ℕ}

private theorem matrix_entry (i j : Fin k) :
    (Raw.diagonal k : Raw Bool K).toMatrix i j = if i = j then 1 else 0 := by
  trans (Raw.diagonal k : Raw Bool K).val (fun b => if b = false then i else j)
  · apply congrArg (Raw.diagonal k : Raw Bool K).val
    funext b
    cases b <;> rfl
  exact diagonal_entry false i j

def matrixLabels (hk : 0 < k) : Regular Bool K :=
  ⟨Raw.diagonal k, by
    let i : Fin k := ⟨0, hk⟩
    refine ⟨(Raw.diagonal k : Raw Bool K).matrixIndex (i,i), ?_⟩
    change (Raw.diagonal k : Raw Bool K).toMatrix i i ≠ 0
    rw [matrix_entry, if_pos rfl]
    exact one_ne_zero⟩

theorem matrix_labels_arch (σ : K →+* ℂ) (k : ℕ) :
    (LocalNorm.archimedean σ).norm (Raw.diagonal k : Raw Bool K) = Real.sqrt k := by
  let A : Raw Bool K := Raw.diagonal k
  have he (i j : Fin k) : ‖σ (A.toMatrix i j)‖^2 = if i = j then 1 else 0 := by
    rw [matrix_entry]
    split <;> simp
  rw [LocalNorm.archimedean_norm, ← A.matrixIndex.sum_comp, Fintype.sum_prod_type]
  change Real.sqrt (∑ i : Fin k, ∑ j : Fin k, ‖σ (A.toMatrix i j)‖^2) = _
  simp [he]

theorem matrix_labels_max (v : AbsoluteValue K ℝ) (hk : 0 < k) :
    (LocalNorm.maximum v).norm (Raw.diagonal k : Raw Bool K) = 1 := by
  let A : Raw Bool K := Raw.diagonal k
  apply le_antisymm
  · apply LocalNorm.maximum_le v A zero_le_one
    intro x
    rw [← A.toMatrix_val x, matrix_entry]
    split <;> simp
  let i : Fin k := ⟨0, hk⟩
  have h := (LocalNorm.maximum v).entry_le A (A.matrixIndex (i, i))
  change v (A.toMatrix i i) ≤ _ at h
  rwa [matrix_entry, if_pos rfl, map_one] at h

variable [NumberField K] {q : ℝ}

theorem matrix_labels_rank (k : ℕ) :
    (Raw.diagonal k : Raw Bool K).toMatrix.rank = k := by
  have h := (Raw.diagonal k : Raw Bool K).matrix_eval (matrixPoint K)
  rw [Tensor.diagonal, map_natCast] at h
  exact_mod_cast h.symm

/-- Exponent of an identity label at a given place. -/
def labelExponent (q : ℝ) : Places K → ℝ
  | .inl _ => 1 - q/2
  | .inr _ => 1 - q

variable [Scaling K]

theorem matrix_labels_cost (q : ℝ) (v : Places K) (hk : 0 < k) :
    cost (matrixPoint K) (Scaled.placesNorm v) q (.diagonal k) = (k : ℝ) ^ labelExponent q v := by
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  rw [cost, Tensor.diagonal, map_natCast]
  rcases v with v | v
  · rw [Scaled.placesNorm, matrix_labels_arch, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    unfold labelExponent
    congr 1
    ring
  rw [Scaled.placesNorm, matrix_labels_max _ hk, Real.one_rpow, mul_one]
  rfl

private theorem label_log (q : ℝ) (v : Places K) (hk : 0 < k) :
    Real.log (cost (matrixPoint K) (Scaled.placesNorm v) q (.diagonal k)) - (1-q) * Real.log k =
      gain v * (q * Real.log k) := by
  rw [matrix_labels_cost q v hk, Real.log_rpow (Nat.cast_pos.mpr hk)]
  rcases v with v | v <;> simp only [labelExponent, gain] <;> ring

variable [MeasurableSpace (MatrixSamples K q)] [BorelSpace (MatrixSamples K q)]
  (hq : 0 < q) (hq' : q < 1) (μ : ProbabilityMeasure (MatrixSamples K q))

include hq hq' in
/-- One integral inequality for the diagonal gives equality of prices
on the entire finite set almost everywhere. -/
theorem matrix_labels_ae_of_lower (hk : 0 < k) (s : Finset (Places K)) (hs : atInfinity K ⊆ s)
    (h : (q/2) * Real.log k ≤ ∫ ψ, ∑ v ∈ s,
      Scaled.weight v * (Real.log ((ψ v).value (matrixLabels hk)) - (1-q) * Real.log k)
        ∂(μ : Measure (MatrixSamples K q))) :
    ∀ᵐ ψ ∂(μ : Measure (MatrixSamples K q)), ∀ v ∈ s,
      (ψ v).eval (.diagonal k) = cost (matrixPoint K) (Scaled.placesNorm v) q (.diagonal k) := by
  let A : Regular Bool K := matrixLabels hk
  let R := costsAt (matrixPoint K) Scaled.placesNorm q
  have hR (v) : ValidCost (R v) := valid_weighted _ matrix_mono (Scaled.placesNorm v) hq hq'.le
  haveI (v : Places K) : CompactSpace (Character (costsAt (matrixPoint K) Scaled.placesNorm q v)) :=
    Character.compact (hR v)
  let U (v : Places K) := cost (matrixPoint K) (Scaled.placesNorm v) q (.diagonal k)
  let B (v : Places K) := Scaled.weight v * (Real.log (U v) - (1-q) * Real.log k)
  let P (ψ : MatrixSamples K q) (v : Places K) :=
    Scaled.weight v * (Real.log ((ψ v).value A) - (1-q) * Real.log k)
  have hu (ψ : MatrixSamples K q) (v : Places K) : (ψ v).value A ≤ U v := by
    rw [← (ψ v).applies A]
    exact ((ψ v).bounds (hR v) A.val).2.trans (r_le _ (cost_nonneg _ matrix_mono _ _))
  have hp (ψ : MatrixSamples K q) (v : Places K) : P ψ v ≤ B v :=
    mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.log_le_log ((ψ v).positive (hR v) A) (hu ψ v)) _) (Scaled.weight_pos v).le
  have hb : ∑ v ∈ s, B v = (q/2) * Real.log k := by
    have ht v : B v = (Scaled.weight v * gain v) * (q * Real.log k) := by
      unfold B U
      rw [label_log q v hk, mul_assoc]
    simp only [ht, ← Finset.sum_mul, sum_gain s hs]
    ring
  let X := fun ψ : MatrixSamples K q => ∑ v ∈ s, P ψ v
  let Y := fun _ : MatrixSamples K q => ∑ v ∈ s, B v
  have hx : Continuous X := by
    refine continuous_finsetSum _ fun v _ => continuous_const.mul (Continuous.sub ?_ continuous_const)
    exact ((Character.continuous_value A).comp (continuous_apply v)).log
      (fun ψ => ((ψ v).positive (hR v) A).ne')
  have hi := hx.integrable_of_hasCompactSupport (μ := (μ : Measure _)) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable Y (μ : Measure _) := integrable_const _
  have ht : X ≤ᵐ[(μ : Measure _)] Y := Filter.Eventually.of_forall fun ψ =>
    Finset.sum_le_sum (fun v _ => hp ψ v)
  have hz : X =ᵐ[(μ : Measure _)] Y := by
    apply (integral_eq_iff_of_ae_le hi hj ht).mp
    refine le_antisymm (integral_mono_ae hi hj ht) ?_
    unfold Y
    rw [integral_const, probReal_univ, one_smul, hb]
    exact h
  filter_upwards [hz] with ψ hψ
  intro v hv
  change (ψ v).eval A.val = U v
  rw [(ψ v).applies A]
  apply le_antisymm (hu ψ v)
  by_contra! ht'
  have hl : P ψ v < B v := mul_lt_mul_of_pos_left
    (sub_lt_sub_right (Real.strictMonoOn_log ((ψ v).positive (hR v) A)
      (((ψ v).positive (hR v) A).trans ht') ht') _) (Scaled.weight_pos v)
  exact (Finset.sum_lt_sum (fun w _ => hp ψ w) ⟨v, hv, hl⟩).ne hψ

/-- The integral lower bounds of `matrix_distribution`. -/
def MatrixDistribution : Prop :=
  ∀ (A : Regular Bool K) (s : Finset (Places K)), atInfinity K ⊆ s →
    (∀ v ∉ s, (Scaled.placesNorm v).norm A.val ≤ 1) →
    (q/2) * Real.log (A.val.toMatrix.rank : ℝ) ≤ ∫ ψ, ∑ v ∈ s,
      Scaled.weight v * (Real.log ((ψ v).value A) - (1-q) * Real.log (A.val.toMatrix.rank : ℝ))
      ∂(μ : Measure (MatrixSamples K q))

include hq hq' in
/-- Each place has a set of full measure on which the exact formula
holds for every positive number of labels. -/
theorem matrix_labels_ae (hμ : MatrixDistribution μ) (v : Places K) :
    ∀ᵐ ψ ∂(μ : Measure (MatrixSamples K q)), ∀ k : ℕ, 0 < k →
      (ψ v).eval (.diagonal k) = (k : ℝ) ^ labelExponent q v := by
  classical
  apply ae_all_iff.mpr
  intro k
  by_cases hk : 0 < k
  swap
  · exact Filter.Eventually.of_forall (fun _ h => (hk h).elim)
  let s := insert v (atInfinity K)
  have hs : atInfinity K ⊆ s := Finset.subset_insert _ _
  have hi (u : Places K) (hu : u ∉ s) : (Scaled.placesNorm u).norm (matrixLabels hk).val ≤ 1 := by
    rcases u with u | u
    · exact (hu (hs (inl_mem_atInfinity u))).elim
    exact (matrix_labels_max (Scaled.finiteAbs u) hk).le
  have h := hμ (matrixLabels hk) s hs hi
  have hr : (matrixLabels (K := K) hk).val.toMatrix.rank = k := matrix_labels_rank k
  rw [hr] at h
  filter_upwards [matrix_labels_ae_of_lower hq hq' μ hk s hs h] with ψ hψ _
  exact (hψ v (Finset.mem_insert_self _ _)).trans (matrix_labels_cost q v hk)

include hq hq' in
/-- The number field has countably many places. A single full-measure
set therefore works for all places and all positive lengths. -/
theorem matrix_labels_ae_all (hμ : MatrixDistribution μ) :
    ∀ᵐ ψ ∂(μ : Measure (MatrixSamples K q)), ∀ (v : Places K) (k : ℕ), 0 < k →
      (ψ v).eval (.diagonal k) = (k : ℝ) ^ labelExponent q v := by
  letI : Countable (Places K) := countable_places K
  exact ae_all_iff.mpr (matrix_labels_ae hq hq' μ hμ)

theorem matrix_distribution_labels (K : Type*) [Field K] [NumberField K] [Scaling K]
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    letI := borel (MatrixSamples K q)
    ∃ μ : ProbabilityMeasure (MatrixSamples K q), MatrixDistribution μ ∧
      ∀ᵐ ψ ∂(μ : Measure (MatrixSamples K q)), ∀ (v : Places K) (k : ℕ), 0 < k →
        (ψ v).eval (.diagonal k) = (k : ℝ) ^ labelExponent q v := by
  borelize (MatrixSamples K q)
  obtain ⟨μ, hμ⟩ := matrix_distribution (K := K) q hq hq'
  exact ⟨μ, hμ, matrix_labels_ae_all hq hq' μ hμ⟩

end
end ZilberPink.Spectrum.Local

/-!
## The direct sum rule at all places on two legs

One full-measure subset works for every place and every pair
of arrays, without counting arrays or choosing a maximizing
point for each summand.
-/

namespace ZilberPink.Spectrum.Local
open MeasureTheory
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [NumberField K] [Scaling K]
  {q : ℝ}

theorem mask_places (v : Places K) : MaskBound (ι := ι) (Scaled.placesNorm v) :=
  match v with
  | .inl a => archimedean_mask a.embedding
  | .inr a => maximum_mask (Scaled.finiteAbs a)

theorem extracts_places (v : Places K) : Extracts (ι := ι) (Scaled.placesNorm v) :=
  match v with
  | .inl a => extracts_arch a.embedding
  | .inr a => extracts_max (Scaled.finiteAbs a)

theorem direct_of_labels [Nonempty ι] (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
    (hq : 0 < q) (hq' : q ≤ 1) (v : Places K)
    (ψ : Character (r (cost f (Scaled.placesNorm v) q))) {u : ℝ} (hu : 0 < u)
    (hd : ∀ k : ℕ, 0 < k → ψ.eval (.diagonal k) = (k:ℝ)^u) (A B : Raw ι K) :
    ψ.eval (A.plus B)^u⁻¹ = ψ.eval A^u⁻¹ + ψ.eval B^u⁻¹ := by
  let P := weightedPrice f hf (Scaled.placesNorm v) hq hq' ψ (mask_places v)
  exact direct_price ψ.eval P.nonneg P.times P.add P.project
    (fun T U e => character_pad T U e f hf _ (extracts_places v) hq hq' ψ) hu hd A B

theorem matrix_prices {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    letI := borel (MatrixSamples K q)
    ∃ μ : ProbabilityMeasure (MatrixSamples K q), MatrixDistribution μ ∧
      ∀ᵐ ψ ∂(μ : Measure (MatrixSamples K q)), ∀ v : Places K,
        (∀ k : ℕ, 0 < k → (ψ v).eval (.diagonal k) = (k:ℝ) ^ labelExponent q v) ∧
        (∀ A B : Raw Bool K, (ψ v).eval (A.plus B)^(labelExponent q v)⁻¹ =
          (ψ v).eval A^(labelExponent q v)⁻¹ + (ψ v).eval B^(labelExponent q v)⁻¹) := by
  borelize (MatrixSamples K q)
  obtain ⟨μ, hμ, hh⟩ := matrix_distribution_labels K q hq hq'
  refine ⟨μ, hμ, ?_⟩
  filter_upwards [hh] with ψ hψ v
  have hu : 0 < labelExponent q v := by cases v <;> unfold labelExponent <;> linarith
  exact ⟨hψ v, direct_of_labels (matrixPoint K) matrix_mono hq hq'.le v (ψ v) hu (hψ v)⟩

end
end ZilberPink.Spectrum.Local

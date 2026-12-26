import ZilberPink.ComplexRational
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import ZilberPink.Spectrum.Adelic.Product
import ZilberPink.Spectrum.Local.SectorPrice
import ZilberPink.Spectrum.Displacement
import ZilberPink.Spectrum.Adelic.ComplexOperators

/-!
# Matrix embeddings

An automorphism of the complex field can realize the
embedding at a given infinite place on all entries of
an arithmetic matrix at once.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open NumberField
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)

theorem exists_change_embedding (φ : K →+* ℂ) :
    ∃ ρ : ℂ ≃+* ℂ, ∀ x, ρ (σ x) = φ x := by
  let B := algebraicClosure ℚ ℂ
  haveI : IsAlgClosure ℚ B := algebraicClosure.isAlgClosure ℚ ℂ
  have h (g : K →ₐ[ℚ] ℂ) (x : K) : g x ∈ B := mem_algebraicClosure_iff.mpr
    (IsAlgebraic.algHom g (Algebra.IsAlgebraic.isAlgebraic x))
  let r (g : K →+* ℂ) : K →ₐ[ℚ] B := g.toRatAlgHom.codRestrict B.toSubalgebra (h g.toRatAlgHom)
  letI := (r σ).toRingHom.toAlgebra
  letI : IsScalarTower ℚ K B := IsScalarTower.of_algebraMap_eq fun x => ((r σ).commutes x).symm
  let e := AlgEquiv.ofBijective ((r φ).liftNormal B) (AlgHom.normal_bijective ℚ B B _)
  obtain ⟨ρ,hρ⟩ := extend_to_complex e.toRingEquiv
  exact ⟨ρ,fun x => (hρ (algebraMap K B x)).trans
    (congrArg (algebraMap B ℂ) ((r φ).liftNormal_commutes B x))⟩

def atPlace (v : InfinitePlace K) : ℂ ≃+* ℂ := (exists_change_embedding σ v.embedding).choose

theorem map_atPlace {ι κ : Type*} (T : Matrix ι κ K) (v : InfinitePlace K) :
    (T.map σ).map (atPlace σ v) = T.map v.embedding :=
  Matrix.ext fun i j => (exists_change_embedding σ v.embedding).choose_spec (T i j)

end
end ZilberPink.Spectrum.Adelic

/-!
## Mixing the archimedean places

Sample a place with its number field weight and independently
sample an evaluation from the given law. Integrating against
this probability amounts to taking the weighted sum of the
expectations at each place.
-/

namespace ZilberPink.Spectrum.Adelic
open MeasureTheory NumberField
noncomputable section

section Finite
variable {I X : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSpace X]
    (w : I → ℝ) (μ : Measure X)

/-- The copy of `μ` over each index has weight `w i`. -/
def finiteMixture : Measure (I × X) :=
  ∑ i, ENNReal.ofReal (w i) • Measure.map (Prod.mk i) μ

theorem finiteMixture_probability [IsProbabilityMeasure μ]
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    IsProbabilityMeasure (finiteMixture w μ) := by
  refine ⟨?_⟩
  simp only [finiteMixture, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
    measure_univ, mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hs,
    ENNReal.ofReal_one]

variable [MeasurableSingletonClass I] (f : I × X → ℝ)

theorem finiteMixture_integrable (hf : ∀ i, Integrable (fun x => f (i,x)) μ) :
    Integrable f (finiteMixture w μ) :=
  integrable_finsetSum_measure.mpr fun i _ =>
    ((measurableEmbedding_prodMk_left i).integrable_map_iff.mpr (hf i)).smul_measure
      ENNReal.ofReal_ne_top

theorem finiteMixture_integral (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, Integrable (fun x => f (i,x)) μ) :
    (∫ p, f p ∂finiteMixture w μ) = ∑ i, w i * ∫ x, f (i,x) ∂μ := by
  have hi := integrable_finsetSum_measure.mp (finiteMixture_integrable w μ f hf)
  rw [finiteMixture, integral_finsetSum_measure hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul,
    (measurableEmbedding_prodMk_left i).integral_map]

end Finite

variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    [MeasurableSpace (InfinitePlace K)] [MeasurableSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))

/-- Joint law of the place at infinity and the arithmetic evaluation. -/
def infiniteLaw : Measure (InfinitePlace K × Evaluation F τ) :=
  finiteMixture (fun v => Scaled.weight (.inl v)) (μ : Measure (Evaluation F τ))

instance : IsProbabilityMeasure (infiniteLaw μ) := by
  refine finiteMixture_probability _ _ (fun v => (Scaled.weight_pos (.inl v)).le) ?_
  simpa only [atInfinity, Finset.sum_disjSum, Finset.sum_empty, add_zero] using
    Scaled.sum_weight_atInfinity K

variable [MeasurableSingletonClass (InfinitePlace K)] [BorelSpace (Evaluation F τ)]
    (f : InfinitePlace K × Evaluation F τ → ℝ)

theorem infiniteLaw_integrable (hf : ∀ v, Continuous (fun z => f (v,z))) :
    Integrable f (infiniteLaw μ) :=
  finiteMixture_integrable _ _ _ fun v =>
    (hf v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem infiniteLaw_integral (hf : ∀ v, Continuous (fun z => f (v,z))) :
    (∫ p, f p ∂infiniteLaw μ) =
      ∑ v, Scaled.weight (.inl v) * ∫ z, f (v,z) ∂(μ : Measure (Evaluation F τ)) :=
  finiteMixture_integral _ _ _ (fun v => (Scaled.weight_pos (.inl v)).le) fun v =>
    (hf v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end
end ZilberPink.Spectrum.Adelic

/-!
## Integrating limiting prices at infinity

Since every infinite place has positive weight, integrability
of a test on the joint space implies integrability at each
place. The weighted sum formula thus applies to limiting
volumes without a continuity hypothesis.
-/

namespace ZilberPink.Spectrum.Adelic
open MeasureTheory NumberField
noncomputable section

theorem finiteMixture_section {I X : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace X] {w : I → ℝ} {μ : Measure X}
    {f : I × X → ℝ} (hf : Integrable f (finiteMixture w μ)) (i : I) (hi : 0 < w i) :
    Integrable (fun x => f (i,x)) μ := by
  have h := integrable_finsetSum_measure.mp hf i (Finset.mem_univ i)
  exact (measurableEmbedding_prodMk_left i).integrable_map_iff.mp
    ((integrable_smul_measure (ENNReal.ofReal_pos.mpr hi).ne' ENNReal.ofReal_ne_top).mp h)

variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    [MeasurableSpace (InfinitePlace K)] [MeasurableSingletonClass (InfinitePlace K)]
    [MeasurableSpace (Evaluation F τ)] (μ : ProbabilityMeasure (Evaluation F τ))
    (f : InfinitePlace K × Evaluation F τ → ℝ)

theorem infiniteLaw_section (hf : Integrable f (infiniteLaw μ)) (v : InfinitePlace K) :
    Integrable (fun z => f (v,z)) (μ : Measure (Evaluation F τ)) :=
  finiteMixture_section hf v (Scaled.weight_pos (.inl v))

theorem infiniteLaw_integral_of_integrable (hf : Integrable f (infiniteLaw μ)) :
    (∫ p, f p ∂infiniteLaw μ) =
      ∑ v, Scaled.weight (.inl v) * ∫ z, f (v,z) ∂(μ : Measure (Evaluation F τ)) :=
  finiteMixture_integral _ _ _ (fun v => (Scaled.weight_pos (.inl v)).le)
    (infiniteLaw_section μ f hf)

end
end ZilberPink.Spectrum.Adelic

/-!
## Matrix prices from an adelic evaluation

At each hub position, apply the complex extension to the
tensor carrying the matrix and its synchronized column
flags. The same evaluation supplies all the positions.
The width in the ordinary sum inequality cancels on taking
logarithms. See §H9b of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Thermal Thermal.Matrices Tensor Local
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {q d l p : ℕ}
    (D : κ → Type) [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d)
    (A : Placement κ ℂ) (a : ℝ) (v : InfinitePlace K)

def matrixPrice : LocalPrice q d l τ :=
  let C := A.config a
  let hs := div_pos ht ((add_pos_of_nonneg_of_pos (hw C) ht).trans_le (sumWidth_ge C ht.le))
  Price.localPrice D e ((U.archPrice ht hw C v).completion hs (dense_embedding v.embedding)) hs ht

theorem matrixPrice_width :
    (U.matrixPrice (q:=q) (l:=l) ht hw D e A a v).width = sumWidth W τ (A.config a) := by
  change τ / (τ / sumWidth W τ (A.config a)) = _
  field_simp

/-- Lean's real logarithm is zero at zero. The identity also
holds for the zero matrix with this convention. -/
theorem matrixPrice_value (B : MatPower q d l p) :
    (U.matrixPrice ht hw D e A a v).value p B =
      Real.log (U.complexPrice ht hw (A.config a) v (Raw.box D e B)) := by
  let C := A.config a
  have he := (add_pos_of_nonneg_of_pos (hw C) ht).trans_le (sumWidth_ge C ht.le)
  let P := (U.archPrice ht hw C v).completion (div_pos ht he) (dense_embedding v.embedding)
  let r := P.val (Raw.box D e B)
  change (U.matrixPrice (q:=q) (l:=l) ht hw D e A a v).width * Real.log r = Real.log (r ^ sumWidth W τ C)
  rw [matrixPrice_width]
  rcases (P.nonneg (Raw.box D e B)).eq_or_lt with h | h
  · rw [show r = 0 from h.symm,Real.zero_rpow he.ne',Real.log_zero,mul_zero]
  exact (Real.log_rpow h _).symm

variable (T : Matrix (Matrices.Index q d) (Matrices.Index l d) K) (c : Counts p l)

theorem matrixPrice_sector :
    (U.matrixPrice ht hw D e A a v).value p (sector (T.map v.embedding) c) =
      Real.log (U.price (A.config a) (.inl v) (Raw.cloud D e T c)) := by
  rw [matrixPrice_value,Raw.box_sector]
  exact congrArg Real.log (U.complex_map ht hw (A.config a) v (Raw.cloud D e T c))

theorem matrixPrice_bound (h : sector (T.map v.embedding) c ≠ 0) :
    (U.matrixPrice ht hw D e A a v).value p (sector (T.map v.embedding) c) ≤
      F.prices (A.config a) (ofRaw (Raw.cloud D e T c)) +
        τ * Real.log (frobenius (sector (T.map v.embedding) c)) := by
  have hX := (Raw.cloud_nonzero_iff D e T c v.embedding).mpr h
  let X : Regular (Option κ) K := ⟨Raw.cloud D e T c,(Tensor.nonzero_iff _).mp hX⟩
  rw [matrixPrice_sector,← cloud_norm D e]
  exact log_price_le F τ (A.config a) X (.inl v) U

theorem continuous_matrixPrice (B : MatPower q d l p) :
    Continuous (fun z : Evaluation F τ => (z.matrixPrice ht hw D e A a v).value p B) := by
  simp_rw [matrixPrice_value]
  by_cases h : (Raw.box D e B).val = 0
  · have he (z : Evaluation F τ) := (z.complex_zero ht hw (A.config a) v _).mpr h
    simp only [he,Real.log_zero]
    exact continuous_const
  exact (continuous_complexPrice ht hw (A.config a) v _).log fun z =>
    (z.complex_pos ht hw (A.config a) v h).ne'

theorem integrable_matrixPrice [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : MeasureTheory.Measure (Evaluation F τ)) [MeasureTheory.IsFiniteMeasure μ] (B : MatPower q d l p) :
    MeasureTheory.Integrable (fun z : Evaluation F τ => (z.matrixPrice ht hw D e A a v).value p B) μ :=
  (continuous_matrixPrice ht hw D e A a v B).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## One law for the matrix sectors at every hub position

The cloud has synchronized flags, the hub has a row-block
index, and the ordinary indices have total dimension $d$.
Use the infinite-place mixture of one joint law of local prices.
On the finite side store a bound for the aggregate cost.
This is the matrix presentation of Appendix A.1 of the
manuscript, using §§A9 and H9b of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField Thermal Thermal.Matrices MeasureTheory
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] {q d l : ℕ}

structure MatrixBounds (T : Matrix (Matrices.Index q d) (Matrices.Index l d) K) where
  b : Places K → ℝ
  nonneg : ∀ v, 0 ≤ b v
  operator : ∀ (v : InfinitePlace K) x,
    ∑ i, ‖(T.map v.embedding).mulVec x i‖^2 ≤ (Real.exp (b (.inl v)))^2 * ∑ j, ‖x j‖^2
  entry : ∀ (v : FinitePlace K) i j, Scaled.finiteAbs v (T i j) ≤ Real.exp (b (.inr v))
  summable : Summable (fun v : FinitePlace K => Scaled.weight (.inr v) * b (.inr v))

namespace MatrixBounds
variable {T : Matrix (Matrices.Index q d) (Matrices.Index l d) K} (B : MatrixBounds T)

def finiteTotal := ∑' v : FinitePlace K, Scaled.weight (.inr v) * B.b (.inr v)

def total := (∑ v : InfinitePlace K, Scaled.weight (.inl v) * B.b (.inl v)) + B.finiteTotal

theorem finite_nonneg : 0 ≤ B.finiteTotal :=
  tsum_nonneg fun _ => mul_nonneg (Scaled.weight_pos _).le (B.nonneg _)

end MatrixBounds

variable [IsTotallyComplex K] {W : Config ℂ → ℝ} {F : ModularFamily K W}
    {τ : ℝ} (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (e : (∀ i, D i) ≃ Fin d)
    {T : Matrix (Matrices.Index q d) (Matrices.Index l d) K} (σ : K →+* ℂ)
    (P : Pivots (T.map σ)) (s : Fin l → ℝ) (B : MatrixBounds T)
    [MeasurableSpace (InfinitePlace K)] [MeasurableSingletonClass (InfinitePlace K)]
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))

/-- Prices for the constant-matrix estimate. The component
at finite places is an upper bound on the aggregate cost. -/
def matrixLaw : Matrices.Prices (infiniteLaw μ) (T.map σ) :=
  Placement.prices F hw hd h D e T σ P s τ ht (infiniteLaw μ)
    (fun z => atPlace σ z.1) (fun z => B.b (.inl z.1)) B.finiteTotal
    (infiniteLaw_integrable μ _ fun v =>
      show Continuous (fun _ : Evaluation F τ => B.b (.inl v)) from continuous_const)
    (fun _ => B.nonneg _) B.finite_nonneg
    (fun z y => by rw [map_atPlace]; exact B.operator _ _)
    (fun a z => z.2.matrixPrice ht hw D e (Placement.plane h) a z.1)
    (fun a i => (Placement.plane h).value F D e T σ a i + τ * B.finiteTotal)
    (fun a _ i => infiniteLaw_integrable μ _ fun v => Evaluation.continuous_matrixPrice ht hw D e
      (Placement.plane h) a v (sector ((T.map σ).map (atPlace σ v)) i.x))
    (fun a _ => infiniteLaw_integrable μ _ fun v => Evaluation.continuous_matrixPrice ht hw D e
      (Placement.plane h) a v (power (scored ((T.map σ).map (atPlace σ v)) s τ) 1))
    (fun a _ i z => by
      change (z.2.matrixPrice ht hw D e (Placement.plane h) a z.1).value _ _ ≤ _
      rw [map_atPlace]
      have hi := (Raw.cloud_nonzero_iff D e T i.x z.1.embedding).mp ((Raw.cloud_nonzero_iff D e T i.x σ).mpr i.ne)
      rw [Placement.value,mul_div_cancel₀ _ i.real_pos.ne']
      exact z.2.matrixPrice_bound ht hw D e (Placement.plane h) a z.1 T i.x hi)
    (fun _ _ _ => le_rfl)

local notation "J" => matrixLaw ht hw hd h D e σ P s B μ

theorem matrix_budget : (∫ z, (J).b z ∂infiniteLaw μ) + (J).finBudget = B.total := by
  change (∫ z, B.b (.inl z.1) ∂infiniteLaw μ) + B.finiteTotal = _
  rw [infiniteLaw_integral μ _ (fun v =>
      show Continuous (fun _ : Evaluation F τ => B.b (.inl v)) from continuous_const)]
  simp only [integral_const,probReal_univ,one_smul]
  rfl

end
end ZilberPink.Spectrum.Adelic

/-!
## Existence of a matrix budget

Take the positive part of the log operator norm at infinity.
At finite places adjoin the entry one to the coefficient
array. Its log maximum is nonnegative and finitely supported,
even for a zero matrix or an empty format.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField Thermal.Matrices
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] {q d l : ℕ}

theorem MatrixBounds.nonempty (T : Matrix (Index q d) (Index l d) K) : Nonempty (MatrixBounds T) := by
  let A : Raw Unit K :=
    ⟨fun _ => Option (Index q d × Index l d),fun x => (x ()).elim 1 (fun i => T i.1 i.2)⟩
  let X : Regular Unit K := ⟨A,fun _ => none,one_ne_zero⟩
  let r (v : InfinitePlace K) := max 1 (Operator.euclideanNorm (T.map v.embedding))
  let n (v : FinitePlace K) := (Scaled.placesNorm (.inr v)).norm A
  have hn (v : FinitePlace K) : 1 ≤ n v := by
    have h := (LocalNorm.maximum (Scaled.finiteAbs v)).entry_le A (fun _ => none)
    change Scaled.finiteAbs v 1 ≤ n v at h
    rwa [map_one] at h
  let b : Places K → ℝ := Sum.elim (fun v => Real.log (r v)) (fun v => Real.log (n v))
  refine ⟨⟨b,?_,?_,?_,?_⟩⟩
  · rintro (v | v)
    · exact Real.log_nonneg (le_max_left _ _)
    exact Real.log_nonneg (hn v)
  · intro v
    have hp : 0 < r v := zero_lt_one.trans_le (le_max_left _ _)
    rw [show Real.exp (b (.inl v)) = r v from Real.exp_log hp]
    exact (Operator.complexBound_iff (T.map v.embedding) hp.le).mpr (le_max_right _ _)
  · intro v i j
    rw [show Real.exp (b (.inr v)) = n v from Real.exp_log (zero_lt_one.trans_le (hn v))]
    exact (LocalNorm.maximum (Scaled.finiteAbs v)).entry_le A (fun _ => some (i,j))
  exact (Scaled.summable_weighted_log_norm X).comp_injective Sum.inr_injective

end
end ZilberPink.Spectrum.Adelic

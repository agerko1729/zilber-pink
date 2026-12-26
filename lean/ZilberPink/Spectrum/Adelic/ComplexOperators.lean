import ZilberPink.Spectrum.Adelic.ComplexRules

/-!
# Euclidean operator norms in fixed formats

The norm of a full matrix is continuous in its complex
entries. It bounds the embedded operator even when the
vectors being tested have entries in the number field.
-/

namespace ZilberPink.Spectrum.Adelic.Operator
noncomputable section
variable {I O : Type} [Fintype I] [Fintype O]

def ComplexBound (M : O → I → ℂ) (b : ℝ) : Prop :=
  ∀ u : I → ℂ, ∑ y, ‖act M u y‖^2 ≤ b^2 * ∑ x, ‖u x‖^2

private def euclidean : (O → I → ℂ) ≃ₗ[ℂ] (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ O) := by
  classical
  exact (Matrix.ofLinearEquiv ℂ).trans (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)

def euclideanNorm (M : O → I → ℂ) : ℝ := ‖euclidean M‖

theorem euclideanNorm_nonneg (M : O → I → ℂ) : 0 ≤ euclideanNorm M := norm_nonneg _

theorem continuous_euclideanNorm : Continuous (euclideanNorm (I:=I) (O:=O)) :=
  (euclidean (I:=I) (O:=O)).toLinearMap.continuous_of_finiteDimensional.norm

theorem complexBound_iff (M : O → I → ℂ) {b : ℝ} (hb : 0 ≤ b) :
    ComplexBound M b ↔ euclideanNorm M ≤ b := by
  have hh (u : EuclideanSpace ℂ I) :
      (∑ y, ‖act M (WithLp.ofLp u) y‖^2 ≤ b^2 * ∑ x, ‖u x‖^2) ↔ ‖euclidean M u‖ ≤ b * ‖u‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _)),mul_pow,
      EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    rfl
  constructor
  · intro h
    exact (euclidean M).opNorm_le_bound hb fun u => (hh u).mp (h (WithLp.ofLp u))
  intro h u
  exact (hh (WithLp.toLp 2 u)).mpr ((euclidean M).le_of_opNorm_le h _)

variable {K : Type*} [Field K] [NumberField K] [Scaling K] (v : NumberField.InfinitePlace K)

theorem bound_embedded (M : O → I → K) :
    Bound (.inl v) M (euclideanNorm (fun y x => v.embedding (M y x))) := by
  let L := fun y x => v.embedding (M y x)
  have h := (complexBound_iff L (euclideanNorm_nonneg L)).mpr le_rfl
  intro u
  have he (y : O) : v.embedding (act M u y) = act L (v.embedding ∘ u) y := by
    change v.embedding (∑ x, M y x * u x) = _
    simp only [map_sum,map_mul]
    rfl
  simp_rw [he]
  exact h _

end
end ZilberPink.Spectrum.Adelic.Operator

/-!
## Operator bounds for complex prices

Approximate the site maps and the input tensor simultaneously
in fixed formats. Use the actual Euclidean operator norm in
the closed inequality, so no constraint on the norm of an
approximant is needed. This gives the complex restriction
bound of §A9 of OpenAI's *Adelic comparison for tensors and
Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Operator
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : InfinitePlace K) (X Y : Raw C.leg ℂ)

variable (M : ∀ i, Y.site i → X.site i → ℂ)
    (hY : ∀ y, Y.val y = ∑ x, (∏ i, M i (y i) (x i)) * X.val x)
include hY

/-- Operator bound on the entire product of site matrices. -/
theorem complex_operator_bound {b : ℝ} (hb : 0 ≤ b) (hM : ComplexBound (tensor M) b) :
    U.complexPrice ht hw C v Y ≤ U.complexPrice ht hw C v X * b^τ := by
  let B := fun A : Table X Y ℂ => euclideanNorm (tensor A)
  have hc : Continuous B := continuous_euclideanNorm.comp (continuous_tensor C X Y)
  have ha (A : Table X Y K) : 0 ≤ B (mapTable v.embedding A) ∧ Bound (.inl v) (tensor A) (B (mapTable v.embedding A)) := by
    refine ⟨euclideanNorm_nonneg _,?_⟩
    have he : tensor (mapTable v.embedding A) = fun y x => v.embedding (tensor A y x) := by
      funext y x
      exact (map_prod v.embedding (fun i => A i (y i) (x i)) Finset.univ).symm
    unfold B
    rw [he]
    exact bound_embedded v _
  refine (extend_bound U ht hw C (.inl v) v.embedding X Y (Local.dense_embedding v.embedding)
    _ (U.complex_continuous ht hw C v) (U.complex_map ht hw C v) M hY B hc ha).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (euclideanNorm_nonneg _) ((complexBound_iff _ hb).mp hM) ht.le)
    (U.complex_nonneg ht hw C v X)

/-- Alternatively supply one bound for each site matrix. -/
theorem complex_operators (b : C.leg → ℝ) (hb : ∀ i, 0 ≤ b i) (hM : ∀ i, ComplexBound (M i) (b i)) :
    U.complexPrice ht hw C v Y ≤ U.complexPrice ht hw C v X * (∏ i, b i)^τ := by
  let B := fun A : Table X Y ℂ => ∏ i, euclideanNorm (A i)
  have hc : Continuous B :=
    continuous_finsetProd _ fun i _ => continuous_euclideanNorm.comp (continuous_apply i)
  have hpos (A : Table X Y ℂ) : 0 ≤ B A := Finset.prod_nonneg fun _ _ => euclideanNorm_nonneg _
  have ha (A : Table X Y K) : 0 ≤ B (mapTable v.embedding A) ∧ Bound (.inl v) (tensor A) (B (mapTable v.embedding A)) :=
    ⟨hpos _,tensor_bound A _ (fun _ => euclideanNorm_nonneg _) (fun i => bound_embedded v (A i))⟩
  have hm : B M ≤ ∏ i, b i := Finset.prod_le_prod (fun _ _ => euclideanNorm_nonneg _)
    (fun i _ => (complexBound_iff _ (hb i)).mp (hM i))
  exact (extend_bound U ht hw C (.inl v) v.embedding X Y (Local.dense_embedding v.embedding)
    _ (U.complex_continuous ht hw C v) (U.complex_map ht hw C v) M hY B hc ha).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos M) hm ht.le) (U.complex_nonneg ht hw C v X))

end
end ZilberPink.Spectrum.Adelic.Evaluation

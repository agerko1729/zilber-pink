import ZilberPink.Spectrum.Volumes.Local
import ZilberPink.ThermalPackets

/-!
# Reading a matrix at a prescribed complex embedding

Two embeddings at the same infinite place agree up to
complex conjugation. Transport coefficients to the chosen
representative of the place before evaluating the price.
This is an isometry fixing every real score multiplier.
It requires no conjugation invariance of an evaluation.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField Thermal Thermal.Matrices
noncomputable section
variable {K : Type*} [Field K]
    (j : K →+* ℂ) (w : InfinitePlace K)

open Classical in
def orientation : ℂ ≃+* ℂ :=
  if j = w.embedding then RingEquiv.refl ℂ else Complex.conjAe.toRingEquiv

theorem orientation_isometry : Isometry (orientation j w) := by
  unfold orientation
  split
  · exact isometry_id
  exact Complex.isometry_conj

@[simp] theorem orientation_real (r : ℝ) : orientation j w (r:ℂ) = r := by
  unfold orientation
  split
  · rfl
  exact Complex.conj_ofReal _

theorem orientation_apply (hw : InfinitePlace.mk j = w) (x : K) :
    orientation j w (j x) = w.embedding x := by
  unfold orientation
  split
  · rename_i h
    exact congrArg (fun f : K →+* ℂ => f x) h
  rename_i h
  have he := (InfinitePlace.mk_eq_iff.mp (hw.trans w.mk_embedding.symm)).resolve_left h
  exact congrArg (fun f : K →+* ℂ => f x) he

variable {q d l p : ℕ}

theorem orientation_scored (hw : InfinitePlace.mk j = w) (T : Matrix (Index q d) (Index l d) K)
    (s : Fin l → ℝ) (τ : ℝ) :
    (scored (T.map j) s τ).map (orientation j w) = scored (T.map w.embedding) s τ := by
  ext a b
  simp only [Matrix.map_apply,scored,map_mul,orientation_real,orientation_apply j w hw]

theorem orientation_power (hw : InfinitePlace.mk j = w) (T : Matrix (Index q d) (Index l d) K)
    (s : Fin l → ℝ) (τ : ℝ) (p : ℕ) :
    (power (scored (T.map j) s τ) p).map (orientation j w) = power (scored (T.map w.embedding) s τ) p := by
  rw [← orientation_scored j w hw]
  ext a b
  exact map_prod (orientation j w) (fun k => scored (T.map j) s τ (a k) (b k)) Finset.univ

section
variable {κ : Type} [Fintype κ] [Nonempty κ] (D : κ → Type) [∀ i, Fintype (D i)]
    (e : (∀ i, D i) ≃ Fin d)

theorem map_box (ρ : ℂ ≃+* ℂ) (B : MatPower q d l p) :
    (Raw.box D e B).mapField ρ.toRingHom = Raw.box D e (B.map ρ) := by
  unfold Raw.mapField Raw.box
  congr 1
  funext x
  simp only [apply_ite ρ.toRingHom,map_zero,Matrix.map_apply]
  rfl

end

namespace Evaluation
variable [NumberField K] [Scaling K] [IsTotallyComplex K] {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hW : ∀ C, 0 ≤ W C)

def orientedPrice (C : Config ℂ) (j : K →+* ℂ) (w : InfinitePlace K) (X : Raw C.leg ℂ) : ℝ :=
  U.complexPrice ht hW C w (X.mapField (orientation j w).toRingHom)

theorem orientedPrice_map (C : Config ℂ) (j : K →+* ℂ) (w : InfinitePlace K)
    (hw : InfinitePlace.mk j = w) (X : Raw C.leg K) :
    U.orientedPrice ht hW C j w (X.mapField j) = U.price C (.inl w) X := by
  unfold orientedPrice
  rw [← U.complex_map ht hW]
  apply congrArg
  unfold Raw.mapField
  congr 1
  exact funext fun x => orientation_apply j w hw (X.val x)

variable {κ : Type} [Fintype κ] [Nonempty κ] [DecidableEq κ] (D : κ → Type) [∀ i, Fintype (D i)]
    (e : (∀ i, D i) ≃ Fin d)

theorem oriented_scoredValue (A : Placement κ ℂ) (a : ℝ)
    (j : K →+* ℂ) (w : InfinitePlace K) (hw : InfinitePlace.mk j = w)
    (T : Matrix (Index q d) (Index l d) K) (s : Fin l → ℝ) :
    Real.log (U.orientedPrice ht hW (A.config a) j w (Raw.box D e (power (scored (T.map j) s τ) 1))) =
      (U.matrixPrice ht hW D e A a w).scoredValue (T.map w.embedding) s := by
  rw [orientedPrice,map_box,orientation_power j w hw,LocalPrice.scoredValue,matrixPrice_value]

end Evaluation
end
end ZilberPink.Spectrum.Adelic

/-!
## Sampling packets from the mixed archimedean law

The first marginal has the usual number field weights.
An oriented packet therefore has twice its mass among
all embeddings, even after enlarging the coefficient field.
-/

namespace ZilberPink.Spectrum.Adelic
open MeasureTheory NumberField GaloisPacket RiemannCover
noncomputable section

section Weights
variable {L : Type*} [Field L] [NumberField L] [Scaling L]
    {W : Config ℂ → ℝ} {F : ModularFamily L W} {τ : ℝ}
    [MeasurableSpace (InfinitePlace L)] [MeasurableSingletonClass (InfinitePlace L)]
    [MeasurableSpace (Evaluation F τ)] (μ : ProbabilityMeasure (Evaluation F τ))

theorem infiniteLaw_weight (v : InfinitePlace L) :
    (infiniteLaw μ).real (Prod.fst ⁻¹' {v}) = v.mult / (Module.finrank ℚ L : ℝ) := by
  classical
  let S : Set (InfinitePlace L × Evaluation F τ) := Prod.fst ⁻¹' {v}
  have hs : MeasurableSet S := (measurableSet_singleton v).preimage measurable_fst
  have he (w : InfinitePlace L) : Prod.mk w ⁻¹' S = if w = v then Set.univ else ∅ := by
    ext z
    by_cases h : w = v <;> simp [S,h]
  change ((infiniteLaw μ) S).toReal = Scaled.weight (.inl v)
  simp only [infiniteLaw,finiteMixture,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply measurable_prodMk_left hs,he]
  rw [Fintype.sum_eq_single v]
  · simp only [↓reduceIte,measure_univ,mul_one,ENNReal.toReal_ofReal (Scaled.weight_pos (.inl v)).le]
  intro w hw
  rw [if_neg hw,measure_empty,mul_zero]

end Weights

variable {L : SubfieldQ} [NumberField L] [Scaling L]
    {W : Config ℂ → ℝ} {F : ModularFamily L W} {τ : ℝ}
    [MeasurableSpace (InfinitePlace L)] [MeasurableSingletonClass (InfinitePlace L)]
    [MeasurableSpace (Evaluation F τ)] (μ : ProbabilityMeasure (Evaluation F τ))

/-- Keep both the place and its local functional throughout the experiment. -/
def sampling : Thermal.Places.Sampling L (infiniteLaw μ) where
  place := Prod.fst
  meas A := A.toFinite.measurableSet.preimage measurable_fst
  weight := infiniteLaw_weight μ

theorem packet_mass {K : SubfieldQ} [FiniteDimensional ℚ K] (h : K ≤ L) (g : GalQ) {i : K}
    (hi : embedding K g i = Complex.I) :
    (infiniteLaw μ).real (Prod.fst ⁻¹' (InfinitePlace.mk '' packet h g)) = 2 / (Module.finrank ℚ K : ℝ) := by
  have he := (sampling μ).event_mass (Thermal.Places.packet_oriented (h:=h) hi)
  rw [mass_packet] at he
  exact he.trans (by ring)

end
end ZilberPink.Spectrum.Adelic

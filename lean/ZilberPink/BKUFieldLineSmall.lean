import ZilberPink.BKUFieldLine
import ZilberPink.MotionSpectrumFixed
import ZilberPink.SpinFullMonodromy
import ZilberPink.SpinJetReduction
import ZilberPink.TransvectionIrreducible

/-!
# Arithmetic patches from integral conjugate traces

On a line punctured at algebraic parameters, the integral spectrum
test for one logarithmic realization suffices with full Lie monodromy.
In ranks at most three neither hypothesis is needed.
-/

namespace ZilberPink

open Coordinates Filter
open scoped Topology
noncomputable section

namespace Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ}
    {M : ProjectiveModel X n} {x : X} {V : Variation M r} {L : M.ImmersedPlot (whole X) x d}

/-- With locally constant flags we can normalize the de Rham
frame to the identity by a constant comparison. -/
theorem exists_patch_of_period_zero (V : Variation M r) (hp : V.data.p (whole X) = 0)
    (L : M.ImmersedPlot (whole X) x d) : ∃ D : V.ArithmeticPatch L, D.i = x := by
  let B := V.H x x
  have hd := (V.polarized x x (V.covers x)).basis
  have he : B⁻¹ * B = 1 := B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd)
  have hi : L.g 0 ∈ V.patch x := by rw [L.center]; exact V.covers x
  have hf : HorizontalFrame V.label (V.H x ∘ L.g) (fun _ => B) := by
    apply V.horizontalFrame_of_flags (B := fun _ => B) L.plot hi (fun _ _ => analyticAt_const)
    filter_upwards [V.eventually_step_eq_of_period_zero hp L.plot L.lands hi] with t ht
    rw [L.center] at ht
    exact ⟨hd, fun p => (ht p).symm⟩
  have h : BaseDeRham (M.chart L.j ∘ L.g) (fun _ => B⁻¹) (fun _ => B) := by
    refine ⟨fun _ _ => 0, ?_, fun _ _ _ => Fuchsian.regular_constant isAlgebraic_zero, ?_⟩
    · intro i j
      simp only [he, Matrix.one_apply]
      by_cases hij : i = j
      · simp only [if_pos hij]; exact Fuchsian.regular_constant isAlgebraic_one
      · simp only [if_neg hij]; exact Fuchsian.regular_constant isAlgebraic_zero
    refine Eventually.of_forall fun t v => ?_
    simp only [smul_zero, Finset.sum_const_zero, zero_mul, neg_zero]
    ext i j
    change fderiv ℂ (fun _ : Vec d => B⁻¹ i j) t v = 0
    simp
  exact ⟨⟨x, V.covers x, _, hf, fun _ => B⁻¹, fun _ _ => analyticAt_const,
    Matrix.det_ne_zero_of_right_inverse he, h⟩, rfl⟩

/-- Undo a Tate shift without changing either frame. -/
def ArithmeticPatch.unshift {k : ℤ} (D : (V.tateShift k).ArithmeticPatch L) :
    V.ArithmeticPatch L where
  i := D.i
  mem := D.mem
  S := D.S
  frame := by
    have h := TateShift.horizontal (-k) D.frame
    have he : TateShift.label (V.tateShift k).label (-k) = V.label := by
      ext i
      change V.label i - k - (-k) = V.label i
      omega
    rw [he] at h
    exact h
  c := D.c
  analytic := D.analytic
  invertible := D.invertible
  deRham := D.deRham

end Coordinates.Variation

namespace Fuchsian

open AffineLine ScottMotion

variable {P : Finset ℂ} {r d : ℕ} {x z : Space P} {V : Variation (model P) r} {A : ℂ → Mat r}

theorem Realization.exists_patch_of_integralSpectra (C : Realization V A) (hA : LogarithmicEnds P A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hv : V.FullMonodromyLie (smooth P) z)
    (hi : IntegralSpectra P A) (L : (model P).ImmersedPlot (whole (Space P)) x d) :
    ∃ D : V.ArithmeticPatch L, D.i = x := by
  have ht : Infinitesimal.Equations.Filtered.OmitsDisks V (defaultMark P) :=
    (omitsDisks_iff_spectra C hA (EllipticMotion.analytic_conjugates (C.regular_of_logarithmicEnds hA))).mpr hi
  exact ((arithmetic_iff_omissions hp (defaultMark_algebraic P)).mpr ht).exists_patch_of_full hp hv L

theorem exists_patch_of_dimension_le_five (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hv : V.FullMonodromyLie (smooth P) z) (hn : V.monodromyDimension z ≤ 5)
    (L : (model P).ImmersedPlot (whole (Space P)) x d) : ∃ D : V.ArithmeticPatch L, D.i = x := by
  obtain ⟨A, C, _, hA, _⟩ := V.exists_regular_realization
  exact C.exists_patch_of_integralSpectra hA hp hv
    (SpinSquare.integral_spectra_of_dimension_le_five C hA ⟨coord z, coord_notMem z⟩ hn) L

/-- Every polarizable integral variation of rank at most three on the
algebraically punctured line has arithmetic patches in any ambient plot. -/
theorem exists_patch_of_rank_le_three (V : Variation (model P) r)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hr : r ≤ 3)
    (L : (model P).ImmersedPlot (whole (Space P)) x d) : ∃ D : V.ArithmeticPatch L, D.i = x := by
  by_cases h : V.data.p (whole (Space P)) = 0
  · exact V.exists_patch_of_period_zero h L
  have hn : 0 < V.data.p (whole (Space P)) := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm h)
  rcases hr.lt_or_eq with hr | rfl
  · obtain ⟨i, j, he⟩ := V.adjacent_of_positive_period hn
    have hij : i ≠ j := by rintro rfl; omega
    have h₂ : r = 2 := by omega
    subst r
    have ha := (arithmetic_iff_omissions hp (defaultMark_algebraic P)).mpr
      (SpinSquare.of_rank_le_three V (by omega) _)
    exact ha.exists_patch hp (HiggsGerm.endVanishing_of_irreducible
      (V.irreducible_two_of_period (smooth P) x hn)) L
  obtain ⟨k, hw, _⟩ := SpinSquare.exists_shift hn
  have hm := (V.tateShift k).fullMonodromyLie_three (smooth P) hw (hn.trans_le (V.period_le_shift k _)) x
  have ha := (arithmetic_iff_omissions hp (defaultMark_algebraic P)).mpr (SpinSquare.omits_three (V.tateShift k) _)
  obtain ⟨D, hD⟩ := ha.exists_patch_of_full hp hm L
  exact ⟨D.unshift, hD⟩

end Fuchsian
end
end ZilberPink

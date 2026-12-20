import ZilberPink.MovingPuncturesReturn
import ZilberPink.MONormalizer
import ZilberPink.PeriodFactorIndex

/-!
# Displaced comparisons normalize the algebraic monodromy

For an arithmetic logarithmic connection, normalize the ordinary
returns over a conjugate parameter using the conjugate central
comparison. Their containment in the original algebraic monodromy
group gives a normalizer in the common local Betti marking.
-/

namespace ZilberPink.Fuchsian.Realization

open Matrix Filter Coordinates Infinitesimal AffineLine PathCover ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (C : Realization V A) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hl : LogarithmicEnds P A) (ha : ArithmeticRegular P A)

include hp hl ha in
private theorem displaced_return (x y : punctured P) (σ : ArithmeticAut) (hσ : σ x.val = y.val)
    (γ : Path y y) :
    let T := (σ.toRingHom.mapMatrix (initial x C))⁻¹ * initial y C
    T * V.loopMatrices (classicalLine P) y (.fromPath (.mk γ)) * T⁻¹ ∈
      V.algebraicMonodromy (of x.val x.property) := by
  have he (z : ℂ) (hz : z ∉ P) : conjugate σ A z = A z := by
    unfold conjugate
    rw [← ha.equivariant hp σ _ (off_arithmetic hp σ.symm hz), σ.apply_symm_apply]
  let E : Realization V (conjugate σ A) :=
    ⟨C.C, C.det, fun z => by rw [he _ (coord_notMem z)]; exact C.equation z, C.overlap⟩
  have hsub : P.image σ ⊆ P := by
    rintro _ hmem
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
    rwa [σ.fix (hp u hu)]
  have hh := moving_mem_monodromy x C σ hl hsub hσ (fun _ ht => E.analytic_connection ht) γ
  let X := σ.toRingHom.mapMatrix (initial x C)
  let Y := initial y C
  have hx := isUnit_iff_ne_zero.mpr (initial_map_det x C σ)
  have hy := isUnit_iff_ne_zero.mpr (initial_det y C)
  have hd : (Y⁻¹ * X).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero (Y.isUnit_nonsing_inv_det hy).ne_zero hx.ne_zero
  have hr : returnMatrix (conjugate σ A) γ Y = V.loopMatrices (classicalLine P) y (.fromPath (.mk γ)) :=
    E.returnMatrix_eq_betti γ
  change returnMatrix (conjugate σ A) γ X ∈ _ at hh
  rw [show X = Y * (Y⁻¹ * X) by rw [←mul_assoc, Y.mul_nonsing_inv hy, one_mul],
    returnMatrix_mul (fun t => E.analytic_connection (γ t).property) _ _ hd, hr,
    Matrix.mul_inv_rev, Y.nonsing_inv_nonsing_inv hy] at hh
  change (X⁻¹ * Y) * _ * (X⁻¹ * Y)⁻¹ ∈ _
  rwa [Matrix.mul_inv_rev, X.nonsing_inv_nonsing_inv hx]

include hp hl ha in
theorem near_conjugate_normalizer (x : Space P) :
    (model P).Near x (fun y => ∀ σ : ArithmeticAut, σ (coord x) = coord y →
      (σ.toRingHom.mapMatrix (C.C x (coord x)))⁻¹ * C.C x (coord y) ∈
        groupNormalizer (V.algebraicMonodromy x)) := by
  refine ((V.open_connectedPatch (smooth P) x x (V.mem_connectedPatch x)).and (C.overlap x)).mono ?_
  rintro y ⟨hy, hc⟩ σ hσ
  let e := V.transition (V.covers y) (V.connectedPatch_subset x hy)
  obtain ⟨η, hη⟩ := V.exists_transition_path (V.mem_connectedPatch y) hy
  have he : e.conjugateGroup (V.monodromyGroup x) = V.monodromyGroup y := by
    rw [← V.conjugate_monodromy η, hη]
  let u : punctured P := ⟨coord x, coord_notMem x⟩
  let v : punctured P := ⟨coord y, coord_notMem y⟩
  let T := (σ.toRingHom.mapMatrix (initial u C))⁻¹ * initial v C
  have hT : T.det ≠ 0 := by
    rw [show T = (σ.toRingHom.mapMatrix (initial u C))⁻¹ * initial v C from rfl, det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr (initial_map_det u C σ))).ne_zero
      (initial_det v C)
  rw [← hc (V.connectedPatch_subset x hy), ← mul_assoc]
  change T * e.l ∈ groupNormalizer (matrixClosure (V.monodromyGroup x))
  refine mem_groupNormalizer_matrixClosure _ (by rw [det_mul]; exact mul_ne_zero hT e.det_left_ne_zero) ?_
  intro b hb
  have hmem : e * b * e⁻¹ ∈ V.monodromyGroup y := by
    rw [← he, e.conj_mem_conjugateGroup]
    exact hb
  have hu : (e * b * e⁻¹).l ∈ Set.range (V.loopMatrices (classicalLine P) v) := by
    rw [V.loopMatrices_range]
    exact ⟨_, hmem, rfl⟩
  obtain ⟨g, hg⟩ := hu
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  have h := displaced_return C hp hl ha u v σ hσ γ
  change T * V.loopMatrices (classicalLine P) v (.fromPath (.mk γ)) * T⁻¹ ∈ matrixClosure (V.monodromyGroup x) at h
  rw [hγ, hg, RationalChange.mul_l, RationalChange.mul_l, RationalChange.inv_l] at h
  simpa only [Matrix.mul_inv_rev, Matrix.inv_eq_right_inv e.lv, mul_assoc] using h

end
end ZilberPink.Fuchsian.Realization

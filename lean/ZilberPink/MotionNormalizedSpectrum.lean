import ZilberPink.MotionSpectrumWord
import ZilberPink.MotionSitesValues

/-!
# Unmarked spectra and conjugated logarithmic comparisons
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {Q P : Finset ℂ} {x y : punctured P}
    {V : Variation (model P) r} {A B : ℂ → Mat r}

open Energy.Characters LogDegree

theorem spectrumAt_change (ha : AnalyticOnNhd ℂ A (punctured P)) (x y : punctured P) :
    spectrumAt P x.val A = spectrumAt P y.val A := by
  obtain ⟨e,he⟩ := exists_markSlide x y
  rw [spectrumAt_eq_range x ha (L:=1) (by simp),spectrumAt_eq_range y ha (L:=1) (by simp)]
  apply Subset.antisymm
  · rintro t ⟨g,rfl⟩
    exact ⟨e.loops g,he.trace ha g⟩
  rintro t ⟨g,rfl⟩
  exact ⟨e.symm.loops g,he.symm.trace ha g⟩

/-- The gauge comparison needs logarithmic frames at the ends. The
splitting indices and the spectra of the residues need not be normalized. -/
theorem conjugate_spectrum_eq (C : Realization V A) (D : Realization V B)
    (hA : LogarithmicEnds P A) (hB : LogarithmicEnds P B) (σ : ArithmeticAut)
    (ha : AnalyticOnNhd ℂ (conjugate σ A) (punctured (P.image σ)))
    (hb : AnalyticOnNhd ℂ (conjugate σ B) (punctured (P.image σ))) (y : punctured (P.image σ)) :
    spectrumAt (P.image σ) y.val (conjugate σ A) = spectrumAt (P.image σ) y.val (conjugate σ B) := by
  let x : punctured P := ⟨σ.symm y.val,fun h => y.property (Finset.mem_image.mpr ⟨_,h,σ.apply_symm_apply _⟩)⟩
  have hc : AnalyticOnNhd ℂ A (punctured P) := fun _ hz => C.analytic_connection hz
  have hd : AnalyticOnNhd ℂ B (punctured P) := fun _ hz => D.analytic_connection hz
  have hh (γ : Path x x) : returnMatrix B γ (initial x D) * 1 = 1 * returnMatrix A γ (initial x C) := by
    rw [ConjugateReturn.initial,ConjugateReturn.initial,D.returnMatrix_eq_betti γ,C.returnMatrix_eq_betti γ,mul_one,one_mul]
  obtain ⟨F,hF,h₀⟩ := (BoundaryFamily.generates_all.intertwines_iff_horizontal hc hd
    (initial_det x C) (initial_det x D) 1).mp (fun γ _ => hh γ)
  have hr := hF.regular_of_logarithmicEnds hA hB
  have hf := hF.conjugate_moving hr σ Subset.rfl
  have he : conjugate σ F y.val = σ.toRingHom.mapMatrix (initial x D) * 1 *
      (σ.toRingHom.mapMatrix (initial x C))⁻¹ := by
    rw [← show σ x.val = y.val from σ.apply_symm_apply _,conjugate_apply,h₀,map_mul,map_mul,map_one]
    rw [show σ.toRingHom.mapMatrix (initial x C)⁻¹ = (σ.toRingHom.mapMatrix (initial x C))⁻¹ from
      EndHodge.map_inv σ.toRingHom (initial_det x C)]
  have hw := (BoundaryFamily.generates_all.intertwines_iff_horizontal ha hb
    (initial_map_det x C σ) (initial_map_det x D σ) 1).mpr ⟨_,hf,he⟩
  rw [spectrumAt_eq_range y ha (initial_map_det x C σ),spectrumAt_eq_range y hb (initial_map_det x D σ)]
  apply congrArg range
  funext g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  rw [←hγ,returnRep_loop,returnRep_loop]
  exact congrArg trace (by simpa only [one_mul,mul_one] using (hw γ (mem_univ γ)).symm)

end
end ZilberPink.ScottMotion

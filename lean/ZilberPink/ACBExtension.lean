import ZilberPink.ACBFrame
import ZilberPink.ACBSlice
import ZilberPink.ACBHorizontal

/-!
# Extending a marked horizontal disk

The splitting has a polarized limit in the original
marking. A holomorphic frame extends the entire filtration
and satisfies Griffiths transversality at the puncture.
No regularity of the original choice of basis in a
Hodge summand is required.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Filter Matrix Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r}

theorem HorizontalDisk.extension (h : HorizontalDisk w a Q H) :
    ∃ F : ℂ → Mat r, AnalyticAt ℂ F 0 ∧ Polarized w a Q (F 0) ∧
      HorizontalFrame a (Function.update H 0 (F 0) ∘ center 0) (F ∘ center 0) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), (F z).det ≠ 0 ∧ ∀ p, step a (F z) p = step a (H z) p := by
  obtain ⟨C,hc,hpol,hc'⟩ := h.exists_continuous_splitting
  have hC : HorizontalDisk w a Q C := hc'.mono fun _ hz => hz.1
  obtain ⟨F,hF,h₀,hflags⟩ := hC.exists_flag_extension hc hpol.self_of_nhds.basis
  have hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (F z).det ≠ 0 ∧ ∀ p, step a (F z) p = step a (H z) p := by
    filter_upwards [h,hc',hflags.filter_mono nhdsWithin_le_nhds] with z hz hc hf
    exact ⟨hf.1,fun p => (hf.2 p).trans (steps_eq_of_parts hc.1.1.basis hz.1.basis hc.2 p)⟩
  have hB : Polarized w a Q (F 0) := h₀.symm ▸ hpol.self_of_nhds
  refine ⟨F,hF,hB,?_,hf⟩
  have hh := hC.horizontal_extension hF hflags
  refine ⟨hh.analytic,?_,hh.horizontal⟩
  filter_upwards [(tendsto_center 0).eventually (eventually_nhdsWithin_iff.mp hf)] with t ht
  simp only [Function.comp_apply]
  by_cases he : center 0 t = 0
  · rw [he,Function.update_self]
    exact ⟨hB.basis,fun _ => rfl⟩
  rw [Function.update_of_ne he]
  exact ht he

end ZilberPink.Coordinates.PuncturedLine

import ZilberPink.ACBConjugator
import ZilberPink.ACBLimit

/-!
# Polarized limiting splitting of the given Hodge numbers

Intertwine the limiting projections with a nearby splitting,
then use the reverse intertwiner to choose splitting frames
continuous at the puncture.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Matrix Filter Set FixedPart
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r}

theorem HorizontalDisk.exists_limiting_frame (h : HorizontalDisk w a Q H) :
    ∃ B : Mat r, Polarized w a Q B ∧ Tendsto (fun z => parts a (H z)) (𝓝[≠] (0 : ℂ)) (𝓝 (parts a B)) := by
  obtain ⟨P,hP,ht⟩ := h.exists_limit
  have hc : Continuous (align a P) := (continuous_align a).comp (continuous_const.prodMk continuous_id)
  have hd : (align a P P).det ≠ 0 := by rw [hP.align_self,det_one]; exact one_ne_zero
  obtain ⟨z,hz,hdet⟩ := (h.and (ht.eventually (hc.matrix_det.continuousAt.eventually_ne hd))).exists
  let B := align a P (parts a (H z)) * H z
  have hB : B.det ≠ 0 := by rw [show B = _ * H z from rfl,det_mul]; exact mul_ne_zero hdet hz.1.basis
  have he : parts a B = P := hP.parts_align hz.1 hdet
  rw [← he] at ht hP
  exact ⟨B,hP.polarized hB hz.1,ht⟩

theorem HorizontalDisk.exists_continuous_splitting (h : HorizontalDisk w a Q H) :
    ∃ C : ℂ → Mat r, ContinuousAt C 0 ∧ (∀ᶠ z in 𝓝 0, Polarized w a Q (C z)) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), HorizontalAt w a Q C z ∧ parts a (C z) = parts a (H z) := by
  obtain ⟨B,hB,ht⟩ := h.exists_limiting_frame
  let T := fun P => align a P (parts a B)
  have hT : Continuous T := (continuous_align a).comp (continuous_id.prodMk continuous_const)
  have h₀ : T (parts a B) = 1 := (splits_parts hB).align_self
  have hd : (T (parts a B)).det ≠ 0 := by simp [h₀]
  let C := fun z : ℂ => if z = 0 then B else T (parts a (H z)) * B
  have hc : C 0 = B := if_pos rfl
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), C z = T (parts a (H z)) * B :=
    eventually_mem_nhdsWithin.mono fun _ hz => if_neg hz
  have hv : Tendsto C (𝓝[≠] (0 : ℂ)) (𝓝 B) := by
    have hh := ((hT.tendsto (parts a B)).comp ht).mul (tendsto_const_nhds (x := B))
    rw [h₀,one_mul] at hh
    exact hh.congr' (he.mono fun _ hz => hz.symm)
  have hcont : ContinuousAt C 0 := by
    intro U hU
    change ∀ᶠ z in 𝓝 (0 : ℂ), C z ∈ U
    have hu : B ∈ U := hc ▸ mem_of_mem_nhds hU
    filter_upwards [eventually_nhdsWithin_iff.mp (hv.eventually (hc ▸ hU))] with z hz
    by_cases hn : z = 0
    · simpa [hn,hc] using hu
    exact hz hn
  have hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Polarized w a Q (C z) ∧ parts a (C z) = parts a (H z) := by
    filter_upwards [he,h,ht.eventually (hT.matrix_det.continuousAt.eventually_ne hd)] with z he hz hdet
    have hd : (C z).det ≠ 0 := by rw [he,det_mul]; exact mul_ne_zero hdet hB.basis
    have heq : parts a (C z) = parts a (H z) := by
      rw [he]
      exact (splits_parts hz.1).parts_align hB hdet
    exact ⟨(heq.symm ▸ splits_parts hz.1).polarized hd hB,heq⟩
  have hpol : ∀ᶠ z in 𝓝 0, Polarized w a Q (C z) := by
    filter_upwards [eventually_nhdsWithin_iff.mp hp] with z hz
    by_cases hn : z = 0
    · rwa [hn,hc]
    exact (hz hn).1
  refine ⟨C,hcont,hpol,?_⟩
  have hevent := (eventually_nhdsWithin_iff.mp (hp.and h)).eventually_nhds
  filter_upwards [hevent.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z he hn
  have hs := (eventually_ne_nhds hn).mp he
  obtain ⟨⟨hc,heq⟩,_,F,hF⟩ := hs.self_of_nhds
  refine ⟨⟨hc,F,hF.analytic,?_,hF.horizontal⟩,heq⟩
  filter_upwards [(tendsto_center z).eventually hs,hF.flags] with t ht hh
  exact ⟨hh.1,fun p => (hh.2 p).trans (steps_eq_of_parts ht.2.1.basis ht.1.1.basis ht.1.2.symm p)⟩

end ZilberPink.Coordinates.PuncturedLine

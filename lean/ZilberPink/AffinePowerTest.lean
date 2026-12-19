import ZilberPink.AffinePowerFlag
import ZilberPink.ABAPower
import ZilberPink.SPDimension

/-!
# External products of period tests
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter HodgeSum
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m r s d e : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    (V : Variation M r) (W : Variation N s) (hw : W.weight = V.weight)

private def restrictVec (j : Fin d → Fin e) : Vec e →L[ℂ] Vec d where
  toFun u := u ∘ j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i => continuous_apply (j i)

private theorem segre_plot {f : Vec d → X} {g : Vec d → T} (hf : M.Plot f) (hg : N.Plot g) :
    (M.segre N).Plot (fun t => ⟨f t,g t⟩) := by
  obtain ⟨i,hi,hf⟩ := hf
  obtain ⟨j,hj,hg⟩ := hg
  refine ⟨Segre.index i j,(hi.and hj).mono fun _ h => (M.segre_nonzero_iff N).mpr h,?_⟩
  exact (Segre.analyticAt_tensor hf hg).congr (.of_forall fun t => (M.segre_chart N ⟨f t,g t⟩ i j).symm)

theorem productSum_periodTest {Y : Subvariety X} {Z : Subvariety T}
    (hV : V.periodTest (Y : Set X) d) (hW : W.periodTest (Z : Set T) e) :
    (V.productSum W hw).periodTest (M.productVariety N Y Z) (d+e) := by
  obtain ⟨i,f,A,hf,hf',ha,h₁⟩ := hV
  obtain ⟨j,g,B,hg,hg',hb,h₂⟩ := hW
  let L : Vec (d+e) →L[ℂ] Vec d := restrictVec (Fin.castAdd e)
  let R : Vec (d+e) →L[ℂ] Vec e := restrictVec (Fin.natAdd d)
  let F : Vec (d+e) → M.Product N := fun t => ⟨f (L t),g (R t)⟩
  let C := fun t => block ((B ∘ R) t) ((A ∘ L) t)
  refine ⟨⟨i,j⟩,F,C,segre_plot (hf.comp_linear L) (hg.comp_linear R),?_,
    (hb.comp_linear R).block (ha.comp_linear L),?_⟩
  · have hL : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using L.continuous.tendsto 0
    have hR : Tendsto R (𝓝 0) (𝓝 0) := by simpa only [map_zero] using R.continuous.tendsto 0
    filter_upwards [hL.eventually hf',hR.eventually hg'] with t ht hu
    exact ⟨⟨hu.1,ht.1⟩,ht.2,hu.2⟩
  intro v hv
  change v ∈ flagKernel (Fin.append W.label V.label) (fun t => block ((B ∘ R) t) ((A ∘ L) t)) at hv
  rw [flagKernel_block] at hv
  have hl := h₁ (L v) ((mem_flagKernel_comp_linear L ha.analytic v).mp hv.2)
  have hr := h₂ (R v) ((mem_flagKernel_comp_linear R hb.analytic v).mp hv.1)
  exact ext_vec hl hr

end
end ZilberPink.Coordinates.Variation

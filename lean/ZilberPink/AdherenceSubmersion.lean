import ZilberPink.AdherenceFrame

/-!
# Full differential rank fills the germ of a regular analytic locus
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

open Module

variable {d k l : ℕ} {S : Set (Vec d)} {x : Vec d} {F : Vec l → Vec d}

theorem RegularAt.image_of_rank (h : RegularAt S x k) (ha : AnalyticAt ℂ F 0)
    (hx : F 0 = x) (hm : ∀ᶠ t in 𝓝 0, F t ∈ S)
    (hr : k ≤ finrank ℂ (fderiv ℂ F 0).toLinearMap.range) : Filter.map F (𝓝 0) = 𝓝[S] x := by
  obtain ⟨ψ,q,hψ,hq,h₀,hg,hc⟩ := h
  have ht : Tendsto F (𝓝 0) (𝓝 x) := by simpa only [hx] using ha.continuousAt.tendsto
  have hqx : q x = 0 := by rw [← h₀]; exact hg.self_of_nhds.2
  let G := q ∘ F
  have hb : AnalyticAt ℂ G 0 := hq.comp_of_eq ha hx
  have hy : G 0 = 0 := by simp only [G,comp_apply,hx,hqx]
  have he : ψ ∘ G =ᶠ[𝓝 0] F := ((ht.eventually hc).and hm).mono fun _ hu => hu.1 hu.2
  have hd : fderiv ℂ F 0 = (fderiv ℂ ψ 0).comp (fderiv ℂ G 0) := by
    rw [← he.fderiv_eq,fderiv_comp 0 (hy.symm ▸ hψ.differentiableAt) hb.differentiableAt,hy]
  let A := (fderiv ℂ G 0).toLinearMap.range
  have hi : (fderiv ℂ F 0).toLinearMap.range ≤ A.map (fderiv ℂ ψ 0).toLinearMap := by
    rw [hd]
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨u,rfl⟩,rfl⟩
  have hs : A = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    rw [finrank_pi,Fintype.card_fin]
    exact hr.trans ((Submodule.finrank_mono hi).trans (Submodule.finrank_map_le _ _))
  have hG := hb.hasStrictFDerivAt.map_nhds_eq_of_surj hs
  rw [hy] at hG
  refine le_antisymm (tendsto_nhdsWithin_iff.mpr ⟨ht,hm⟩) ?_
  intro B hB
  have h' : ψ ⁻¹' B ∈ 𝓝 0 := by
    rw [← hG,mem_map]
    filter_upwards [he,(show F ⁻¹' B ∈ 𝓝 0 from hB)] with t he ht
    change (ψ ∘ G) t ∈ B
    rw [he]
    exact ht
  have hq' : Tendsto q (𝓝 x) (𝓝 0) := by simpa only [hqx] using hq.continuousAt.tendsto
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hc,hq'.eventually h'] with u hu hu' hS
  exact hu hS ▸ hu'

end
end ZilberPink.ComplexGerms

import ZilberPink.TotalFamilyVariation

/-! An analytic horizontal matrix germ induces a horizontal filtration frame on every analytic plot. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Set Filter Function Matrix Coordinates Infinitesimal PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : E → Mat r} {d : ℕ} {g : Vec d → E}

theorem horizontalFrame_of_velocity (hg : AnalyticAt ℂ g 0) (hb : AnalyticAt ℂ B (g 0))
    (hd : (B (g 0)).det ≠ 0) (hv : ∀ v, velocity B v (g 0) ∈ endFiltration a (B (g 0)) (-1))
    {C : Vec d → Mat r} (hc : ∀ᶠ t in 𝓝 0, ∀ p, step a (B (g t)) p = step a (C t) p) :
    HorizontalFrame a C (B ∘ g) := by
  have h := hb.comp hg
  have hn := (continuous_id.matrix_det.continuousAt.comp h.continuousAt).eventually_ne hd
  refine ⟨fun k j => ((LogDegree.entry k j).analyticAt _).comp h,hn.and hc,?_⟩
  intro v j
  have hu : velocity (B ∘ g) v 0 ∈ endFiltration a (B (g 0)) (-1) := by
    rw [velocity_comp hb.differentiableAt hg.differentiableAt v]
    exact hv _
  have hi := (velocity_mem_iff (B:=B ∘ g) (x:=0) hd v (-1)).mp hu
  have he : tangent (B ∘ g) v = fderiv ℂ (B ∘ g) 0 v :=
    Matrix.ext fun l m => (directional_entry h.differentiableAt v l m).symm
  apply (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr hd) _ _).mpr
  intro k hk
  change ((B (g 0))⁻¹ * tangent (B ∘ g) v) k j = 0
  rw [he]
  exact hi k j (by omega)

variable {H : BoundaryFamily.Data E r} {s : E} {z : ℂ} {F U : E × ℂ → Mat r}
  {Γ : Subgroup (RationalChange r)} {O : Set E}

theorem Atlas.horizontal_branch (T : Atlas H F w a Q Γ O) (hs : s ∈ O) (hU : Branch H U (s,z)) :
    ∀ᶠ p in 𝓝 (s,z), AnalyticAt ℂ (flat U F) p ∧ flat U F p ∈ polarizedFrames w a Q ∧
      ∀ v, velocity (flat U F) v p ∈ endFiltration a (flat U F p) (-1) := by
  filter_upwards [hU.near,(continuous_fst.tendsto (s,z)).eventually (T.opened.eventually_mem hs)] with p h hp
  rcases p with ⟨t,y⟩
  have hh := h.2.self_of_nhds
  have hf := T.fiber t hp
  exact ⟨analytic_flat h hf.regular (hf.analytic _ hh.2.1),T.polar t hp y _ hh,T.horizontal t hp y U h⟩

end
end ZilberPink.Fuchsian.TotalFamily

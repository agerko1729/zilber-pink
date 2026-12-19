import ZilberPink.ArcResolutionVector
import ZilberPink.ArcResolutionUnit

/-!
# Analyticity of the chart on the punctured source
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
variable [Nonempty X] (M : ProjectiveModel X n) {k : ℕ} {g : Vec k → Vec n} {u : Vec k}

theorem vectorPoint_source (hg : AnalyticAt ℂ g u)
    (h : ∀ᶠ y in 𝓝 u, g y ∈ M.repCone) (hn : g u ≠ 0) :
    M.AnalyticSource (M.vectorPoint ∘ g) u := by
  have he : ∃ j, g u j ≠ 0 := by by_contra! h'; exact hn (funext h')
  obtain ⟨j,hj⟩ := he
  have hz := (analyticAt_pi_iff.mp hg j).continuousAt.eventually_ne hj
  let q := fun t i => g t i / g t j
  have hq : AnalyticAt ℂ q u := analyticAt_pi_iff.mpr fun i =>
    (analyticAt_pi_iff.mp hg i).div (analyticAt_pi_iff.mp hg j) hj
  have hh := (h.and hz).mono fun _ hv => M.vectorPoint_chart hv.1 hv.2
  intro d b hb hb'
  have hv := (show Tendsto b (𝓝 0) (𝓝 u) from hb' ▸ hb.continuousAt.tendsto).eventually hh
  exact ⟨j,hv.mono (fun _ h => h.1),(hq.comp_of_eq hb hb').congr (hv.mono fun _ h => h.2.symm)⟩

end ProjectiveModel
end
end ZilberPink.Coordinates

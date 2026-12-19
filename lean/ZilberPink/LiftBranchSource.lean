import ZilberPink.LiftBranchOrder
import ZilberPink.BranchSource

/-!
# Jacobian order under a locally split change of parameters
-/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {d e r k p : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {u : DomainQuotient Γ D} {x : Vec d} {y : Vec e}
    {f : Vec d → DomainQuotient Γ D} {g : Vec e → DomainQuotient Γ D} {Z : Set (DomainQuotient Γ D)}

namespace BranchMap

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (P : BranchMap M Γ D p) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {t : E} {α : E → Vec d} {g : E → X}

theorem sourceOrder_iff_branchOrder (ha : AnalyticAt ℂ α t) (hf : BranchAnalytic f (α t))
    (he : f ∘ α =ᶠ[𝓝 t] P.val ∘ g)
    (hr : ∃ b : Vec d → E, AnalyticAt ℂ b (α t) ∧ b (α t) = t ∧ α ∘ b =ᶠ[𝓝 (α t)] id) (m : ℕ) :
    P.SourceOrder m g t ↔ BranchOrder p m f (α t) := by
  have h₀ : f (α t) = P.val (g t) := he.self_of_nhds
  constructor
  · intro h u k L hL
    obtain ⟨b,hb,hb₀,he'⟩ := hr
    let v := fun z => α t + z
    have hv : AnalyticAt ℂ v 0 := analyticAt_const.fun_add analyticAt_id
    have hv₀ : v 0 = α t := add_zero _
    have hc : AnalyticAt ℂ (b ∘ v) 0 := hb.comp_of_eq hv hv₀
    have hc₀ : (b ∘ v) 0 = t := (congrArg b hv₀).trans hb₀
    have hh := h L (h₀ ▸ hL) _ _ hc hc₀
    apply (thick_shift (L.coord ∘ f) (α t)).mp
    apply hh.congr
    have ht : Tendsto (b ∘ v) (𝓝 0) (𝓝 t) := by simpa only [hc₀] using hc.continuousAt.tendsto
    have ht' : Tendsto v (𝓝 0) (𝓝 (α t)) := by simpa only [hv₀] using hv.continuousAt.tendsto
    filter_upwards [ht.eventually he,ht'.eventually he'] with x he he'
    exact congrArg L.coord (he.symm.trans (congrArg f he'))
  intro h u k L hL e q hq hq₀
  have hx : f (α t) ∈ L.region := h₀.symm ▸ hL
  have ht : (α ∘ q) 0 = α t := congrArg α hq₀
  have hh : Thick p m (L.coord ∘ f) ((α ∘ q) 0) := ht.symm ▸ h L hx
  refine (hh.pre (ht.symm ▸ hf.2 L hx) (ha.comp_of_eq hq hq₀)).congr ?_
  have hlim : Tendsto q (𝓝 0) (𝓝 t) := by simpa only [hq₀] using hq.continuousAt.tendsto
  exact (hlim.eventually he).mono fun z hz => congrArg L.coord hz

end BranchMap
end ZilberPink.Coordinates.DomainQuotient

import ZilberPink.HodgeDomainRegular
import ZilberPink.RegularSheetDimension

/-!
# Uniqueness of the dimension of a regular flag slice
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms
open scoped Matrix.Norms.Elementwise
variable {r k d : ℕ} {S : Set (Mat r)} {y : Mat r}

private theorem rank_le_of_regular (h : RegularAt S y k) (h' : RegularAt S y d) : k ≤ d := by
  obtain ⟨ψ, q, hψ, hq, h₀, hl, hr⟩ := h
  obtain ⟨φ, p, hφ, hp, h₀', hl', hr'⟩ := h'
  let A := q ∘ φ
  let B := p ∘ ψ
  have ha : AnalyticAt ℂ A 0 := hq.comp_of_eq hφ h₀'
  have hb : AnalyticAt ℂ B 0 := hp.comp_of_eq hψ h₀
  have hb₀ : B 0 = 0 := (congrArg p (h₀.trans h₀'.symm)).trans hl'.self_of_nhds.2
  have ht : Tendsto ψ (𝓝 0) (𝓝 y) := h₀ ▸ hψ.continuousAt.tendsto
  have hw : A ∘ B =ᶠ[𝓝 0] id := by
    filter_upwards [hl, ht.eventually hr'] with t ht he
    exact (congrArg q (he ht.1)).trans ht.2
  have hD := hw.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp 0 (hb₀.symm ▸ ha.differentiableAt) hb.differentiableAt,fderiv_id] at hD
  have hi : Injective (fderiv ℂ B 0).toLinearMap := by
    intro x z he
    change ContinuousLinearMap.id ℂ (Vec k) x = ContinuousLinearMap.id ℂ (Vec k) z
    rw [← hD]
    exact congrArg (fderiv ℂ A (B 0)) he
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem matrix_dimension (h : RegularAt S y k) (h' : RegularAt S y d) : k = d :=
  (rank_le_of_regular h h').antisymm (rank_le_of_regular h' h)

end
end ZilberPink.Coordinates

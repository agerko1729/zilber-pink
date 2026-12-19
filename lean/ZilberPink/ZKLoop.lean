import ZilberPink.ZKPeriod
import ZilberPink.YPMonodromy

/-!
# Polynomial growth for a single loop of a variation
-/

namespace ZilberPink.Coordinates.Variation

open Set Energy.Hermitian

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points)
    (z : Y) (a : FundamentalGroup Y z)

theorem loopMatrices_integral :
    ∃ J : Matrix (Fin r) (Fin r) ℤ, J.map (algebraMap ℤ ℂ) = V.loopMatrices e z a := by
  obtain ⟨_, ⟨γ, rfl⟩, he⟩ := (V.loopMatrices_range e z).subset (mem_range_self a)
  exact ⟨LinearMap.toMatrix' (V.latticeTransport γ).toLinearMap, he⟩

theorem quasiUnipotent_of_growth (h : PolynomialGrowth (V.loopMatrices e z a)) :
    ∃ m : ℕ, 0 < m ∧ (V.loopMatrices e z a ^ m - 1) ^ r = 0 := by
  obtain ⟨J, hJ⟩ := V.loopMatrices_integral e z a
  exact h.quasiUnipotent ((Group.isUnit a).map (V.loopMatrices e z)) J hJ

theorem peripheral_of_growth (h : PolynomialGrowth (V.loopMatrices e z a)) :
    Nonempty (Peripheral (V.loopMatrices e z a)) := by
  obtain ⟨J, hJ⟩ := V.loopMatrices_integral e z a
  exact h.peripheral ((Group.isUnit a).map (V.loopMatrices e z)) J hJ

end ZilberPink.Coordinates.Variation

import ZilberPink.GaloisFunctionAction
import ZilberPink.GaloisFunctionStable

/-! Galois orbits of functions under pullback and descent through a surjection. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

namespace PlaneFunction

variable {P Q : Finset ℂ} {F : PlaneFunction P Q} {x : punctured P} {y : punctured Q} {K : Type}
    (he : F.map x = y) (hF : F.Algebraic)

include hF in
theorem pull_stable {χ : Completed y → K} (h : Stable χ) (hq : ∀ z ∈ Q, IsAlgebraic ℚ z)
    (hy : IsAlgebraic ℚ y.val) : Stable (χ ∘ F.completedTo he) := by
  filter_upwards [F.eventually_fixed hF,eventually_in_baseAut hq hy,h] with g hf hb hk σ hσ a
  let τ : baseAut y := ⟨σ.val,hb _ hσ⟩
  change χ (F.completedTo he (profiniteAction x σ a)) = _
  rw [F.naturalTo he σ τ rfl (hf _ hσ)]
  exact hk τ hσ _

include hF in
theorem descend_stable {χ : Completed y → K} (h : Stable (χ ∘ F.completedTo he))
    (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (hx : IsAlgebraic ℚ x.val) (hs : Surjective (F.completedTo he)) : Stable χ := by
  filter_upwards [F.eventually_fixed hF,eventually_in_baseAut hp hx,h] with g hf hb hk τ hτ a
  let σ : baseAut x := ⟨τ.val,hb _ hτ⟩
  obtain ⟨b,rfl⟩ := hs a
  rw [←F.naturalTo he σ τ rfl (hf _ hτ)]
  exact hk σ hτ _

theorem finite_index (h : IsCoveringMap F.map) (hu : (F.map ⁻¹' {y}).Finite) : (F.loopsTo he).range.FiniteIndex := by
  subst y
  rw [loopsTo_rfl]
  exact finite_index_of_finite_fiber h x hu

theorem completedTo_injective (h : IsCoveringMap F.map) (hu : (F.map ⁻¹' {y}).Finite) :
    Injective (F.completedTo he) := by
  apply Trace.completedMap_injective_of_finiteIndex _ _ (finite_index he h hu)
  subst y
  rw [loopsTo_rfl]
  exact h.injective_path_homotopic_map x x

end PlaneFunction

theorem Stable.power {P : Finset ℂ} {x : punctured P} {K : Type} {χ : Completed x → K} (h : Stable χ) (m : ℕ) :
    Stable (fun a => χ (a^m)) := by
  filter_upwards [h] with g hg σ hs a
  simpa only [map_pow] using hg σ hs (a^m)

end
end ZilberPink.RiemannCover

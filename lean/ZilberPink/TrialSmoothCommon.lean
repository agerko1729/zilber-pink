import ZilberPink.TrialSmoothMetric

/-!
# Simultaneous averaging preserves a common exterior metric
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}
open Dirichlet
variable {F Ω : Type} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H : FlatMetric X ρ)
variable {D : Set ℂ} (B : Plateau D X.base)

theorem common (L : FlatMetric X ρ) {K : Set ℂ} (hk : IsCompact K) (hK : K ⊆ interior D)
    (h : ∀ p, X.z p ∉ K → H.value p = L.value p) :
    ∀ᶠ n in atTop, ∀ p, X.z p ∉ interior D → (approx H B n).value p = (approx L B n).value p := by
  obtain ⟨r,hr,hi⟩ := hk.exists_cthickening_subset_open isOpen_interior hK
  filter_upwards [ready H B,ready L B,tends.eventually_lt_const hr] with n hh hl hn p hp
  have he := h p (fun h => hp (hK h))
  have hm : mean H n p = mean L n p := by
    by_cases hg : Good X n p
    · obtain ⟨S,hS,hp'⟩ := hg
      rw [mean_eq H S hS hp',mean_eq L S hS hp']
      apply avg_congr
      intro z hz
      apply h
      rw [S.proj z (hS (ball_subset_closedBall hz))]
      exact fun h => hp (hi (mem_cthickening_of_dist_le _ z _ _ h
        ((dist_comm _ _).le.trans ((mem_ball.mp hz).trans hn).le)))
    simp only [mean,dif_neg hg,he]
  rw [approx_value H B hh,approx_value L B hl,field,field,hm,he]

end
end ZilberPink.Energy.TrialSmooth

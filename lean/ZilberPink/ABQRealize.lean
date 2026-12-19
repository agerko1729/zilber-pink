import ZilberPink.ABQMark
import ZilberPink.ABLClosed
import ZilberPink.ABGPacket

/-!
# Realizing finite markings in a dense matrix image

Density here is for the dyadic topology. An element
of the original group can match any prescribed finite
marking in its compact closure. Comparison of arithmetic
measurements is a separate condition.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open Set Filter RationalLocus
open scoped Topology

private theorem near_residue (m : ℕ) (x : R) :
    ∀ᶠ y in 𝓝 x, PadicInt.toZModPow m y = PadicInt.toZModPow m x := by
  filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ) < 2^(-(m:ℤ)) by positivity)] with y hy
  rw [digit_eq,← Ideal.mem_span_singleton]
  apply (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp
  exact (show ‖y-x‖ < (2:ℝ)^(-(m:ℤ)) by simpa only [Metric.mem_ball,dist_eq_norm] using hy).le

theorem near_digits {r : ℕ} (m : ℕ) (T : Square R r) :
    ∀ᶠ B in 𝓝 T, B.map (PadicInt.toZModPow m) = T.map (PadicInt.toZModPow m) := by
  have h (i j : Fin r) : Continuous (fun B : Square R r => B i j) := (continuous_apply _).comp (continuous_apply _)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    ((h i j).tendsto T).eventually (near_residue m (T i j))))] with B hB
  exact Matrix.ext hB

variable {Γ : Type} [Group Γ] {r : ℕ} (τ : Γ →* Square R r) {d : ℕ}

theorem realize_mark (S : (action τ d).Translates) (m : ℕ) (g : Γ) {D : Set Γ}
    (hg : τ g ∈ closure (τ '' D)) : ∃ h ∈ D, S.mark m h = S.mark m g := by
  obtain ⟨s,_,_,_,hs,_⟩ := (action τ d).exists_index (separates τ d)
  obtain ⟨_,he,j,hj,rfl⟩ := mem_closure_iff_nhds.mp hg _ (near_digits (s+m) (τ g))
  exact ⟨j,hj,same_mark τ d S hs he⟩

def inClosure (g : Γ) : closedGroup τ := ⟨τ.toHomUnits g,subset_closure (mem_range_self g)⟩

theorem closedGroup_mark (S : (action (closedMatrices τ) d).Translates) (m : ℕ) (g : closedGroup τ) :
    ∃ h : Γ, S.mark m (inClosure τ h) = S.mark m g := by
  have hg : closedMatrices τ g ∈ closure (closedMatrices τ '' range (inClosure τ)) := by
    rw [← range_comp,show closedMatrices τ ∘ inClosure τ = τ from rfl,← range_closedMatrices]
    exact mem_range_self g
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := realize_mark (closedMatrices τ) S m g hg
  exact ⟨j,hj⟩

theorem packets_of_dense (S : (action τ d).Translates) {a c : ℕ} {j : Fin a → ℕ}
    {M : (action τ d).WireMeasurements c j} {m : ℕ} {D : Set Γ}
    (hd : ∀ i, τ (S.g i) ∈ closure (τ '' D)) (hw : ∀ k, j k ≤ m)
    (ha : ∀ i k, (action τ d).wireRow c (j k) (S.g i) ∈ M.admissible k)
    (hc : ∀ i g, g ∈ D → S.mark m g = S.mark m (S.g i) →
      ∀ k, M.push k (((action τ d).wireRow c (j k) 1).comp ((action τ d).wireAct c (j k) g)) ≤ M.evaluation i k) :
    S.Packets M m := by
  refine ⟨hw,ha,fun i => ?_⟩
  obtain ⟨g,hg,he⟩ := realize_mark τ S m _ (hd i)
  exact ⟨g,he,hc i g hg he⟩

end MatrixRows

end
end ZilberPink.DyadicOrbit

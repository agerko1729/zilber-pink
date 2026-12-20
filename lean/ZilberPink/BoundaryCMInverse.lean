import ZilberPink.BoundaryCMGrowth
import ZilberPink.SchneiderConclusion

/-!
# Reciprocal distances to fixed algebraic values on CM tuples
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

theorem inverse_bound {c : ℂ} (hc : IsAlgebraic ℚ c) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ y ∈ exceptional, discIndex y ≤ n → jInvariant y ≠ c →
      ‖(jInvariant y - c)⁻¹‖^d ≤ ‖modulus n‖ := by
  obtain ⟨B,h⟩ := Schneider.ellipticEstimate.nonCMSeparation.avoids hc d 1
  obtain ⟨a,ha⟩ := ((finite_discIndex B).image fun y => ‖(jInvariant y - c)⁻¹‖^d).bddAbove
  filter_upwards [h,large a] with n hn hb y hy hny he
  rcases le_or_gt (discIndex y) B with hl|hl
  · exact (ha ⟨y,⟨hy,hl⟩,rfl⟩).trans hb.le
  rw [norm_inv,inv_pow,←one_div]
  exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _)).mpr (hn y hy hl hny).le

variable {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (σ : ℕ → ℂ ≃+* ℂ)

include hm in
theorem Small.conjugate {c : ℂ} (hc : IsAlgebraic ℚ c) : Small m (fun n => σ n c) := by
  obtain ⟨a,ha⟩ := ((finite_conjugates hc).image norm).bddAbove
  exact Small.bounded hm (fun n => ha ⟨_,⟨σ n,rfl⟩,rfl⟩)

include hm in
theorem Small.inverse {c : ℂ} (hc : IsAlgebraic ℚ c) {x : ℕ → ℂ}
    (hx : ∀ n, x n ∈ exceptional) (hi : ∀ n, discIndex (x n) ≤ m n)
    (hn : ∀ n, jInvariant (x n) ≠ c) :
    Small m (fun n => σ n ((jInvariant (x n) - c)⁻¹)) := by
  intro d
  let T := range (fun τ : ℂ ≃+* ℂ => τ c)
  letI : Finite T := (finite_conjugates hc).to_subtype
  have ht (b : T) : IsAlgebraic ℚ b.val := by
    obtain ⟨τ,he⟩ := b.property
    rw [←he]
    exact (hc.isIntegral.map τ.toRingHom.toRatAlgHom).isAlgebraic
  filter_upwards [hm.eventually (eventually_all.mpr (fun b : T => inverse_bound (ht b) d))] with n h
  rw [map_inv₀,map_sub,map_jInvariant]
  exact h ⟨_,⟨σ n,rfl⟩⟩ _ (exceptional_stable (hx n) (σ n))
    ((discIndex_stable (hx n) (σ n)).le.trans (hi n)) (by
      change jInvariant (σ n (x n)) ≠ σ n c
      rw [←map_jInvariant]
      exact (σ n).injective.ne (hn n))

end
end ZilberPink.Legendre.RealCM.Boundary

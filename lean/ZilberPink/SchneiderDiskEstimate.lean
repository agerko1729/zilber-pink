import ZilberPink.SchneiderDenominator
import ZilberPink.SchneiderUniformPole

/-! Uniform estimates for the numerator and denominator on a growing disk. -/

namespace ZilberPink.Schneider

open Filter RatioLog
open scoped Topology
noncomputable section

theorem bound_products (B : ℝ) (c : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ k : ℕ,
    B * n ≤ b k ∧ k * (1+2*(c*n^2)) ≤ n^4 := by
  obtain ⟨d,hd⟩ := exists_nat_ge B
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (d*(1+2*c))] with n hn hN
  refine ⟨d*n,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans ?_
    unfold b
    exact_mod_cast (Nat.lt_two_pow_self (n := d*n)).le
  calc
    _ ≤ (d*n) * (n^2+2*(c*n^2)) := by gcongr; exact one_le_pow₀ hn
    _ = d*(1+2*c)*n^3 := by ring
    _ ≤ n*n^3 := Nat.mul_le_mul_right _ hN
    _ = n^4 := by ring

namespace Scaled

variable (D : Scaled) {s : Finset ℂ} {t : ℂ} {k : ℕ}

theorem numerator_le (hs : ∀ a ∈ s, ‖t-a‖ ≤ b k) (hw : ‖D.w^2‖ ≤ b k)
    (ht : ‖D.xFn t‖ ≤ b k ∨ ∃ a ∈ s, a ∈ D.L.lattice ∧ ‖D.pole a t‖ ≤ b k) :
    ‖D.numerator s t‖ ≤ b (k*(1+2*s.card)) := by
  have hk (y : ℂ) (hy : ‖y‖ ≤ b k) (v : Finset ℂ) (hv : v ⊆ s) :
      ‖y * denominator v t‖ ≤ b (k*(1+2*s.card)) := by
    rw [norm_mul,mul_add,mul_one,b_add]
    refine mul_le_mul hy ?_ (norm_nonneg _) (b_pos k).le
    exact (denominator_le (s := v) (fun a ha => hs a (hv ha))).trans
      (b_mono (by gcongr))
  by_cases hh : t ∈ s
  · rw [numerator,if_pos hh]
    exact hk _ hw _ (Finset.erase_subset _ _)
  rcases ht with ht | ⟨a,ha,hl,hp⟩
  · rw [numerator,if_neg hh]
    exact hk _ ht _ (Finset.Subset.refl _)
  rw [D.numerator_pole ha hl (fun h => hh (Finset.mem_of_mem_erase h))]
  exact hk _ hp _ (Finset.erase_subset _ _)

theorem exists_center_gap {u : ℂ} (hu : u ∉ D.L.lattice) (β : ℂ) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ a ∈ D.L.lattice, δ ≤ ‖u+β*z-a‖ := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (D.L.isClosed_lattice.isOpen_compl.mem_nhds hu)
  have ht : ∀ᶠ z : ℂ in 𝓝 0, ‖β*z‖ < r/2 :=
    (continuousAt_const.mul continuousAt_id).norm.eventually_lt continuousAt_const (by simpa using half_pos hr)
  obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨s/2,r/2,half_pos hs,half_pos hr,fun z hz a ha => ?_⟩
  have h₁ : r ≤ ‖u-a‖ := by
    apply le_of_not_gt
    intro hn
    exact he (show a ∈ Metric.ball u r by rw [Metric.mem_ball,dist_comm,dist_eq_norm];exact hn) ha
  have h₂ : ‖β*z‖ < r/2 := h (by rw [Metric.mem_ball,dist_zero_right];exact hz.trans_lt (half_lt_self hs))
  have hf := norm_sub_le (u+β*z-a) (β*z)
  rw [show u+β*z-a-β*z = u-a by ring] at hf
  linarith

end Scaled

namespace Curve

variable (D : Curve) {s : Finset ℂ} {t : ℂ} {k : ℕ}

theorem numerator_le (hs : ∀ a ∈ s, ‖t-a‖ ≤ b k) (hw : ‖D.w^2‖ ≤ b k)
    (ht : ‖D.xFn t‖ ≤ b k ∨ ∃ a ∈ s, a ∈ D.L.lattice ∧ ‖D.pole a t‖ ≤ b k) :
    ‖D.numerator s t‖ ≤ b (k*(1+2*s.card)) :=
  D.scaled.numerator_le hs hw ht

theorem exists_center_gap {u : ℂ} (hu : u ∉ D.L.lattice) (β : ℂ) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ a ∈ D.L.lattice, δ ≤ ‖u+β*z-a‖ :=
  D.scaled.exists_center_gap hu β

end Curve
end
end ZilberPink.Schneider

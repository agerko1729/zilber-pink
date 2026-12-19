import ZilberPink.YHChain

/-!
# Short traces from equivariant metrics of nearly minimal energy

One common starting chart suffices for all generators.
Inverse letters use the same chains. There is no
pointwise bound on the energy density.
-/

namespace ZilberPink.Energy.Hermitian

open Set Matrix

variable {F : Type*} [Group F] {r : ℕ} {ρ : F →* Mat r} {N E : ℝ} {S : Set F}

def alphabet (S : Set F) : Set F := S ∪ Inv.inv '' S

def Controlled (ρ : F →* Mat r) (S : Set F) (N E : ℝ) : Prop :=
  ∃ P : Chart r, ∀ a ∈ S, ∃ n : ℕ, n ≤ N ∧ Nonempty (Chain P (ρ a) E n)

theorem Controlled.traces (h : Controlled ρ S N E) (hn : 0 ≤ N) (w : List F)
    (hw : ∀ a ∈ w, a ∈ alphabet S) :
    Real.log (1 + ‖(ρ w.prod).trace‖) ≤ Real.log (1 + r) + w.length * (256 * N * Real.sqrt E) := by
  obtain ⟨P, hp⟩ := h
  have hd (n : ℕ) (h : (n : ℝ) ≤ N) : 256 * n * Real.sqrt E ≤ 256 * N * Real.sqrt E :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (Real.sqrt_nonneg _)
  have hletter (a : F) (ha : a ∈ alphabet S) : Growth P.mean (ρ a) (256 * N * Real.sqrt E) := by
    rcases ha with ha | ⟨b, hb, rfl⟩
    · obtain ⟨n, h, ⟨c⟩⟩ := hp a ha
      exact c.growth.mono (hd n h)
    obtain ⟨n, h, ⟨c⟩⟩ := hp b hb
    have he : ρ b * ρ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact (c.growth_inverse he).mono (hd n h)
  exact (Growth.word ρ w fun a ha => hletter a (hw a ha)).log_trace P.homogeneous (by positivity)

theorem short_traces (h : ∀ e > E, Controlled ρ S N e) (hn : 0 ≤ N) (w : List F)
    (hw : ∀ a ∈ w, a ∈ alphabet S) :
    Real.log (1 + ‖(ρ w.prod).trace‖) ≤ Real.log (1 + r) + w.length * (256 * N * Real.sqrt E) := by
  let f := fun e => Real.log (1 + r) + w.length * (256 * N * Real.sqrt e)
  have hc : Continuous f := by unfold f; fun_prop
  have hs : Ioi E ⊆ {e | Real.log (1 + ‖(ρ w.prod).trace‖) ≤ f e} :=
    fun e he => (h e he).traces hn w hw
  exact closure_minimal hs (isClosed_le continuous_const hc) (show E ∈ closure (Ioi E) by simp)

end ZilberPink.Energy.Hermitian

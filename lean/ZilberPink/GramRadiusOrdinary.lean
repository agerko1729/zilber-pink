import ZilberPink.GramVolumeBound

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open GramVolume GramLeak FrameTaylor
open scoped Matrix.Norms.L2Operator

/-- Control of the ordinary operator norm suffices for the
ordinary-volume hypothesis in the varying-cover limit. -/
theorem ordinary_limit {α : Type} (f : Filter α) (r d : α → ℕ) (a L : α → ℝ)
    (U : ∀ i, Matrix (Modes (Fin (r i)) (d i) ⊕ Modes (Fin (r i)) (d i))
      (Modes (Fin (r i)) (d i) ⊕ Modes (Fin (r i)) (d i)) ℂ)
    (hs : ∀ᶠ i in f, 0 ≤ a i ∧ 0 < r i ∧ 0 < d i ∧ 0 ≤ L i ∧ ‖U i‖ ≤ Real.exp (L i))
    (ha : Tendsto a f (𝓝 0)) (hl : Tendsto (fun i => a i*L i) f (𝓝 0)) :
    Tendsto (fun i => a i*logVol (U i)/(2*(d i:ℝ)*r i)) f (𝓝 0) := by
  have hv := hl.add (ha.mul_const (Real.log 2/2))
  rw [zero_mul,add_zero] at hv
  refine squeeze_zero' (hs.mono fun i hi => div_nonneg (mul_nonneg hi.1 (logVol_nonneg ..)) (by positivity)) ?_ hv
  filter_upwards [hs] with i hi
  obtain ⟨ha,hr,hd,hL,hU⟩ := hi
  have hn : 0 < 2*(d i:ℝ)*r i := by positivity
  have he := ordinary_bound _ hL hU
  simp only [Modes,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul] at he
  apply (div_le_iff₀ hn).mpr
  refine (mul_le_mul_of_nonneg_left he ha).trans_eq ?_
  ring

end
end ZilberPink.GramRadius

import ZilberPink.LeviMinimum

/-!
# Moving a maximum off a closed exceptional locus

For a nonnegative continuous energy with an isolated zero, choose
a test point closer in energy to zero than any boundary point.
A continuous barrier positive there suffices. Exponential damping
then forces an interior maximum at positive barrier value.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {T : Type} [TopologicalSpace T] {S K W : Set T} {x : T} {f : T → ℝ}

/-- A strictly positive energy gap off the interior neighborhood. -/
theorem exists_energy_gap (hK : IsCompact K) (ho : IsOpen W) (hw : x ∈ W)
    (hf : ContinuousOn f K) (hp : ∀ y ∈ K, y ≠ x → 0 < f y) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, y ∉ W → c ≤ f y := by
  by_cases hn : (K ∩ Wᶜ).Nonempty
  · obtain ⟨y, hy, hm⟩ := (hK.inter_right ho.isClosed_compl).exists_isMinOn hn
      (hf.mono inter_subset_left)
    exact ⟨f y, hp y hy.1 fun he => hy.2 (he.symm ▸ hw), fun _ h h' => hm ⟨h, h'⟩⟩
  · exact ⟨1, zero_lt_one, fun y hy hy' => (hn ⟨y, hy, hy'⟩).elim⟩

/-- Maximize the barrier times a damped exponential. The barrier
can vanish at the original center of the isolated fiber. -/
theorem exists_damped_max {c : ℝ} {b : T → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hb : ContinuousOn b K)
    (hc : ∀ y ∈ K, y ∉ W → c ≤ f y) (hx : x ∈ K) (hsmall : f x < c) (hx' : 0 < b x) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ y ∈ K, y ∈ W ∧ 0 < b y ∧
      IsMaxOn (fun t => b t * Real.exp (-ε * f t)) K y := by
  obtain ⟨v, _, hB⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb
  have hp : 0 < b v := lt_of_lt_of_le hx' (hB hx)
  let ε := (b v / b x) / (c - f x)
  have he : 0 < ε := div_pos (div_pos hp hx') (sub_pos.mpr hsmall)
  have hlarge : b v < b x * Real.exp (ε * (c - f x)) := by
    rw [show ε * (c - f x) = b v / b x from div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hsmall)), mul_comm]
    apply (div_lt_iff₀ hx').mp
    linarith only [Real.add_one_le_exp (b v / b x)]
  let g := fun t => b t * Real.exp (-ε * f t)
  have hg : ContinuousOn g K := hb.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf))
  obtain ⟨y, hy, hm⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hg
  have hy' : 0 < g y := lt_of_lt_of_le (mul_pos hx' (Real.exp_pos _)) (hm hx)
  have hby : 0 < b y := (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp hy'
  refine ⟨ε, he, y, hy, ?_, hby, hm⟩
  by_contra hn
  have hl : -ε * f y ≤ -ε * c := mul_le_mul_of_nonpos_left (hc y hy hn) (neg_nonpos.mpr he.le)
  have hle : g y ≤ b v * Real.exp (-ε * c) :=
    mul_le_mul (hB hy) (Real.exp_le_exp.mpr hl) (Real.exp_pos _).le hp.le
  have hh := mul_lt_mul_of_pos_right hlarge (Real.exp_pos (-ε * c))
  rw [mul_assoc, ← Real.exp_add, show ε * (c - f x) + -ε * c = -ε * f x by ring] at hh
  exact (not_lt_of_ge ((hm hx).trans hle)) hh

end ZilberPink.Coordinates

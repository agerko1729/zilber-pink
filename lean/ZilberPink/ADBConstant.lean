import ZilberPink.ADBLattice

/-!
# Stabilization of integral matrix entries along an ultrafilter
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Ultrafilter α} {X : α → Mat r}

theorem discrete_limit {a : ℂ} (ha : a ≠ 0) {f : α → ℂ}
    (hi : ∀ᶠ x in (l : Filter α), ∃ n : ℤ, (n:ℂ) = a*f x)
    {C : ℝ} (hC : ∀ᶠ x in (l : Filter α), ‖f x‖ ≤ C) :
    ∃ b, ∀ᶠ x in (l : Filter α), f x = b := by
  obtain ⟨N,hN⟩ := exists_int_gt (‖a‖*C)
  letI := (finite_Icc (-N) N).to_subtype
  have he : ∀ᶠ x in (l : Filter α), ∃ n : Icc (-N) N, (n.val:ℂ) = a*f x := by
    filter_upwards [hi,hC] with x hx ht
    obtain ⟨n,hn⟩ := hx
    have hd : |(n:ℝ)| ≤ N := by
      rw [← Complex.norm_intCast,hn,norm_mul]
      exact (mul_le_mul_of_nonneg_left ht (norm_nonneg a)).trans hN.le
    have hh : -N ≤ n ∧ n ≤ N := by exact_mod_cast abs_le.mp hd
    exact ⟨⟨n,hh⟩,hn⟩
  obtain ⟨n,hn⟩ := Ultrafilter.eventually_exists_iff.mp he
  obtain ⟨x,hx⟩ := hn.exists
  exact ⟨f x,hn.mono fun _ h => mul_left_cancel₀ ha (h.symm.trans hx)⟩

variable {a' : ℂ} (ha : a' ≠ 0) (hi : ∀ᶠ x in (l : Filter α), FixedSpan.Integral (a' • X x))
include ha hi

theorem constant_entry (s : E.Idx F) {C : ℝ} (hC : ∀ᶠ x in (l : Filter α), ‖E.entry F s (X x)‖ ≤ C) :
    ∃ b, ∀ᶠ x in (l : Filter α), E.entry F s (X x) = b := by
  obtain ⟨c,hc,he⟩ := E.entry_denominator F s
  refine discrete_limit (mul_ne_zero hc ha) ?_ hC
  filter_upwards [hi] with x hx
  simpa only [map_smul,smul_eq_mul,mul_assoc] using he _ hx

theorem constant_of_tendsto (s : E.Idx F) {b : ℂ} (h : Tendsto (fun x => E.entry F s (X x)) (l : Filter α) (𝓝 b)) :
    ∀ᶠ x in (l : Filter α), E.entry F s (X x) = b := by
  have hh := h.norm.eventually (eventually_le_nhds (lt_add_one ‖b‖))
  obtain ⟨c,hc⟩ := E.constant_entry F ha hi s hh
  have he : c = b := tendsto_nhds_unique tendsto_const_nhds (h.congr' hc)
  rwa [he] at hc

omit ha hi in
theorem select_constant (k : ℤ)
    (hs : ∀ s : E.Idx F, k < E.degree F s → ∃ b, ∀ᶠ x in (l : Filter α), E.entry F s (X x) = b) :
    ∀ᶠ y in (l : Filter α), ∀ᶠ x in (l : Filter α), X x - X y ∈ E.weight F k := by
  classical
  choose b hb using fun s : {s : E.Idx F // k < E.degree F s} => hs s s.property
  have hh := eventually_all.mpr hb
  filter_upwards [hh] with y hy
  filter_upwards [hh] with x hx
  apply (E.weight_iff F _ _).mpr
  intro s hs
  rw [map_sub,hx ⟨s,hs⟩,hy ⟨s,hs⟩,sub_self]

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd

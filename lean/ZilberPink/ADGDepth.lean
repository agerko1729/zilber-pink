import ZilberPink.ADGAligned

/-!
# Induction through the finite range of weights
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Ultrafilter α} {X : α → Mat r}

variable {E F} {z t : α → ℂ} (h : E.Tests F l X z t)
    {b : ℂ} {c : ℝ} (hs : Tendsto (fun i => t i-(c:ℂ)*z i) (l:Filter α) (𝓝 b))
    (hz : Tendsto (fun i => (z i).im) (l:Filter α) atTop)
    {k : ℤ} (hk : k ≤ -2)
    {T : Mat r} (hT : bar T = T) (hy : ∀ᶠ x in (l:Filter α), X x-T ∈ E.weight F k)
    (hd : E.diff F T 1 c ∈ E.weight F k)

include h hs hz hk hT hy hd in
theorem Tests.improve :
    ∃ A : Mat r, bar A = A ∧ (∀ᶠ i in (l:Filter α), X i-A ∈ E.weight F (k-1)) ∧
      E.diff F A 1 c ∈ E.weight F (k-1) := by
  have he (s : E.Idx F) (hk' : k-1 < E.degree F s) :=
    h.aligned_entry hs hz hk hT hy hd s (by omega)
  have hD := (E.weight_iff F (k-1) _).mpr (fun s hs => (he s hs).1)
  have hA := E.select_constant F (k-1) fun s hs => (he s hs).2
  obtain ⟨i,⟨hi,hR⟩,hw⟩ := ((hA.and h.real).and hy).exists
  refine ⟨X i,hR,hi,?_⟩
  have hv := E.mono F (show k-2 ≤ k-1 by omega) (E.diff_weight F hw 1 c)
  rw [E.diff_sub] at hv
  simpa only [sub_add_cancel] using (E.weight F _).add_mem hv hD

include h hs hz in
theorem Tests.rigid (hw : ∀ᶠ x in (l:Filter α), X x ∈ E.weight F 0)
    (hb : ∀ s : E.Idx F, E.degree F s = 0 → ∃ C : ℝ, ∀ᶠ x in (l:Filter α), ‖E.entry F s (X x)‖ ≤ C) :
    ∃ A : Mat r, A*E.N = (c:ℂ) • (F.N*A) ∧ ∀ᶠ i in (l:Filter α), X i = A := by
  have H (d : ℕ) : ∃ A : Mat r, bar A = A ∧ (∀ᶠ i in (l:Filter α), X i-A ∈ E.weight F (-2-d)) ∧
      E.diff F A 1 c ∈ E.weight F (-2-d) := by
    induction d with
    | zero =>
      obtain ⟨i,⟨hi,hR⟩,ht⟩ := (((h.coarse hw hb).and h.real).and hw).exists
      simp only [Nat.cast_zero,sub_zero]
      exact ⟨X i,hR,hi,E.diff_weight F ht 1 c⟩
    | succ d ih =>
      rw [show -2-(↑(d+1):ℤ) = -2-d-1 by omega]
      obtain ⟨A,hA,hX,hD⟩ := ih
      exact h.improve hs hz (by omega) hA hX hD
  obtain ⟨d,hd⟩ := E.exists_depth F
  have he : E.weight F (-2-d) = ⊥ := bot_unique (hd ▸ E.mono F (show -2-(d:ℤ) ≤ -(d:ℤ)-1 by omega))
  obtain ⟨A,_,hA,hD⟩ := H d
  simp only [he,Submodule.mem_bot,sub_eq_zero,diff,one_smul] at hA hD
  exact ⟨A,hD,hA⟩

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd

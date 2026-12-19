import ZilberPink.ADGShift
import ZilberPink.ADGSlope

/-!
# Recovering the first unaligned weight of the two monodromy logarithms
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

include h hs hk hT hy hd in
theorem Tests.aligned_limit (s : E.Idx F) (hdeg : k ≤ E.degree F s) :
    ∃ u, Tendsto (fun i => E.entry F s (X i - T + z i • E.diff F T 1 c)) (l:Filter α) (𝓝 u) := by
  let D := E.diff F T 1 c
  have hR : bar D = D := by simp [D,E.bar_diff F hT]
  have hP : Tendsto (fun i => phase F.N (-(t i-(c:ℂ)*z i)) * T) (l:Filter α) (𝓝 (phase F.N (-b) * T)) :=
    ((show Continuous (fun Y : Mat r => Y*T) from continuous_id.matrix_mul continuous_const).tendsto _).comp
      ((phase_analytic F.nilp _).continuousAt.tendsto.comp hs.neg)
  obtain ⟨hW,hf⟩ := h.expand_limit hy hP (fun i => E.shifted_first F hd (z i) (t i))
    (fun i => (E.weight F k).smul_mem (z i) hd)
  let U := E.filt F (-1) ⊔ E.weight F (k-1)
  have hu : D ∈ U := E.shifted_diff F _ hW hd
  let Y := fun i => X i - T + z i • D
  have hw : ∀ᶠ i in (l:Filter α), Y i ∈ E.weight F k :=
    hy.mono fun i hi => (E.weight F k).add_mem hi ((E.weight F k).smul_mem _ hd)
  have hc : ∀ᶠ i in (l:Filter α), Y i - bar (Y i) ∈ U := by
    filter_upwards [h.real] with i hi
    simp only [Y,map_add,map_sub,hi,hT,bar_smul,hR,add_sub_add_left_eq_sub]
    exact U.sub_mem (U.smul_mem _ hu) (U.smul_mem _ hu)
  exact E.recover_sum F hk hw hf hc s hdeg

include h hs hz hk hT hy hd in
theorem Tests.aligned_entry (s : E.Idx F) (hdeg : k ≤ E.degree F s) :
    E.entry F s (E.diff F T 1 c) = 0 ∧ ∃ u, ∀ᶠ i in (l:Filter α), E.entry F s (X i) = u := by
  let D := E.diff F T 1 c
  have hR : bar D = D := by simp [D,E.bar_diff F hT]
  obtain ⟨u,hu⟩ := h.aligned_limit hs hk hT hy hd s hdeg
  have he : Tendsto (fun i => (z i).im * (E.entry F s D).re) (l:Filter α) (𝓝 u.im) := by
    refine ((Complex.continuous_im.tendsto u).comp hu).congr' ?_
    filter_upwards [h.real] with i hi
    change (E.entry F s (X i-T+z i • D)).im = _
    simp [E.entry_im F hi,E.entry_im F hT,E.entry_im F hR,Complex.mul_im]
  have hv : Tendsto (fun _ : α => (E.entry F s D).re) (l:Filter α) (𝓝 0) := by
    have hv' := he.mul (tendsto_inv_atTop_zero.comp hz)
    rw [mul_zero] at hv'
    refine hv'.congr' ?_
    filter_upwards [hz.eventually (eventually_gt_atTop 0)] with i hi
    change (z i).im * (E.entry F s D).re * (z i).im⁻¹ = _
    field_simp
  have h0 : E.entry F s (E.diff F T 1 c) = 0 :=
    Complex.ext (tendsto_nhds_unique tendsto_const_nhds hv) (E.entry_im F hR s)
  have hf := hu.add_const (E.entry F s T)
  simp only [map_add,map_sub,map_smul,h0,smul_zero,add_zero,sub_add_cancel] at hf
  exact ⟨h0,_,E.constant_of_tendsto F one_ne_zero h.int s hf⟩

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd

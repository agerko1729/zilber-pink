import ZilberPink.JointDiskGrowth
import ZilberPink.CollisionFlag

/-! # Bounded integral classes at a smooth boundary divisor -/

namespace ZilberPink.Coordinates.WeightEstimate.Pencils

open HodgeMinors Matrix NormedSpace Filter WeightDescent
open scoped Topology Matrix.Norms.Elementwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : E → ℂ → Mat r} {N : Mat r}

theorem exists_unwinds (h : Pencils w a Q H N) (hj : Joint a H) :
    ∃ F, Unwinds a H N F := by
  obtain ⟨F,hF,hd,he⟩ := (h.endData hj).extension
  have ht : ∀ᶠ x in 𝓝 (0:ℂ × E), ‖x.1‖ < 1 := continuousAt_fst.norm.eventually_lt continuousAt_const (by simp)
  refine ⟨F,hF,hd,?_⟩
  filter_upwards [ht,he,continuousAt_snd.eventually h.shift] with x ht he hh z hz j
  have hn : x.1 ≠ 0 := hz ▸ Complex.exp_ne_zero _
  have hs := (hh.agree (upper_of_exp (by rwa [hz])) (hz.trans (exp_turn_logCoord hn).symm)).1
  have ht := (he hn).2 j
  change step a (F x) j = step a (phase N (-logCoord x.1) * H x.2 (logCoord x.1)) j at ht
  rw [← hs] at ht
  calc
    _ = (phase N z).mulVec '' step a (F x) j := columnSpace_mul ..
    _ = (phase N z).mulVec '' step a (phase N (-z) * H x.2 z) j := by rw [ht]
    _ = step a (phase N z * (phase N (-z) * H x.2 z)) j := (columnSpace_mul ..).symm
    _ = _ := by rw [← mul_assoc,← phase_add,add_neg_cancel,phase,zero_smul,exp_zero,one_mul]

theorem finite_near (h : Pencils w a Q H N) (hj : Joint a H) (hw : w = 2*p) :
    ∃ F, Unwinds a H N F ∧ ∀ K : ℝ, ∃ S : Finset (Vec r), ∀ᶠ x in 𝓝 (0:ℂ × E), x.1 ≠ 0 →
      ∀ v, Integral v → v ∈ step a (disk H x) p → (pairing Q v v).re ≤ K →
        v ∈ S ∧ N.mulVec v = 0 ∧ v ∈ step a (F 0) p := by
  obtain ⟨F,hF⟩ := h.exists_unwinds hj
  refine ⟨F,hF,fun K => ?_⟩
  let l : Filter (ℂ × E) := 𝓝[{x : ℂ × E | x.1 ≠ 0}] 0
  have ht : Tendsto Prod.fst l (𝓝 (0:ℂ)) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
  have hy : Tendsto Prod.snd l (𝓝 (0:E)) := continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds
  have hz : ∀ᶠ x in l, Complex.exp (turn * logCoord x.1) = x.1 := by
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact exp_turn_logCoord hx
  have hb : ∀ᶠ x in l, |(logCoord x.1).re| ≤ 1 := Eventually.of_forall fun x => logCoord_re x.1
  obtain ⟨S,hS⟩ := h.finite_classes hF hw K 1 (l := l) (t := Prod.fst) (y := Prod.snd)
    (z := fun x => logCoord x.1) ht hy hz hb
  refine ⟨S,?_⟩
  unfold disk
  unfold l at hS
  rw [eventually_nhdsWithin_iff] at hS
  exact hS

end ZilberPink.Coordinates.WeightEstimate.Pencils

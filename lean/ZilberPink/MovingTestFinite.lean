import ZilberPink.MovingTestDescent

/-!
# Uniform finiteness for relative test errors

There is a fixed positive relative tolerance for all the tests. Beyond
a fixed height, integral solutions with bounded top quotient
belong to a finite set and satisfy the exact limiting equations.
-/

namespace ZilberPink.Coordinates.WeightDescent.Model

open Filter Set
open scoped Topology

variable {I : Type} [Fintype I] (D : Model I)

theorem finite_relative (m : ℕ) (C : ℝ) :
    ∃ (B ε : ℝ) (U : Finset (Space I)), 0 < ε ∧
      ∀ (z : ℂ) (a : Space I), B ≤ z.im → a ∈ D.W → Integral a → ‖D.J 0 a‖ ≤ C →
        (∀ j ≤ D.d, ‖D.P j (D.flow m z a)‖ ≤ ε * (1 + ‖D.J j (D.flow m z a)‖)) → a ∈ U ∧ D.N a = 0 ∧ D.P D.d a = 0 := by
  classical
  let U (n : ℕ) := (MetricCompact.finite_integral_norm_le (I := I) n).toFinset
  have h : ∃ n : ℕ, ∀ (z : ℂ) (a : Space I), (n : ℝ) ≤ z.im → a ∈ D.W → Integral a → ‖D.J 0 a‖ ≤ C →
      (∀ j ≤ D.d, ‖D.P j (D.flow m z a)‖ ≤ 1/((n:ℝ)+1) * (1 + ‖D.J j (D.flow m z a)‖)) → a ∈ U n ∧ D.N a = 0 ∧ D.P D.d a = 0 := by
    by_contra hn
    have hbad (n : ℕ) : ∃ (z : ℂ) (a : Space I), (n : ℝ) ≤ z.im ∧ a ∈ D.W ∧ Integral a ∧ ‖D.J 0 a‖ ≤ C ∧
        (∀ j ≤ D.d, ‖D.P j (D.flow m z a)‖ ≤ 1/((n:ℝ)+1) * (1 + ‖D.J j (D.flow m z a)‖)) ∧ ¬ (a ∈ U n ∧ D.N a = 0 ∧ D.P D.d a = 0) := by
      by_contra h
      exact hn ⟨n,fun z a hz ha hi hb hp => Classical.byContradiction fun he => h ⟨z,a,hz,ha,hi,hb,hp,he⟩⟩
    choose z a hz ha hi hb hp he using hbad
    let L : Ultrafilter ℕ := Ultrafilter.of atTop
    have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) (L : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.mono_left hL
    have hP (j : ℕ) (hj : j ≤ D.d) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ n in (L : Filter ℕ), ‖D.P j (D.flow m (z n) (a n))‖ ≤ ε * (1 + ‖D.J j (D.flow m (z n) (a n))‖) := by
      have hh : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) (L : Filter ℕ) (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hL
      filter_upwards [hh.eventually (gt_mem_nhds hε)] with n hn
      exact (hp n j hj).trans (mul_le_mul_of_nonneg_right hn.le (by positivity))
    obtain ⟨b,_,hi,hn,hp,hb⟩ := D.stabilizes_relative (tendsto_atTop_mono hz ht)
      (Eventually.of_forall fun n => ⟨ha n,hi n⟩) ⟨C,Eventually.of_forall hb⟩ hP
    obtain ⟨n,he',hn'⟩ := (hb.and (ht.eventually (eventually_ge_atTop ‖b‖))).exists
    apply he n
    rw [he']
    exact ⟨(Set.Finite.mem_toFinset _).mpr ⟨hi,hn'⟩,hn,hp⟩
  obtain ⟨n,hn⟩ := h
  exact ⟨n,1/((n:ℝ)+1),U n,by positivity,hn⟩

end ZilberPink.Coordinates.WeightDescent.Model

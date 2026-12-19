import ZilberPink.YYVolumeSelection
import ZilberPink.YYVolumeDistance

/-!
# Volume agreement at any successful replicas

The successful replica number may depend on the chosen samples,
places, and templates. At each fixed mesh and orientation the
cloud test difference only needs to be bounded by one of the
listed errors and to have the stated inner limit.
-/

namespace ZilberPink.Transport
open Filter Topology
noncomputable section

variable {I B : Type*} {T : I → Replica.Trials B} {l : Filter I} {u : Ultrafilter B}
  {x : ∀ i b, (T i).Ω b} {q : I → ℕ → ℕ} {m : I → ℕ}
  {P Q : I → Segments} {M : ℕ → Mesh}

/-- The two estimates of `Replica.SmallMeans.select` needed
for the volume comparisons are the growth of the prefix and the
eventual bounds on the errors in it. -/
theorem volumeAgreement_of_selection (hm : Tendsto m l atTop)
    (he : ∀ i k, ∀ᶠ b in (u : Filter B), ∀ j < m i,
      (T i).error j (q i k) b (x i b) < 1 / ((m i : ℝ)+1))
    (k : I → ℕ)
    (h : ∀ (p : ℕ) (rev : Bool) (z : ℚ), 0 ≤ z → ∃ j : ℕ, ∀ᶠ i in l, ∃ f : B → ℝ,
      Tendsto f (u : Filter B)
        (𝓝 ((P i).volumeTest (M p) rev z - (Q i).volumeTest (M p) rev z)) ∧
      ∀ᶠ b in (u : Filter B), |f b| ≤ (T i).error j (q i (k i)) b (x i b)) :
    VolumeAgreement l M P Q := by
  intro p rev z hz
  obtain ⟨j,hj⟩ := h p rev z hz
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a,ha⟩ := exists_nat_gt (1/ε)
  filter_upwards [hj,hm.eventually (eventually_gt_atTop j),hm.eventually (eventually_ge_atTop a)]
    with i hi hji hai
  obtain ⟨f,hf,hb⟩ := hi
  have hsmall : 1 / ((m i : ℝ)+1) < ε := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have ht : (a : ℝ) ≤ m i := Nat.cast_le.mpr hai
    nlinarith only [(div_lt_iff₀ hε).mp ha, hε, mul_le_mul_of_nonneg_right ht hε.le]
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (le_of_tendsto hf.abs ?_) hsmall
  filter_upwards [hb, he i (k i)] with b hb' he'
  exact hb'.trans (he' j hji).le

end
end ZilberPink.Transport

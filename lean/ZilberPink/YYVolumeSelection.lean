import ZilberPink.YYSimultaneous
import ZilberPink.YYProbabilityTests

/-!
# Replica selection from the mean packet errors

Both the scale and the cloud index tend to infinity. Selection
respects this order of limits and uses only first moments. The
arithmetic estimates giving `SmallMeans` remain a separate input.
-/

namespace ZilberPink.Transport.Replica
open Filter MeasureTheory Topology
noncomputable section

variable {I B : Type*} {P : I → Trials B} {l : Filter I} {u : Ultrafilter B}

theorem SmallMeans.select (h : SmallMeans l u P)
    (scale : I → ℕ) (hk : Tendsto scale l atTop) (size : B → ℕ)
    (hb : Tendsto size (u : Filter B) atTop)
    (T : ∀ i, ℕ → Event (P i).Ω) (hm : ∀ i j b, MeasurableSet (T i j b))
    (ht : ∀ i j, Tendsto (fun b => ((P i).μ b).real (T i j b)) (u : Filter B) (𝓝 1))
    {E : I → Type*} [∀ i, Finite (E i)] (place : ∀ i b, (P i).Ω b → E i) :
    ∃ (x : ∀ i b, (P i).Ω b) (e : ∀ i, E i) (q : I → ℕ → ℕ) (m : I → ℕ),
      Tendsto m l atTop ∧ (∀ i k, k ≤ q i k) ∧
      (∀ i, ∀ᶠ b in (u : Filter B), place i b (x i b) = e i) ∧
      (∀ i j, ∀ᶠ b in (u : Filter B), x i b ∈ T i j b) ∧
      (∀ i k, ∀ᶠ b in (u : Filter B), ∀ j < m i,
        (P i).error j (q i k) b (x i b) < 1 / ((m i : ℝ)+1)) := by
  classical
  let R (i : I) (a : ℕ) := Recurrent (P i).μ u ((P i).successes a)
  have hz (i : I) : R i 0 := by
    refine ⟨1/2, by norm_num, (Eventually.of_forall fun n =>
      Eventually.of_forall fun b => ?_).frequently⟩
    exact (P i).mass_successes (by simp)
  let m (i : I) := Nat.findGreatest (R i) (scale i)
  have hR (i : I) : R i (m i) := Nat.findGreatest_spec (Nat.zero_le _) (hz i)
  have hlim : Tendsto m l atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [h.recurrent a, hk.eventually (eventually_ge_atTop a)] with i hi hk'
    exact Nat.le_findGreatest hk' hi
  have H (i : I) := (hR i).select ((P i).measurable_successes (m i)) (hm i) (ht i) size hb (place i)
  choose x e q hq he hs using H
  refine ⟨x,e,q,m,hlim,hq,he,fun i j => (hs i j).mono (fun _ hy => hy.1), ?_⟩
  intro i k
  filter_upwards [hs i k] with b hy j hj
  exact (P i).error_lt hj hy.2

end
end ZilberPink.Transport.Replica

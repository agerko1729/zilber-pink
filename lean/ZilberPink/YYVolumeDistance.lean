import ZilberPink.YYSecondMoment
import ZilberPink.YYMesh

/-!
# From approximating volume tests to equality of squared distances

This is the analytic passage to the outer limit in Appendix A. The
two-chain and displacement interpretations of the tests and the common
spectator correction are geometric inputs. No convergence of either
midpoint law by itself is needed.
-/

namespace ZilberPink.Transport
open Filter Topology
noncomputable section

variable {I : Type*} {l : Filter I} {M : ℕ → Mesh}

/-- An exhausting sequence eventually covers each bounded interval to
any prescribed positive accuracy. -/
def Exhausts (M : ℕ → Mesh) : Prop :=
  ∀ L : ℕ, ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, (M j).Covers L d

theorem SmallTails.mesh {P : I → Law} (h : SmallTails l P) (hM : Exhausts M)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ᶠ i in l, (M j).error (P i) < ε := by
  obtain ⟨L,hL⟩ := h (ε ^ 2) (by positivity)
  filter_upwards [hM L (ε/2) (by positivity)] with j hj
  filter_upwards [hL] with i hi
  have ht := (P i).quadraticTail_anti (show (L : ℝ) ≤ 2*L by linarith [show (0:ℝ) ≤ L by positivity])
  have hs := (M j).error_sq_le (P i) hj
  nlinarith only [hε, ht, hi, hs]

/-- The endpoint relative laws of two segments, the relative law of the
two true midpoints, and oriented tests on their mesh approximants. -/
structure Segments where
  endpoints : Bool → Law
  midpoints : Law
  volumeTest : Mesh → Bool → ℚ → ℝ
  displacement : ∀ (m : Mesh) (rev : Bool) (z : ℚ), 0 ≤ z →
    |volumeTest m rev z - midpoints.test rev z| ≤
      m.error (endpoints false) + m.error (endpoints true)

variable {P Q : I → Segments}

def VolumeAgreement (l : Filter I) (M : ℕ → Mesh) (P Q : I → Segments) : Prop :=
  ∀ (j : ℕ) (rev : Bool) (z : ℚ), 0 ≤ z →
    Tendsto (fun i => (P i).volumeTest (M j) rev z - (Q i).volumeTest (M j) rev z) l (𝓝 0)

theorem VolumeAgreement.midpoints (h : VolumeAgreement l M P Q) (hm : Exhausts M)
    (hP : ∀ b, SmallTails l fun i => (P i).endpoints b)
    (hQ : ∀ b, SmallTails l fun i => (Q i).endpoints b) :
    TestAgreement l (fun i => (P i).midpoints) (fun i => (Q i).midpoints) := by
  intro rev z hz
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hsmall : 0 < ε/5 := by positivity
  obtain ⟨j,h₁,h₂,h₃,h₄⟩ :=
    (((hP false).mesh hm hsmall).and (((hP true).mesh hm hsmall).and
      (((hQ false).mesh hm hsmall).and ((hQ true).mesh hm hsmall)))).exists
  have ht := Metric.tendsto_nhds.mp (h j rev z hz) (ε/5) hsmall
  filter_upwards [h₁,h₂,h₃,h₄,ht] with i hi₁ hi₂ hi₃ hi₄ hi
  have hp := abs_le.mp ((P i).displacement (M j) rev z hz)
  have hq := abs_le.mp ((Q i).displacement (M j) rev z hz)
  rw [Real.dist_eq, sub_zero, abs_lt] at hi ⊢
  constructor <;> linarith only [hi₁, hi₂, hi₃, hi₄, hp.1, hp.2, hq.1, hq.2, hi.1, hi.2]

/-- The two squared distances agree asymptotically. The correction need
not have its own limit. It cancels at each index. -/
theorem VolumeAgreement.squaredDistances (h : VolumeAgreement l M P Q) (hm : Exhausts M)
    (hP : ∀ b, SmallTails l fun i => (P i).endpoints b)
    (hQ : ∀ b, SmallTails l fun i => (Q i).endpoints b)
    (hp : SmallTails l fun i => (P i).midpoints)
    (hq : SmallTails l fun i => (Q i).midpoints)
    {a b c : I → ℝ} (ha : ∀ᶠ i in l, (P i).midpoints.second = a i ^ 2 + c i)
    (hb : ∀ᶠ i in l, (Q i).midpoints.second = b i ^ 2 + c i) :
    Tendsto (fun i => a i ^ 2 - b i ^ 2) l (𝓝 0) := by
  refine ((h.midpoints hm hP hQ).second hp hq).congr' ?_
  filter_upwards [ha,hb] with i hi hi'
  rw [hi, hi', add_sub_add_right_eq_sub]

end
end ZilberPink.Transport

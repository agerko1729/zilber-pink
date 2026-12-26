import ZilberPink.RelativeLawNoLoss
import ZilberPink.Spectrum.Presentations.Closure
import ZilberPink.Spectrum.Presentations.TailCriterion

/-!
# Weak limits with bounded second moments

Both threshold tests converge, but some second moment may be lost
in the limit. This bound suffices for the row actions of §B3 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Transport.Law
open Filter MeasureTheory
open scoped Topology
variable {I : Type*} {P : I → Law} {Q : Law} {C : ℝ}

/-- First truncate the square to use weak convergence. Remove the
truncation in the limiting law alone. -/
theorem second_le_of_weak {l : Filter I} [l.NeBot]
    (ht : Tendsto (fun i => (P i).pm) l (𝓝 Q.pm))
    (h : ∀ᶠ i in l, (P i).second ≤ C) : Q.second ≤ C := by
  let f (n : ℕ) (x : ℝ) := min (x^2) n
  have hc : Continuous (fun x : ℝ => x^2) := by fun_prop
  have hi (R : Law) (n : ℕ) : Integrable (f n) R.μ :=
    clip_int hc sq_nonneg R.pm (Nat.cast_nonneg _)
  have hb (n : ℕ) : (∫ x, f n x ∂Q.μ) ≤ C := by
    apply le_of_tendsto (clip_limit hc sq_nonneg ht (Nat.cast_nonneg n))
    exact h.mono fun i he =>
      (integral_mono (hi (P i) n) (P i).sq_integrable (fun _ => min_le_left _ _)).trans he
  have hd : Tendsto (fun n => ∫ x, f n x ∂Q.μ) atTop (𝓝 Q.second) := by
    refine tendsto_integral_of_dominated_convergence (fun x => x^2)
      (fun n => (hi Q n).1) Q.sq_integrable ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f n x from le_min (sq_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_left _ _
    refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x^2))] with n hn
    exact (min_eq_left hn).symm
  exact le_of_tendsto hd (Eventually.of_forall hb)

variable {l : Ultrafilter I}

theorem limit_limsup (h : ∀ᶠ i in (l : Filter I), (P i).second ≤ C) :
    ∃ Q : Law, Q.second ≤ limsup (fun i => (P i).second) (l : Filter I) ∧
      ∀ b s, Tendsto (fun i => (P i).test b s) (l : Filter I) (𝓝 (Q.test b s)) := by
  obtain ⟨Q,hQ⟩ := weak_limit h
  refine ⟨Q,le_limsup_of_le (isBoundedUnder_of_eventually_le h) ?_,test_limit h hQ⟩
  exact fun _ he => second_le_of_weak hQ he

theorem limit_bounded (h : ∀ᶠ i in (l : Filter I), (P i).second ≤ C) :
    ∃ Q : Law, Q.second ≤ C ∧
      ∀ b s, Tendsto (fun i => (P i).test b s) (l : Filter I) (𝓝 (Q.test b s)) := by
  obtain ⟨Q,hQ⟩ := weak_limit h
  exact ⟨Q,second_le_of_weak hQ h,test_limit h hQ⟩

end ZilberPink.Transport.Law

/-!
## Recovering a component point from finite laws

The forward shifted join and the volume difference determine both
orientations. A bounded second moment then gives a point of the
completion whose relative law is the weak ultralimit. See the row
actions in §B3 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Transport.Law
open Filter
open scoped Topology

theorem weak_of_test_limit {I : Type*} {l : Ultrafilter I} {P : I → Law} {Q : Law} {C : ℝ}
    (h : ∀ᶠ i in (l : Filter I), (P i).second ≤ C)
    (ht : ∀ b s, Tendsto (fun i => (P i).test b s) (l : Filter I) (𝓝 (Q.test b s))) :
    Tendsto (fun i => (P i).pm) (l : Filter I) (𝓝 Q.pm) := by
  obtain ⟨R,hR⟩ := weak_limit h
  have he : R = Q := ext_test fun t => tendsto_nhds_unique (test_limit h hR false t) (ht false t)
  rwa [he] at hR

end ZilberPink.Transport.Law

namespace ZilberPink.Spectrum.Presentation.Shifted
open Transport Filter
open scoped Topology
variable {I X : Type*} {l : Ultrafilter I} [Lattice X] (T : Shifted l X) (O y : X)
local notation "c" => Asymptotic.const (l : Filter I)
local notation "q" => Asymptotic.mk (l : Filter I)

theorem call_reverse (s : ℝ) :
    T.call y O s = T.call O y (-s) - (T.v y - T.v O) - c s := by
  rw [T.call_neg O y,neg_neg,call,gain,gain,T.unit,sup_comm (T.sh s y)]
  abel

/-- The equalities are modulo sequences tending to zero. No uniform
quadratic tail bound on the finite laws is required. -/
theorem limit_component {P : I → Law} {C : ℝ}
    (h : ∀ᶠ i in (l : Filter I), (P i).second ≤ C)
    (h₀ : ∀ s, T.call O y s = q (fun i => (P i).test false s))
    (h₁ : T.v y - T.v O = q (fun i => (P i).mean)) :
    ∃ H : T.Tails O y, let o := (T.tails_bounded O (T.anchor O)).point
      dist o H.point ^ 2 ≤ limsup (fun i => (P i).second) (l : Filter I) ∧
      ∀ b s, Tendsto (fun i => (P i).test b s) (l : Filter I)
        (𝓝 (((T.laws O).law o H.point).test b s)) := by
  obtain ⟨Q,hQ,ht⟩ := Law.limit_limsup h
  have he b s : q (fun i => (P i).test b s) = c (Q.test b s) :=
    (Asymptotic.mk_eq_const _ _ _).mpr (ht b s)
  have hf s := (h₀ s).trans (he false s)
  have hr s : T.call y O s = c (Q.test true s) := by
    rw [T.call_reverse,h₀,h₁,← he true s,show c s = q (fun _ => s) from rfl,← map_sub,← map_sub]
    apply congrArg q
    funext i
    have hu := (P i).test_reverse (-s)
    rw [neg_neg] at hu
    simp only [Pi.sub_apply]
    linarith only [hu]
  let H := T.tails_of_law Q hf hr
  let R := T.tails_bounded O (T.anchor O)
  have ha := R.law_eq H Q hf
  refine ⟨H,?_,?_⟩
  · rwa [← (T.laws O).second,ha]
  rwa [ha]

end ZilberPink.Spectrum.Presentation.Shifted

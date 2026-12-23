import ZilberPink.RelativeLawClip
import ZilberPink.RelativeTailDominate

/-!
# Preserving second moments in the weak limit of relative laws
-/

/-!
## Bounded second moments give a square-integrable weak limit
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable {I : Type*} {l : Filter I} [l.NeBot] {P : I → Law} {ν : ProbabilityMeasure ℝ}

theorem sq_of_weak {C : ℝ} (hC : ∀ᶠ i in l, (P i).second ≤ C)
    (ht : Tendsto (fun i => (P i).pm) l (𝓝 ν)) : Integrable (fun x : ℝ => x^2) (ν:Measure ℝ) := by
  have hf : Continuous (fun x : ℝ => x^2) := by fun_prop
  let q (n : ℕ) (x : ℝ) := min (x^2) n
  have hi (μ : ProbabilityMeasure ℝ) (n : ℕ) : Integrable (q n) (μ:Measure ℝ) :=
    clip_int hf sq_nonneg μ (Nat.cast_nonneg _)
  have hl (n : ℕ) : (∫ x, q n x ∂(ν:Measure ℝ)) ≤ C := by
    apply le_of_tendsto (clip_limit hf sq_nonneg ht (Nat.cast_nonneg n))
    filter_upwards [hC] with i hc
    exact (integral_mono (hi (P i).pm n) (P i).sq_integrable (fun x => min_le_left _ _)).trans hc
  let f (n : ℕ) (x : ℝ) := ENNReal.ofReal (q n x)
  have he (x : ℝ) : ENNReal.ofReal (x^2) = ⨆ n, f n x := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n,hn⟩ := exists_nat_gt (x^2)
    exact le_iSup_of_le n (by unfold f q; rw [min_eq_left hn.le])

  have hm : Monotone f := fun i j hij x =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij))
  refine ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall sq_nonneg)).mpr ?_⟩
  simp_rw [he]
  have he' (n : ℕ) : Measurable (f n) := (hf.min continuous_const).measurable.ennreal_ofReal
  rw [lintegral_iSup he' hm]
  refine lt_of_le_of_lt (iSup_le (fun n => ?_)) (show ENNReal.ofReal C < ⊤ from ENNReal.ofReal_lt_top)
  unfold f
  rw [← ofReal_integral_eq_lintegral_ofReal (hi ν n) (.of_forall fun x => le_min (sq_nonneg x) (Nat.cast_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hl n)

end
end ZilberPink.Transport.Law

/-!
## Quantitative truncation error for arbitrary directed tests
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

theorem excess_continuous (b : Bool) (s : ℝ) : Continuous (excess b s) := by
  unfold excess
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem excess_nonneg (b : Bool) (s x : ℝ) : 0 ≤ excess b s x := le_max_right _ _

def observe (P : Law) (b : Bool) (s r : ℝ) := ∫ x, min (excess b s x) (r+|s|) ∂P.μ

theorem observe_estimate (P : Law) (b : Bool) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ P.test b s - P.observe b s r ∧ P.test b s - P.observe b s r ≤ P.second/r := by
  have hi := P.excess_integrable b s
  have hj : Integrable (fun x => min (excess b s x) (r+|s|)) P.μ :=
    clip_int (excess_continuous b s) (excess_nonneg b s) P.pm (by positivity)
  change 0 ≤ (∫ x, excess b s x ∂P.μ) - _ ∧ (∫ x, excess b s x ∂P.μ) - _ ≤ _
  unfold observe second
  refine ⟨sub_nonneg.mpr (integral_mono hj hi fun _ => min_le_left _ _),?_⟩
  rw [← integral_sub hi hj,← integral_div]
  apply integral_mono (hi.sub hj) (P.sq_integrable.div_const r)
  intro x
  change excess b s x - min (excess b s x) (r+|s|) ≤ x^2/r
  rcases le_total (excess b s x) (r+|s|) with h|h
  · rw [min_eq_left h,sub_self]; positivity
  rw [min_eq_right h]
  have hu : excess b s x ≤ |x|+|s| := by
    refine max_le ?_ (by positivity)
    split_ifs <;> linarith only [le_abs_self x,neg_le_abs x,neg_le_abs s]
  refine (show excess b s x - (r+|s|) ≤ |x| by linarith).trans ((le_div_iff₀ hr).mpr ?_)
  have he := mul_le_mul_of_nonneg_left (show r ≤ |x| by linarith) (abs_nonneg x)
  linarith only [he,sq_abs x]

end
end ZilberPink.Transport.Law

/-!
## Weak compactness and convergence of oriented tests under a bounded second moment
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable {I : Type*} {l : Ultrafilter I} {P : I → Law} {C : ℝ}

theorem weak_limit (h : ∀ᶠ i in (l:Filter I), (P i).second ≤ C) :
    ∃ Q : Law, Tendsto (fun i => (P i).pm) l (𝓝 Q.pm) := by
  have he : ∀ᶠ i in (l:Filter I), (P i).pm ∈ closure (boundedMoments C) :=
    h.mono fun i hi => subset_closure ⟨P i,hi,rfl⟩
  obtain ⟨ν,_,ht⟩ := (compact_laws C).ultrafilter_le_nhds (l.map (fun i => (P i).pm)) (le_principal_iff.mpr he)
  exact ⟨⟨ν,inferInstance,sq_of_weak h ht⟩,ht⟩

theorem test_limit {Q : Law} (h : ∀ᶠ i in (l:Filter I), (P i).second ≤ C)
    (hq : Tendsto (fun i => (P i).pm) l (𝓝 Q.pm)) (b : Bool) (s : ℝ) :
    Tendsto (fun i => (P i).test b s) l (𝓝 (Q.test b s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε/2
  have ht : 0 < t := half_pos hε
  let r := (|C|+|Q.second|+1)/t
  have hr : 0 < r := by unfold r; positivity
  have hr' : t*r = |C|+|Q.second|+1 := mul_div_cancel₀ _ ht.ne'
  have h₁ : C/r ≤ t := (div_le_iff₀ hr).mpr (by linarith only [hr',le_abs_self C,abs_nonneg Q.second])
  have h₂ : Q.second/r ≤ t := (div_le_iff₀ hr).mpr (by linarith only [hr',le_abs_self Q.second,abs_nonneg C])
  have hf : Tendsto (fun i => (P i).observe b s r) l (𝓝 (Q.observe b s r)) :=
    clip_limit (excess_continuous b s) (excess_nonneg b s) hq (by positivity)
  filter_upwards [h,Metric.tendsto_nhds.mp hf t ht] with i hi hd
  have hp := (P i).observe_estimate b s hr
  have hq' := Q.observe_estimate b s hr
  have hc := (div_le_div_of_nonneg_right hi hr.le).trans h₁
  rw [Real.dist_eq,abs_lt] at hd ⊢
  unfold t at hc h₂ hd
  constructor <;> linarith only [hp.1,hp.2,hq'.1,hq'.2,hd.1,hd.2,hc,h₂]

end
end ZilberPink.Transport.Law

/-! ## Convergence of moments -/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable {I : Type*} {l : Ultrafilter I} {P : I → Law} {r : ℝ}

theorem no_loss (hr : Tendsto (fun i => (P i).second) l (𝓝 r)) (h : SmallTails l P) :
    ∃ Q : Law, Q.second = r ∧ ∀ b s, Tendsto (fun i => (P i).test b s) l (𝓝 (Q.test b s)) := by
  have he : ∀ᶠ i in (l:Filter I), (P i).second ≤ r+1 :=
    (hr.eventually (gt_mem_nhds (lt_add_one r))).mono fun _ hi => hi.le
  obtain ⟨Q,hQ⟩ := weak_limit he
  have ht := test_limit he hQ
  have hs : TestAgreement l P (fun _ => Q) := by
    intro b s _
    simpa only [sub_self] using (ht b s).sub_const (Q.test b s)
  have hu := hs.second h Q.smallTails_const
  exact ⟨Q,(sub_eq_zero.mp (tendsto_nhds_unique (hr.sub_const Q.second) hu)).symm,ht⟩

theorem first_moment_le_norm (P : Law) : P.firstAbove 0 ≤ Real.sqrt P.second := by
  let m := P.firstAbove 0
  have hd : (∫ x, |x| ∂P.μ) = m := by
    simpa [residual,m,firstAbove] using P.residual_integral_eq (le_refl 0)
  have hi := integral_mono (P.identity_integrable.abs.const_mul (2*m))
    (P.sq_integrable.add (integrable_const (m^2))) (show ∀ x : ℝ, 2*m*|x| ≤ x^2 + m^2 by
      intro x; nlinarith only [sq_nonneg (|x|-m),sq_abs x])
  rw [integral_add' P.sq_integrable (integrable_const _),integral_const_mul,hd] at hi
  simp only [integral_const,probReal_univ,one_smul] at hi
  change 2*m*m ≤ P.second+m^2 at hi
  have he : 0 ≤ P.second := integral_nonneg fun _ => sq_nonneg _
  change m ≤ Real.sqrt P.second
  nlinarith only [hi,Real.sqrt_nonneg P.second,Real.sq_sqrt he]

end
end ZilberPink.Transport.Law

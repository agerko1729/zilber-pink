import ZilberPink.RelativeLawMoment
import ZilberPink.RelativeLawExcess

/-!
# Weak compactness and convergence of oriented tests under a bounded second moment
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

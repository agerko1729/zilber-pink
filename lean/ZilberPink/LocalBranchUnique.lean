import ZilberPink.RegularGerm
import ZilberPink.PeriodSubmersion

/-!
# A graph determined by one full-dimensional holomorphic branch

At a critical center it is enough that maximal rank occur arbitrarily
nearby. An ambient holomorphic equation of the image then vanishes
on the graph germ.
-/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Function Filter Module Metric
open scoped Topology
variable {d k n : ℕ} {x : Vec d} {f : Vec d → Vec n} {q : Vec n → Vec k} {ψ : Vec k → Vec n}

theorem unique_of_dense {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {φ : Vec d → Vec k}
    (ha : AnalyticAt ℂ φ x) (hd : ∃ᶠ t in 𝓝 x, Surjective (fderiv ℂ φ t))
    {g h : Vec k → E} (hg : AnalyticAt ℂ g (φ x)) (hh : AnalyticAt ℂ h (φ x))
    (he : g ∘ φ =ᶠ[𝓝 x] h ∘ φ) : g =ᶠ[𝓝 (φ x)] h := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and hh.eventually_analyticAt)
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := (hd.and_eventually (ha.eventually_analyticAt.and
    (he.eventually_nhds.and (ha.continuousAt.eventually (ball_mem_nhds (φ x) hr))))).exists
  have h₄ : g =ᶠ[𝓝 (φ t)] h := by
    rw [← h₁.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr ht)]
    exact h₂
  have hg' : AnalyticOnNhd ℂ g (ball (φ x) r) := fun _ h => (hu h).1
  have hh' : AnalyticOnNhd ℂ h (ball (φ x) r) := fun _ h => (hu h).2
  have hp := hg'.eqOn_of_preconnected_of_eventuallyEq hh' (convex_ball _ _).isPreconnected h₃ h₄
  exact Eventually.mono (ball_mem_nhds (φ x) hr) fun _ h => hp h

def Full (k : ℕ) (f : Vec d → Vec n) (x : Vec d) : Prop :=
  ∃ᶠ t in 𝓝 x, finrank ℂ (fderiv ℂ f t).toLinearMap.range = k

theorem Full.dense (hd : Full k f x) (hf : AnalyticAt ℂ f x) (hq : AnalyticAt ℂ q (f x))
    (hψ : AnalyticAt ℂ ψ (q (f x))) (he : f =ᶠ[𝓝 x] ψ ∘ (q ∘ f)) :
    ∃ᶠ t in 𝓝 x, Surjective (fderiv ℂ (q ∘ f) t) := by
  have ha := hq.comp hf
  refine (hd.and_eventually (he.eventually_nhds.and (ha.eventually_analyticAt.and
    (ha.continuousAt.eventually hψ.eventually_analyticAt)))).mono ?_
  rintro t ⟨ht,he,h₁,h₂⟩
  let A := (fderiv ℂ (q ∘ f) t).toLinearMap
  let B := (fderiv ℂ ψ (q (f t))).toLinearMap
  rw [Filter.EventuallyEq.fderiv_eq he,fderiv_comp _ h₂.differentiableAt h₁.differentiableAt] at ht
  change finrank ℂ (B.comp A).range = k at ht
  rw [LinearMap.range_comp] at ht
  have hh := Submodule.finrank_map_le B A.range
  rw [ht] at hh
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm A.range.finrank_le (by simpa only [finrank_pi,Fintype.card_fin] using hh)

theorem Full.identifies {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hd : Full k f x) (hf : AnalyticAt ℂ f x) (hq : AnalyticAt ℂ q (f x))
    (hψ : AnalyticAt ℂ ψ (q (f x))) (he : f =ᶠ[𝓝 x] ψ ∘ (q ∘ f))
    {g h : Vec n → E} (hg : AnalyticAt ℂ g (f x)) (hh : AnalyticAt ℂ h (f x))
    (heq : g ∘ f =ᶠ[𝓝 x] h ∘ f) : g ∘ ψ =ᶠ[𝓝 (q (f x))] h ∘ ψ := by
  refine unique_of_dense (hq.comp hf) (hd.dense hf hq hψ he) (hg.comp_of_eq hψ he.self_of_nhds.symm)
    (hh.comp_of_eq hψ he.self_of_nhds.symm) ?_
  filter_upwards [he,heq] with t ht h
  exact (congrArg g ht.symm).trans (h.trans (congrArg _ ht))

end ZilberPink.ComplexGerms.LocalBranch

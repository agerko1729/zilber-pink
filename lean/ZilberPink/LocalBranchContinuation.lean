import ZilberPink.LocalBranchProbe
import ZilberPink.LocalBranchAverage

/-!
# Continuation of holomorphic graph germs

A transverse slice can degenerate at the center. Its translations
must remain unramified on a common punctured disk. Cauchy's formula
then gives a common domain for the factorizations.
-/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Function Filter Metric
open scoped Topology
noncomputable section

variable {d k : ℕ} {φ : Vec d → Vec k} {δ : Vec k →L[ℂ] Vec d} {b : Vec d} {f : Vec d → ℂ} {r : ℝ}

def Clear (φ : Vec d → Vec k) (δ : Vec k →L[ℂ] Vec d) (b : Vec d) (r : ℝ) (x : Vec d) : Prop :=
  ∀ z ∈ closedBall (0:ℂ) r, z ≠ 0 → Injective ((fderiv ℂ φ (x+z • b)).comp δ)

theorem Clear.mono {x : Vec d} {s : ℝ} (h : Clear φ δ b r x) (hs : s ≤ r) : Clear φ δ b s x :=
  fun z hz => h z (closedBall_subset_closedBall hs hz)

private theorem patch_factor {x : Vec d} (hr : 0 < r) (hi : Clear φ δ b r x)
    (ha : ∀ z ∈ closedBall (0:ℂ) r, AnalyticAt ℂ φ (x+z • b) ∧ AnalyticAt ℂ f (x+z • b))
    {G : Vec d × Vec k → ℂ}
    (hG : ∀ᶠ y in 𝓝 (x,0), ∀ u : ℂ → ℂ, DifferentiableOn ℂ u (closedBall 0 r) →
      (∀ z ∈ sphere 0 r, probe φ δ b f (y,z) = u z) → G y = u 0)
    (hg : FactorsAt φ f x) : ∀ᶠ y in 𝓝 x, f y = G (x,φ y-φ x) := by
  obtain ⟨g,hg,he⟩ := hg
  have hφ : AnalyticAt ℂ φ x := by simpa using (ha 0 (mem_closedBall_self hr.le)).1
  have hc : Tendsto (fun z : ℂ => x+z • b) (𝓝 0) (𝓝 x) := by
    have hh : Continuous (fun z : ℂ => x+z • b) := by fun_prop
    simpa using hh.tendsto 0
  have hh : ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → probe φ δ b f =ᶠ[𝓝 ((x,0),z)] fetch φ b g := by
    filter_upwards [closedBall_mem_nhds 0 hr,hc.eventually he.eventually_nhds] with z hz he hn
    exact agreement (ha _ hz).1 (hi _ hz hn) he
  have hp := patch hr (fun z hz hn => analytic_probe (ha z hz).1 (ha z hz).2 (hi z hz hn)) (analytic_fetch hφ hg) hh
  have ht : Tendsto (fun y => (x,φ y-φ x)) (𝓝 x) (𝓝 (x,0)) := by
    have hv : ContinuousAt (fun y => (x,φ y-φ x)) x := continuousAt_const.prodMk (hφ.continuousAt.sub continuousAt_const)
    simpa using hv.tendsto
  filter_upwards [ht.eventually hp,ht.eventually hG,he] with y hy hy' he
  obtain ⟨u,hu,hu',hu₀⟩ := hy
  rw [hy' u hu hu',hu₀,he]
  simp [fetch,path]

theorem continue_scalar {x : Vec d} (hφ : AnalyticAt ℂ φ x) (hf : AnalyticAt ℂ f x)
    (hr : 0 < r) (hi : Clear φ δ b r x) (hh : ∃ᶠ y in 𝓝 x, Clear φ δ b r y ∧ FactorsAt φ f y) :
    FactorsAt φ f x := by
  have hnear : ∀ᶠ t in 𝓝 (x,(0:ℂ)), AnalyticAt ℂ φ (t.1+t.2 • b) ∧ AnalyticAt ℂ f (t.1+t.2 • b) := by
    have ha : Continuous (fun t : Vec d × ℂ => t.1 + t.2 • b) := by fun_prop
    have ht := ha.tendsto (x,0)
    simp only [zero_smul,add_zero] at ht
    exact ht.eventually (hφ.eventually_analyticAt.and hf.eventually_analyticAt)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hr hε)
  have hs₁ := (hs'.trans_le (min_le_left ..)).le
  have hs₂ := hs'.trans_le (min_le_right ..)
  have ha (y) (hy : y ∈ ball x ε) (z) (hz : z ∈ closedBall (0:ℂ) s) :
      AnalyticAt ℂ φ (y+z • b) ∧ AnalyticAt ℂ f (y+z • b) :=
    he (show (y,z) ∈ ball (x,0) ε from max_lt hy (lt_of_le_of_lt hz hs₂))
  have hc (z) (hz : z ∈ sphere (0:ℂ) s) : AnalyticAt ℂ (probe φ δ b f) ((x,0),z) := by
    have hm := sphere_subset_closedBall hz
    have hn : z ≠ 0 := fun h => hs.ne (by simpa [h] using hz)
    exact analytic_probe (ha x (mem_ball_self hε) _ hm).1 (ha x (mem_ball_self hε) _ hm).2 (hi.mono hs₁ _ hm hn)
  obtain ⟨G,hG,hval⟩ := average hs hc
  have hT : Tendsto (fun t : Vec d × Vec d => (t.1,φ t.2 - φ t.1)) (𝓝 (x,x)) (𝓝 (x,0)) := by
    have hv : ContinuousAt (fun t : Vec d × Vec d => (t.1,φ t.2 - φ t.1)) (x,x) :=
      continuousAt_fst.prodMk ((hφ.continuousAt.comp_of_eq continuousAt_snd rfl).sub
        (hφ.continuousAt.comp_of_eq continuousAt_fst rfl))
    simpa using hv.tendsto
  obtain ⟨a,ha₀,ha'⟩ := Metric.mem_nhds_iff.mp
    ((hT.eventually hG.eventually_analyticAt).and
      (continuousAt_snd.eventually (hφ.eventually_analyticAt.and hf.eventually_analyticAt)))
  have ht : Tendsto (fun y : Vec d => (y,(0:Vec k))) (𝓝 x) (𝓝 (x,0)) := continuousAt_id.prodMk continuousAt_const
  obtain ⟨y,⟨hy,hf'⟩,hy₁,hy₂,hy₃⟩ := (hh.and_eventually
    (Eventually.and (ball_mem_nhds x hε) (Eventually.and (ball_mem_nhds x ha₀) (ht.eventually hval.eventually_nhds)))).exists
  let g := fun t => G (y,t-φ y)
  have he' (t) (ht : t ∈ ball x a) : AnalyticAt ℂ g (φ t) ∧ AnalyticAt ℂ φ t ∧ AnalyticAt ℂ f t := by
    have h := ha' (show (y,t) ∈ ball (x,x) a from max_lt hy₂ ht)
    exact ⟨h.1.comp_of_eq (analyticAt_const.prod (analyticAt_id.sub analyticAt_const)) rfl,h.2⟩
  have h₁ : AnalyticOnNhd ℂ f (ball x a) := fun t ht => (he' t ht).2.2
  have h₂ : AnalyticOnNhd ℂ (g ∘ φ) (ball x a) := fun t ht => (he' t ht).1.comp (he' t ht).2.1
  have heq := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_ball x a).isPreconnected hy₂
    (patch_factor hs (hy.mono hs₁) (ha y hy₁) hy₃ hf')
  exact ⟨g,(he' _ (mem_ball_self ha₀)).1,Eventually.mono (ball_mem_nhds x ha₀) fun _ hu => heq hu⟩

end
end ZilberPink.ComplexGerms.LocalBranch

import ZilberPink.LocalBranchContinuation
import ZilberPink.LocalBranchGraph
import ZilberPink.LocalBranchZero

/-! # A graph persists at limits of centers without a jump in Jacobian order -/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Filter Function Metric
open scoped Topology
variable {d k n m : ℕ} {f : Vec d → Vec n} {x : Vec d}
    {P : Vec n →L[ℂ] Vec k} {A : Vec k →L[ℂ] Vec d} {v : Vec d}

theorem clear_near (hf : AnalyticAt ℂ f x) (hm : analyticOrderAt (along f x P A v) 0 = (m:ℕ∞)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, Thick k m f y →
      analyticOrderAt (along f y P A v) 0 = (m:ℕ∞) ∧ Clear (P ∘ f) A v r y := by
  let p := fun t : Vec d × ℂ => t.1+t.2 • v
  have hp : AnalyticAt ℂ p (x,0) := analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
  have h₀ : p (x,0) = x := by simp [p]
  let F := fun t : Vec d × ℂ => along f t.1 P A v t.2
  have hF : AnalyticAt ℂ F (x,0) := (analytic_det _).comp
    (analytic_comp (analytic_comp analyticAt_const (hf.fderiv.comp_of_eq hp h₀)) analyticAt_const)
  obtain ⟨r,hr,hr'⟩ := no_zeros hF hm
  obtain ⟨R,U,hR,_,_,h⟩ := taylor_test hF (m+1)
  have hn : R x ≠ 0 := by
    intro he
    have h' := h.self_of_nhds.mpr he
    change ((m+1:ℕ):ℕ∞) ≤ analyticOrderAt (along f x P A v) 0 at h'
    rw [hm,ENat.coe_le_coe] at h'
    omega
  have ht : Tendsto p (𝓝 (x,0)) (𝓝 x) := by simpa only [h₀] using hp.continuousAt.tendsto
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (ht.eventually hf.eventually_analyticAt)
  refine ⟨min r (ε/2),lt_min hr (half_pos hε),?_⟩
  filter_upwards [hf.eventually_analyticAt,h,hr',hR.continuousAt.eventually_ne hn,ball_mem_nhds x hε] with y hy h hr' hn ht hth
  have ha := (thick_iff hy).mp hth P A v
  have hb : analyticOrderAt (along f y P A v) 0 < ((m+1:ℕ):ℕ∞) := lt_of_not_ge fun hh => hn (h.mp hh)
  obtain ⟨j,hj⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hb)
  have hj' : j = m := by rw [← hj,ENat.coe_lt_coe] at hb; rw [← hj,ENat.coe_le_coe] at ha; omega
  refine ⟨hj' ▸ hj.symm,fun z hz hz' => ?_⟩
  have hval := hr' ha z (closedBall_subset_closedBall (min_le_left ..) hz) hz'
  have ht' := he (show (y,z) ∈ ball (x,0) ε from max_lt ht ((lt_of_le_of_lt hz ((min_le_right ..).trans_lt (half_lt_self hε)))))
  change AnalyticAt ℂ f (y+z • v) at ht'
  rw [fderiv_comp _ P.differentiableAt ht'.differentiableAt,P.fderiv]
  exact det_ne.mp hval

theorem graph_of_frequent (hf : AnalyticAt ℂ f x) (ht : Thick k m f x) (hn : ¬ Thick k (m+1) f x)
    (hg : ∃ᶠ y in 𝓝 x, Thick k m f y ∧ Graph k f y) : Graph k f x := by
  obtain ⟨P,A,v,hv⟩ := ht.attains hf hn
  obtain ⟨r,hr,hh⟩ := clear_near hf hv
  have hs (i : Fin n) : FactorsAt (P ∘ f) (fun y => f y i) x := by
    apply continue_scalar ((P.analyticAt _).comp hf) (analyticAt_pi_iff.mp hf i) hr (hh.self_of_nhds ht).2
    refine (hg.and_eventually (hh.and hf.eventually_analyticAt)).mono ?_
    rintro y ⟨⟨ht,hg⟩,hh,hy⟩
    obtain ⟨g,ha,he⟩ := hg.transverse hy ht (hh ht).1
    exact ⟨(hh ht).2,fun u => g u i,analyticAt_pi_iff.mp ha i,he.mono fun _ h => congrFun h i⟩
  choose g ha he using hs
  exact ⟨P,P.analyticAt _,fun u i => g i u,analyticAt_pi_iff.mpr ha,(eventually_all.mpr he).mono fun _ h => funext h⟩

end ZilberPink.ComplexGerms.LocalBranch

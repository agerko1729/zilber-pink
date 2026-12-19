import ZilberPink.JointCuspAgreement
import ZilberPink.JointCuspDivisor

/-! # Holomorphic lifts of the untwisted filtration off the crossing -/

namespace ZilberPink.Coordinates.JointCusp

open Filter Set NormedSpace HodgeMinors HalfplaneProduct
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {k d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

def disk (H : Vec k × Vec d → Mat r) (x : Vec k × Vec d) := H (lifts x.1,x.2)

def twist (N : Fin k → Mat r) (x : Vec k × Vec d) := action N (-lifts x.1)

theorem lift_branch {x : Vec k × Vec d} (hx : x.1 ∈ PuncturedCube.region k) :
    ∃ f : Vec k × Vec d → Vec k, AnalyticAt ℂ f x ∧ ∀ᶠ t in 𝓝 x, f t ∈ upper k ∧ down (f t) = t.1 := by
  choose g hg he using fun i => WeightEstimate.branch_parameter (hx i).1 (hx i).2
  let f := fun (t : Vec k × Vec d) i => g i (t.1 i)
  have ht (i : Fin k) : AnalyticAt ℂ (fun t : Vec k × Vec d => t.1 i) x := analyticAt_pi_iff.mp analyticAt_fst i
  refine ⟨f,analyticAt_pi_iff.mpr fun i => (hg i).comp_of_eq (ht i) rfl,?_⟩
  filter_upwards [eventually_all.mpr fun i => (ht i).continuousAt.eventually (he i)] with t ht
  exact ⟨fun i => (ht i).2.1,funext fun i => (ht i).2.2⟩

namespace Pencils

variable (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
include h hn

theorem local_branch {x : Vec k × Vec d} (hx : x.1 ∈ PuncturedCube.region k) (hy : x.2 ∈ Metric.ball 0 1) :
    ∃ B T : Vec k × Vec d → Mat r, AnalyticAt ℂ T x ∧ ∀ᶠ t in 𝓝 x,
      WeightEstimate.MarkedSource w a Q B t ∧ twist N t * disk H t = T t * B t ∧
        ∀ l (e : Rows r l), value w Q (level a e) (wedge e (disk H t)) = value w Q (level a e) (wedge e (B t)) := by
  obtain ⟨f,hf,hf'⟩ := lift_branch hx
  let g := fun t => (f t,t.2)
  have hg : AnalyticAt ℂ g x := hf.prod analyticAt_snd
  refine ⟨H ∘ g,fun t => action N (-f t),
    (analytic_action hn.commute hn.nilp _).comp hf.neg,?_⟩
  filter_upwards [hf',hg.eventually_analyticAt,continuousAt_snd.eventually (Metric.isOpen_ball.mem_nhds hy)]
    with t ht hg hy
  have h₁ : t.1 ∈ PuncturedCube.region k := ht.2 ▸ down_mem ht.1
  have he := h.agree hn (lifts_upper h₁) ht.1 hy ((down_lifts (fun i => (h₁ i).1)).trans ht.2.symm)
  exact ⟨(h.marked (g t) ⟨ht.1,hy⟩).comp hg,he⟩

theorem ordinary : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), divisor x ≠ 0 →
    Polarized w a Q (disk H x) ∧ (twist N x).det ≠ 0 ∧ Relative.JointBranch w a Q (disk H) (twist N) x := by
  filter_upwards [ordinary_near] with x hx he
  obtain ⟨hx,hy,_⟩ := hx he
  have hy' : x.2 ∈ Metric.ball 0 1 := Metric.ball_subset_ball (by norm_num) hy
  obtain ⟨B,T,hT,he⟩ := h.local_branch hn hx hy'
  obtain ⟨F,hF,hF'⟩ := he.self_of_nhds.1.frame
  refine ⟨(h.marked (lifts x.1,x.2) ⟨lifts_upper hx,hy'⟩).1,action_det hn.commute _,B,T,F,hT,hF,?_⟩
  filter_upwards [he,hF'] with y he hf
  exact ⟨he.1.1,hf.1,hf.2,he.2⟩

theorem branch (b : Vec k × Vec d) :
    ∀ᶠ x in 𝓝 (0:(Vec k × Vec d) × ℂ), divisor (x.1+x.2 • b) ≠ 0 →
      HasBranch w a Q (fun t => disk H (x.1+t • b)) (fun t => twist N (x.1+t • b)) x.2 := by
  have ht : Tendsto (fun x : (Vec k × Vec d) × ℂ => x.1+x.2 • b) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : (Vec k × Vec d) × ℂ => x.1+x.2 • b) by fun_prop).tendsto 0
  filter_upwards [ht.eventually ordinary_near] with x hx he
  obtain ⟨hx,hy,_⟩ := hx he
  obtain ⟨B,T,hT,he⟩ := h.local_branch hn hx (Metric.ball_subset_ball (by norm_num) hy)
  let g := fun t : ℂ => x.1 + t • b
  have hg (t : ℂ) : AnalyticAt ℂ g t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  refine ⟨B ∘ g,T ∘ g,hT.comp_of_eq (hg _) rfl,?_⟩
  filter_upwards [(hg x.2).continuousAt.eventually he] with t ht
  exact ⟨ht.1.curve (hg t),ht.2⟩

end Pencils
end
end ZilberPink.Coordinates.JointCusp

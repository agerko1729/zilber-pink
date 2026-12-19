import ZilberPink.TrialSmoothSupport

/-!
# Restricting convolution to a neighborhood of a first-order germ
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {x : ℂ}

theorem truncate (hf : ContDiffAt ℝ 1 f x) :
    ∃ g, HasCompactSupport g ∧ ContDiff ℝ 1 g ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,hB⟩ := nhds_basis_closedBall.mem_iff.mp (hf.eventually (by simp))
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g := fun y => b y • f y
  have hg : tsupport g ⊆ closedBall x r := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hb : y ∈ Function.support b := fun h => hy (by simp [g,h])
    rw [b.support_eq] at hb
    exact ball_subset_closedBall hb
  refine ⟨g,(isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) hg,
    contDiff_iff_contDiffAt.mpr fun y => ?_,?_⟩
  · by_cases h : y ∈ closedBall x r
    · exact b.contDiff.contDiffAt.smul (hB h)
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with z hz
    exact not_ne_iff.mp (fun hn => hz (hg (subset_closure hn)))
  filter_upwards [closedBall_mem_nhds x (half_pos hr)] with y hy
  simp only [g,b.one_of_mem_closedBall hy,one_smul]


theorem eventual_balls {V : Set ℂ} (hV : V ∈ 𝓝 x) :
    ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 x, closedBall p.2 (radius p.1) ⊆ V := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [prod_mem_prod (tends.eventually_lt_const (half_pos hr))
    (ball_mem_nhds x (half_pos hr))] with p hp z hz
  apply hb
  exact lt_of_le_of_lt (dist_triangle z p.2 x)
    (by have h := mem_closedBall.mp hz; have h' := mem_ball.mp hp.2; have h'' : radius p.1 < r/2 := hp.1; linarith)

theorem eventual_germs {P : ℕ × ℂ → Prop} (h : ∀ᶠ p in atTop ×ˢ 𝓝 x, P p) :
    ∀ᶠ p in atTop ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 p.2, P (p.1,y) := by
  obtain ⟨I,hI,V,hV,he⟩ := mem_prod_iff.mp h
  filter_upwards [prod_mem_prod hI (eventually_eventually_nhds.mpr hV)] with p hp
  exact mem_of_superset hp.2 fun y hy => he ⟨hp.1,hy⟩

end
end ZilberPink.Energy.TrialSmooth

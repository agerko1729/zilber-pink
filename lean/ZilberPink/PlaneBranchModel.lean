import ZilberPink.PlaneBranchVisit
import ZilberPink.BelyiCriterion
import ZilberPink.PeriodSquarePlane
import ZilberPink.LegendreSimpleBranch

/-! A dominant smooth model for continuation of an algebraic plane branch. -/

namespace ZilberPink.PlaneBranch

open Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine MvPolynomial
variable {P Q : Finset ℂ}
private abbrev Sq (P Q : Finset ℂ) := (ThreePointOptima.base P).product (ThreePointOptima.base Q)

private def zeros (P Q : Finset ℂ) (p : MvPolynomial (Fin 2) ℂ) : Set (Sq P Q).X :=
  {z | eval ![coord z.fst,coord z.snd] p = 0}

private theorem closed (P Q : Finset ℂ) (p : MvPolynomial (Fin 2) ℂ) : IsClosed (zeros P Q p) := by
  let M := (model P).segre (model Q)
  let i : Fin 2 → Fin (2*2) := ![Segre.index 1 0,Segre.index 0 1]
  let j : Fin (2*2) := Segre.index 0 0
  have hj (z : (Sq P Q).X) : M.rep z j = 1 := by
    rw [show M.rep z j = (model P).rep z.fst 0 * (model Q).rep z.snd 0 from
      (model P).segre_rep_index (model Q) z 0 0]
    simp [model]
  have hq (z : (Sq P Q).X) : M.chart j z ∘ i = ![coord z.fst,coord z.snd] := by
    ext k
    simp only [comp_apply,ProjectiveModel.chart,hj,div_one]
    fin_cases k <;> simp [i,M,ProjectiveModel.segre_rep_index,model]
  simpa only [hj,ne_eq,one_ne_zero,not_false_eq_true,true_implies,eval_rename,hq,zeros] using
    M.isClosed_chart_equation j (rename i p)

private theorem dense_of_visits {T : Type} (g : T → Space P) {x : ℂ}
    (hv : ∃ᶠ t in 𝓝[≠] (0:ℂ), ∃ u, coord (g u) = x+t) : DenseRange g := by
  apply dense_iff_closure_eq.mpr
  rcases CofiniteTopology.isClosed_iff.mp (isClosed_closure (s:=range g)) with h|h
  · exact h
  have ha (z : Space P) : ∀ᶠ t in 𝓝[≠] (0:ℂ), coord z ≠ x+t := by
    by_cases e : coord z = x
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [e] using ht
    have hc : ContinuousAt (fun t : ℂ => x+t) 0 := continuousAt_const.add continuousAt_id
    exact (hc.eventually_ne (show x+0 ≠ coord z by simpa using Ne.symm e)).filter_mono nhdsWithin_le_nhds |>.mono
      fun _ ht => ht.symm
  obtain ⟨t,⟨u,hu⟩,he⟩ := (hv.and_eventually ((eventually_all_finite h).mpr (fun z _ => ha z))).exists
  exact (he (g u) (subset_closure (mem_range_self u)) hu).elim

theorem exists_model {x : ℂ} {f : ℂ → ℂ} {p : MvPolynomial (Fin 2) ℂ}
    (hx : x ∉ P) (hy : f 0 ∉ Q) (hf : AnalyticAt ℂ f 0) (hp : p ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, eval ![x+t,f t] p = 0) :
    ∃ (q : MvPolynomial (Fin 2) ℂ) (B : ModelObj) (a : B.X → Space P) (b : B.X → Space Q),
      B.M.RegularInCharts (model P) a ∧ B.M.RegularInCharts (model Q) b ∧ DenseRange a ∧
      (∀ u, eval ![coord (a u),coord (b u)] q = 0 ∧ eval ![coord (a u),coord (b u)] (pderiv 1 q) ≠ 0) ∧
      (∀ᶠ t in 𝓝 0, eval ![x+t,f t] q = 0) ∧
      (∃ᶠ t in 𝓝 0, ∃ u, coord (a u) = x+t ∧ coord (b u) = f t) := by
  obtain ⟨q,hq,hr⟩ := Legendre.PlaneGraph.frequently_simple hp he
  have ha : AnalyticAt ℂ (fun t => eval ![x+t,f t] (pderiv 1 q)) 0 :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (Legendre.PlaneGraph.analytic_point hf)) _
  have hn := ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
    intro hz
    obtain ⟨_,h₁,h₂⟩ := (hr.and_eventually hz).exists
    exact h₁ h₂)
  let pt : ℂ → (Sq P Q).X := fun t =>
    if h : x+t ∉ P ∧ f t ∉ Q then ⟨of (x+t) h.1,of (f t) h.2⟩ else ⟨of x hx,of (f 0) hy⟩
  have ht : ∀ᶠ t in 𝓝 0, coord (pt t).fst = x+t ∧ coord (pt t).snd = f t := by
    have h₁ : Tendsto (fun t : ℂ => x+t) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_const.add continuous_id : Continuous (fun t : ℂ => x+t)).tendsto 0
    filter_upwards [h₁.eventually (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx),
      hf.continuousAt.eventually (Q.finite_toSet.isClosed.isOpen_compl.mem_nhds hy)] with t h₁ h₂
    simp only [pt,dif_pos (show x+t ∉ P ∧ f t ∉ Q from ⟨h₁,h₂⟩)]
    exact ⟨rfl,rfl⟩
  have hfr : ∀ᶠ t in 𝓝[≠] (0:ℂ), pt t ∈ zeros P Q q ∩ (zeros P Q (pderiv 1 q))ᶜ := by
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds,hq.filter_mono nhdsWithin_le_nhds,hn] with t hu hv hw
    simpa only [mem_inter_iff,mem_compl_iff,zeros,mem_setOf_eq,hu.1,hu.2] using And.intro hv hw
  obtain ⟨Y,L,hs,hl⟩ := exists_frequent_piece (closed P Q q) (closed P Q (pderiv 1 q)).isOpen_compl hfr.frequently
  let a := fun z => (L.val z).fst
  let b := fun z => (L.val z).snd
  have hv : ∃ᶠ t in 𝓝[≠] (0:ℂ), ∃ u, coord (a u) = x+t ∧ coord (b u) = f t := by
    refine (hl.and_eventually (ht.filter_mono nhdsWithin_le_nhds)).mono ?_
    rintro t ⟨⟨u,hu⟩,hh⟩
    exact ⟨u,by simpa only [a,b,hu] using hh⟩
  exact ⟨q,L.B,a,b,((model P).regular_fst (model Q)).comp L.regular,
    ((model P).regular_snd (model Q)).comp L.regular,dense_of_visits a (hv.mono fun _ h => ⟨_,h.choose_spec.1⟩),
    fun u => hs (mem_range_self u),hq,hv.filter_mono nhdsWithin_le_nhds⟩

end
end ZilberPink.PlaneBranch

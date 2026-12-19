import ZilberPink.LocalBranchModel
import ZilberPink.LocalBranchTest

/-! # Analytic persistence on the strata of least Jacobian order -/

namespace ZilberPink

open Coordinates ComplexGerms.LocalBranch Filter Set Function
open scoped Topology

namespace ComplexGerms.LocalBranch

variable {d n k m : ℕ} (f : Vec d → Vec n) (x : Vec d)

theorem thick_shift : Thick k m (fun t => f (x+t)) 0 ↔ Thick k m f x := by
  have he : minor (k := k) (fun t => f (x+t)) 0 = minor f x := by
    funext t
    rw [minor,minor,zero_add,fderiv_comp_add_left]
  rw [Thick,Thick,he]

theorem graph_shift (h : Graph k (fun t => f (x+t)) 0) : Graph k f x := by
  obtain ⟨q,hq,ψ,ha,he⟩ := h
  simp only [comp_apply,add_zero] at hq ha
  refine ⟨q,hq,ψ,ha,?_⟩
  have ht : Tendsto (fun t : Vec d => t-x) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun t : Vec d => t-x)).tendsto x
  filter_upwards [ht.eventually he] with y hy
  simpa only [comp_apply,add_sub_cancel] using hy

end ComplexGerms.LocalBranch

namespace Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n d k m l : ℕ} {M : ProjectiveModel X n} {F : X → Vec l}
    {x : X} (A : M.LocalPlot univ x d)

include A in
theorem graphAt_of_limit (hF : M.GermAnalytic F x) (h : M.ThickAt k m F x) (hn : ¬ M.ThickAt k (m+1) F x)
    (hlim : ¬ M.Near x (fun y => ¬ (M.ThickAt k m F y ∧ M.GraphAt k F y))) : M.GraphAt k F x := by
  apply A.graph_iff.mpr
  apply graph_of_frequent ((A.center.symm ▸ hF).plot A.plot) ((A.thick_iff hF).mp h) (mt (A.thick_iff hF).mpr hn)
  intro he
  apply hlim
  refine (A.near_recenter he).mono fun y hy ⟨ht,hg⟩ => ?_
  obtain ⟨hn,_,B,hB⟩ := hy (mem_univ _)
  have he := ht _ _ B.center B.plot
  have he' := B.graph_iff.mp hg
  rw [hB] at he he'
  let t := A.q (M.chart A.j y)
  exact hn ⟨(thick_shift (F ∘ A.g) t).mp he,graph_shift (F ∘ A.g) t he'⟩

include A in
theorem analytic_thickAt (hF : M.GermAnalytic F x) {e : ℕ} {g : Vec e → X} (hg : M.Plot g) (hc : g 0 = x) :
    ComplexGerms.ZerosAt {t | M.ThickAt k m F (g t)} 0 := by
  let φ := fun t => A.q (M.chart A.j (g t))
  have hφ : AnalyticAt ℂ φ 0 := A.analytic.comp_of_eq
    (hg.analytic_chart (hc.symm ▸ (A.recovers.self (mem_univ _)).1)) (congrArg _ hc)
  have h₀ : φ 0 = 0 := by simp [φ,hc,A.origin]
  let h := fun p : Vec e × Vec d => F (A.g (φ p.1 + p.2))
  have ha : AnalyticAt ℂ h (0,0) :=
    ((A.center.symm ▸ hF).plot A.plot).comp_of_eq ((hφ.comp_of_eq analyticAt_fst rfl).add analyticAt_snd) (by simp [h₀])
  apply (thick_zerosAt ha k m).congr
  subst x
  filter_upwards [hg.eventually_of_near hF.near,
    hg.eventually_of_near (A.near_recenter (Eventually.of_forall fun _ => True.intro))] with t ht hr
  obtain ⟨_,_,B,hB⟩ := hr (mem_univ _)
  have he := B.thick_iff (k := k) (m := m) ht
  rw [hB] at he
  exact he.symm

end Coordinates.ProjectiveModel
end ZilberPink

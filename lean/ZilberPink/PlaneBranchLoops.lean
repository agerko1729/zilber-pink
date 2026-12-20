import ZilberPink.PlaneBranchGerm
import ZilberPink.PlaneBranchModel
import ZilberPink.ArithmeticLinePlane
import ZilberPink.MultisectionIndex

/-! A common positive power of every loop continues an algebraic function back to its initial germ. -/

namespace ZilberPink.PlaneBranch

open Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine MvPolynomial PathCover unitInterval
variable {P Q : Finset ℂ}

theorem loops_of_model {B : ModelObj} {a : B.X → Space P} {b : B.X → Space Q} {q : Poly}
    (ha : B.M.RegularInCharts (model P) a) (hb : B.M.RegularInCharts (model Q) b)
    (hd : DenseRange a)
    (hh : ∀ u, eval ![coord (a u),coord (b u)] q = 0 ∧ eval ![coord (a u),coord (b u)] (pderiv 1 q) ≠ 0)
    {z : B.X} {F : ℂ → ℂ} (hF : Branch q (coord (a z)) (coord (b z)) F) :
    ∃ k : ℕ, 0 < k ∧ ∀ g : FundamentalGroup (punctured P) (planePoint (a z)),
      ∃ (γ : Path (planePoint (a z)) (planePoint (a z))) (δ : Path (planePoint (b z)) (planePoint (b z)))
        (L : I → ℂ → ℂ), FundamentalGroup.fromPath (.mk γ) = g^k ∧
      (∀ r, AnalyticAt ℂ (L r) (γ r).val ∧ L r (γ r).val = (δ r).val ∧
        ∀ᶠ s in 𝓝 r, L r =ᶠ[𝓝 (γ s).val] L s) ∧
      L 0 =ᶠ[𝓝 (coord (a z))] F ∧ L 1 =ᶠ[𝓝 (coord (a z))] L 0 := by
  let H := (ha.loops z).range
  have hi : H.FiniteIndex := ha.finiteIndex_of_denseRange (A:=B) (B:=ThreePointOptima.base P) hd (B.M.point z)
  let k := H.index.factorial
  refine ⟨k,Nat.factorial_pos _,fun g => ?_⟩
  obtain ⟨v,rfl⟩ := (planeLoops_bijective (a z)).2 g
  have hp : v^k ∈ H :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd hi.index_ne_zero _ (fun _ hj hk => Nat.dvd_factorial hj hk)
  obtain ⟨w,hw⟩ := hp
  obtain ⟨t,ht⟩ := Path.Homotopic.Quotient.mk_surjective w.toPath
  change FundamentalGroup.fromPath (.mk t) = w at ht
  subst w
  let γ := (ha.onPath t).map (classicalLine P).symm.continuous
  let δ := (hb.onPath t).map (classicalLine Q).symm.continuous
  have he (r : I) : eval ![(γ r).val,(δ r).val] q = 0 ∧ eval ![(γ r).val,(δ r).val] (pderiv 1 q) ≠ 0 :=
    hh (B.M.value (t r))
  obtain ⟨L,hL,hc⟩ := continuation (continuous_subtype_val.comp γ.continuous) (continuous_subtype_val.comp δ.continuous)
    (fun r => (he r).1) (fun r => (he r).2)
  have h₀ : Branch q (coord (a z)) (coord (b z)) (L 0) := by
    have h := hL 0
    simp only [comp_apply,Path.source] at h
    exact h
  have h₁ : Branch q (coord (a z)) (coord (b z)) (L 1) := by
    have h := hL 1
    simp only [comp_apply,Path.target] at h
    exact h
  refine ⟨γ,δ,L,?_,fun r => ⟨(hL r).analytic,(hL r).value,hc r⟩,h₀.unique hF (hh z).2,h₁.unique h₀ (hh z).2⟩
  change planeLoops (a z) (ha.loops z (FundamentalGroup.fromPath (.mk t))) = _
  rw [hw,map_pow]

theorem exists_loops {x : ℂ} {f : ℂ → ℂ} {p : Poly}
    (hx : x ∉ P) (hy : f 0 ∉ Q) (hf : AnalyticAt ℂ f 0) (hp : p ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, eval ![x+t,f t] p = 0) :
    ∃ᶠ t in 𝓝 (0:ℂ), ∃ (a : punctured P) (b : punctured Q), a.val = x+t ∧ b.val = f t ∧
      ∃ k : ℕ, 0 < k ∧ ∀ g : FundamentalGroup (punctured P) a,
      ∃ (γ : Path a a) (δ : Path b b) (L : I → ℂ → ℂ), FundamentalGroup.fromPath (.mk γ) = g^k ∧
      (∀ r, AnalyticAt ℂ (L r) (γ r).val ∧ L r (γ r).val = (δ r).val ∧
        ∀ᶠ s in 𝓝 r, L r =ᶠ[𝓝 (γ s).val] L s) ∧
      L 0 =ᶠ[𝓝 a.val] (fun v => f (v-x)) ∧ L 1 =ᶠ[𝓝 a.val] L 0 := by
  obtain ⟨q,B,a,b,ha,hb,hd,hh,hq,hv⟩ := exists_model hx hy hf hp he
  refine (hv.and_eventually (hf.eventually_analyticAt.and hq.eventually_nhds)).mono ?_
  rintro t ⟨⟨z,hz,hw⟩,hft,hqt⟩
  have hF : Branch q (coord (a z)) (coord (b z)) (fun u => f (u-x)) := by
    rw [hz,hw]
    have hu : AnalyticAt ℂ (fun u : ℂ => u-x) (x+t) := analyticAt_id.sub analyticAt_const
    refine ⟨hft.comp_of_eq hu (by simp),by simp,?_⟩
    have hv' : Tendsto (fun u : ℂ => u-x) (𝓝 (x+t)) (𝓝 t) := by simpa using hu.continuousAt.tendsto
    filter_upwards [hv'.eventually hqt] with u hu'
    simpa using hu'
  exact ⟨planePoint (a z),planePoint (b z),hz,hw,loops_of_model ha hb hd hh hF⟩

end
end ZilberPink.PlaneBranch

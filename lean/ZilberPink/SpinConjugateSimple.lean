import ZilberPink.SpinGraphBranch
import ZilberPink.LegendreRecenter

/-! Choosing a simple branch point while keeping the correspondence moving. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open MvPolynomial
variable {P Q : Finset ℂ} {A : ℂ → Mat 3} {B : ℂ → Mat 2}

theorem Branch.exists_simple (J : Branch P Q A B) :
    ∃ K : Branch P Q A B, eval ![K.x,K.f 0] (pderiv 1 K.p) ≠ 0 := by
  obtain ⟨q,hq,hf⟩ := Legendre.PlaneGraph.frequently_simple J.hp J.eqn
  let G := fun t => J.G (J.x+t)
  let H := J.H ∘ J.f
  let u := fun t => tau (H t)
  have hc : Continuous (fun t : ℂ => J.x+t) := continuous_const.add continuous_id
  have hx : Tendsto (fun t : ℂ => J.x+t) (𝓝 0) (𝓝 J.x) := by simpa using hc.tendsto 0
  have hG : AnalyticAt ℂ G 0 := (analytic_of_linear J.linearG).comp_of_eq
    (analyticAt_const.add analyticAt_id) (add_zero J.x)
  have hH : AnalyticAt ℂ H 0 := (analytic_of_linear J.linearH).comp J.hf
  have hT := LogDegree.analytic_entry (LogDegree.analytic_inverse hH J.detH)
  have ht : AnalyticAt ℂ u 0 := (hT 0 0).div (hT 1 0) J.denom
  have hp : ∀ᶠ t in 𝓝 (0:ℂ), (G t).det ≠ 0 ∧ (H t).det ≠ 0 ∧ ((H t)⁻¹) 1 0 ≠ 0 ∧ Related J.j (G t) (H t) := by
    have hg : ContinuousAt (fun t => (G t).det) 0 := continuous_id.matrix_det.continuousAt.comp hG.continuousAt
    have hh : ContinuousAt (fun t => (H t).det) 0 := continuous_id.matrix_det.continuousAt.comp hH.continuousAt
    exact (hg.eventually_ne (by simpa [G] using J.detG)).and ((hh.eventually_ne J.detH).and
      (((hT 1 0).continuousAt.eventually_ne J.denom).and J.relation))

  have hh := (hx.eventually (P.finite_toSet.isClosed.isOpen_compl.mem_nhds J.hx)).and
    (J.hf.continuousAt.eventually (Q.finite_toSet.isClosed.isOpen_compl.mem_nhds J.hy))
  have hl := (hx.eventually J.linearG.eventually_nhds).and (J.hf.continuousAt.eventually J.linearH.eventually_nhds)
  have hr := (J.hf.eventually_analyticAt.and ht.eventually_analyticAt).and (ht.deriv.continuousAt.eventually_ne J.moving)
  obtain ⟨s,hd,⟨hx,hy⟩,⟨hg,hh⟩,⟨⟨ha,hu⟩,hm⟩,he,hp⟩ :=
    (hf.and_eventually (hh.and (hl.and (hr.and (hq.eventually_nhds.and hp.eventually_nhds))))).exists
  have hn : q ≠ 0 := by intro h; simp [h] at hd
  have htrans : Tendsto (fun t : ℂ => s+t) (𝓝 0) (𝓝 s) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun t : ℂ => s+t)).tendsto 0
  have he' : ∀ᶠ t in 𝓝 0, eval ![J.x+s+t,J.f (s+t)] q = 0 := by
    simpa only [add_assoc] using htrans.eventually he
  have hr' : ∀ᶠ t in 𝓝 0, Related J.j (J.G (J.x+s+t)) (J.H (J.f (s+t))) := by
    filter_upwards [htrans.eventually hp] with t ht
    simpa only [G,H,Function.comp_apply,add_assoc] using ht.2.2.2
  have hm' : deriv (fun t => u (s+t)) 0 ≠ 0 := by
    have hu' : HasDerivAt u (deriv u s) (s+0) := by simpa using hu.differentiableAt.hasDerivAt
    have h := (hu'.comp 0 ((hasDerivAt_id' (0:ℂ)).const_add s)).deriv
    rw [show deriv (fun t => u (s+t)) 0 = deriv u s from h.trans (mul_one _)]
    exact hm
  let K : Branch P Q A B :=
    ⟨J.x+s,J.j,J.G,J.H,fun t => J.f (s+t),q,hx,by simpa using hy,
      ha.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero s),hn,he',hg,by simpa using hh,
      hp.self_of_nhds.1,by simpa [H] using hp.self_of_nhds.2.1,hr',by simpa [H] using hp.self_of_nhds.2.2.1,hm'⟩
  exact ⟨K,by simpa only [K,add_zero] using hd⟩

end
end ZilberPink.Fuchsian.SpinSquare

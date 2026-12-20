import ZilberPink.SpinLoopRelation
import ZilberPink.SpinLoopTrace
import ZilberPink.PlaneBranchLoops
import ZilberPink.MotionSpectrumWord

/-! A common power of each ternary monodromy element is a projective elliptic symmetric square. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open PathCover ScottMotion

def Determinants {r : ℕ} (P : Finset ℂ) (A : ℂ → Mat r) : Prop :=
  ∀ (x : punctured P) (γ : Path x x) (M : Mat r), M.det ≠ 0 → (returnMatrix A γ M).det^2 = 1

variable {P Q : Finset ℂ} {A : ℂ → Mat 3} {B : ℂ → Mat 2} (J : Branch P Q A B)

theorem Branch.paired_powers (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured Q))
    (hd : Determinants P A) (he : Determinants Q B) :
    ∃ (x : punctured P) (y : punctured Q) (hu : (J.G x.val).det ≠ 0) (hv : (J.H y.val).det ≠ 0) (n : ℕ),
      0 < n ∧ ∀ g : FundamentalGroup (punctured P) x, ∃ (w : FundamentalGroup (punctured Q) y) (c : ℂ),
        c^6 = 1 ∧ returnRep ha x hu (g^n) = c • sym (returnRep hb y hv w) := by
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
  have hg := PlaneBranch.exists_loops J.hx J.hy J.hf J.hp J.eqn
  have hl := (hx.eventually J.linearG.eventually_nhds).and (J.hf.continuousAt.eventually J.linearH.eventually_nhds)
  obtain ⟨t,⟨x,y,hx',hy',n,hn,hg⟩,⟨h₁,h₂⟩,ht',hm,hr⟩ :=
    (hg.and_eventually (hl.and (ht.eventually_analyticAt.and ((ht.deriv.continuousAt.eventually_ne J.moving).and
      hp.eventually_nhds)))).exists
  rw [←hx'] at h₁
  rw [←hy'] at h₂
  have hu : (J.G x.val).det ≠ 0 := by rw [hx'];exact hr.self_of_nhds.1
  have hv : (J.H y.val).det ≠ 0 := by rw [hy'];exact hr.self_of_nhds.2.1
  refine ⟨x,y,hu,hv,n,hn,fun g => ?_⟩
  obtain ⟨γ,δ,L,hγ,hL,h₀,h₃⟩ := hg g
  let U := returnMatrix A γ (J.G x.val)
  let V := returnMatrix B δ (J.H y.val)
  have hv' : V.det^2 = 1 := he y δ _ hv
  have hv'' : V.det ≠ 0 := by intro h; simp [h] at hv'
  have hminus : Tendsto (fun s : ℂ => s-J.x) (𝓝 x.val) (𝓝 t) := by
    simpa [hx'] using (continuous_id.sub continuous_const : Continuous (fun s : ℂ => s-J.x)).tendsto x.val
  have hplus : Tendsto (fun s : ℂ => J.x+s) (𝓝 t) (𝓝 x.val) := by rw [hx'];exact hc.tendsto _
  have hh : ∀ᶠ s in 𝓝 x.val, Related J.j (J.G s) (J.H (J.f (s-J.x))) := by
    filter_upwards [hminus.eventually hr] with s hs
    simpa [G,H] using hs.2.2.2
  have hf := related_return ha hb γ δ L hL h₀ (h₃.trans h₀) h₁ h₂ hu hv hv'' hh
  have hk : ∀ᶠ s in 𝓝 t, Related J.j (G s) (H s) ∧ Related J.j (G s*U) (H s*V) ∧
      ((H s)⁻¹) 1 0 ≠ 0 ∧ (G s).det ≠ 0 := by
    filter_upwards [hr,hplus.eventually hf] with s hs hf
    exact ⟨hs.2.2.2,by simpa [G,H,U,V] using hf,hs.2.2.1,hs.1⟩
  obtain ⟨c,hc,he⟩ := scalar_return ht' hm hk (hd x γ _ hu) hv'
  refine ⟨.fromPath (.mk δ),c,hc,?_⟩
  rw [←hγ,returnRep_loop,returnRep_loop]
  exact he

end
end ZilberPink.Fuchsian.SpinSquare

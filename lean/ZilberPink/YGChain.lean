import ZilberPink.YGGeometric
import ZilberPink.YGLower
import ZilberPink.YDMeasured

/-!
# The doubling-arc estimate on a covering

The local bound on the metric density fixes how small
the disks along the projected path need to be.
-/

namespace ZilberPink.Energy.PathDisks

open Set MeasureTheory Function

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {U B : Set ℂ} {π : Ω → U} {μ ν : Measure Ω} {e : Ω → ℝ} {ψ ρ : ℂ → ℝ}
  {d : ℕ} {P T K C V L E N s t u v : ℝ} {γ : ℝ → Ω}

theorem chain_on_covering (D : PathDisks s t) (ho : IsOpen U) (hc : IsCoveringMap π)
    (ha : (PlaneAtlas.ofCovering ho hc).EuclideanArea μ) (he : (PlaneAtlas.ofCovering ho hc).Regular e)
    (hp : ∀ x, 0 < e x) (hd : (PlaneAtlas.ofCovering ho hc).GradientBound μ e ρ)
    (hf : (PlaneAtlas.ofCovering ho hc).WeakFlux e ν)
    (hcut : PlanarCutoff U B ψ ρ P T C V)
    (hcount : (PlaneAtlas.ofCovering ho hc).LowFibers e B (2*K) d)
    (hK : 8*E ≤ K) (hL : ∀ x, |deriv (Cutoff.energy K) x| ≤ L)
    (hs : s ≤ u) (hu : u ≤ v) (ht : v ≤ t) (hγ : ContinuousOn γ (Icc u v))
    (hπ : ∀ a ∈ Icc u v, (π (γ a)).val = (D.D a).center)
    (hdom : ∀ a ∈ Icc u v, (D.D a).region ⊆ U)
    (hone : ∀ a ∈ Icc u v, ∀ z ∈ (D.D a).region, ψ z = 1)
    (hsmall : ∀ a ∈ Icc u v, ∀ z ∈ (D.D a).region, ρ z * (D.D a).radius ≤ Real.log 2 / 8)
    (h₀ : e (γ u) = E) (h₁ : e (γ v) = 2*E)
    (hb : ∀ a ∈ Icc u v, e (γ a) ∈ Icc E (2*E)) (hn : 3*D.cost t + 2 ≤ N) :
    ∃ w : MeasuredChain Ω E 16 8, (w.last + 1 : ℕ) ≤ N ∧
      Nonempty (CutoffEstimate Ω ((d:ℝ)*P) T K C V L (∫ y, w.test y ∂w.lap)) := by
  let A := PlaneAtlas.ofCovering ho hc
  have hE : 0 < E := h₀ ▸ hp (γ u)
  have hpos : 0 < K := by linarith
  let q := A.test K ψ e
  have htest : HasCompactSupport q := hcut.compact_test ho hc ha he hp hd hcount hpos
  have hnn (x : Ω) : 0 ≤ q x := mul_nonneg (hcut.bounded _ (π x).property).1 (Cutoff.energy_mem _ _).1
  have hr : A.Regular q := PlaneAtlas.regular_test
    (PlaneAtlas.regular_proj (A := A) (fun x => (π x).property) hcut.regular) he hp K
  let S := hf.surface ha he hp hr hnn htest
  have hupper := hcut.estimate ho hc ha he hp hd hcount hpos hf.parts hL
  refine D.chain_of_subarc (S := S) hc hs hu ht hγ hπ hdom ?_ h₀ h₁ hb hn hupper
  intro a hia F hcenter
  let W := D.D a
  let M : NNReal := ⟨(Real.log 2 / 8)/W.radius,div_nonneg (by positivity) W.pos.le⟩
  have hM : (M:ℝ)*W.radius = Real.log 2 / 8 := div_mul_cancel₀ _ W.pos.ne'
  have hρ (z : ℂ) (hz : z ∈ W.region) : ρ z ≤ M := (le_div_iff₀ W.pos).mpr (hsmall a hia z hz)
  have hF := PlaneAtlas.sectionOn_of_diskLift ho hc F
  have hreg : LipschitzOnWith M (S.logEnergy ∘ F.lift) W.region := hd.lipschitz ha he hp hF hρ
  have hplateau (x : Ω) (hx : x ∈ F.region) : q x = 1 := by
    obtain ⟨z,hz,rfl⟩ := hx
    have hy := hreg.dist_le_mul z hz W.center (Metric.mem_closedBall_self W.pos.le)
    have hos : |Real.log (e (F.lift z)) - Real.log (e (γ a))| ≤ Real.log 2/8 := by
      rw [Real.dist_eq] at hy
      change |Real.log (e (F.lift z)) - Real.log (e (F.lift W.center))| ≤ _ at hy
      rw [hcenter] at hy
      exact hy.trans ((mul_le_mul_of_nonneg_left hz M.coe_nonneg).trans_eq hM)
    have hi := (in_band hE (hp (F.lift z)) (hb a hia).1 (hb a hia).2 hos).2
    change ψ (π (F.lift z)).val * Cutoff.energy K (Real.log (e (F.lift z))) = 1
    rw [F.proj z hz,hone a hia z hz,Cutoff.energy_one (hp _) (by linarith),mul_one]
  refine ⟨⟨M,hreg,hM.le⟩,?_,fun x hx _ => hplateau x hx⟩
  apply le_of_eq
  refine hF.dirichlet ha S.grad_meas fun x hx => ?_
  have hs' : x ∈ tsupport q := subset_closure (show q x ≠ 0 by rw [hplateau x hx]; exact one_ne_zero)
  exact indicator_of_mem hs' (fun y => ‖A.diff (Real.log ∘ e) y‖^2)

end
end ZilberPink.Energy.PathDisks

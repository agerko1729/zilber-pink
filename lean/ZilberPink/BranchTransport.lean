import ZilberPink.BranchConjugate
import ZilberPink.BranchFactors
import ZilberPink.BranchPeriod

/-! # A quotient Jacobian test on the logarithmic chart -/

namespace ZilberPink.Coordinates.Variation.PowerCusp

open Set Filter JointCusp BranchProbe PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k d c r p : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {f : Space k d → X} (P : V.PowerCusp f)
    {b : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup b ≤ Γ)
    (η : Path (M.point P.center) (M.point b))

variable (hs : M.Smooth)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q b) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q b) v u)
    (hI : ∀ e ∈ Γ, e.integral)
    {D : Set (polarizedFrames V.weight V.label (V.Q b))} [LocallyCompactSpace (DomainQuotient Γ D)]
    (hD : DomainQuotient.LocallySaturated Γ D)
    (hm : ∀ t : M.Points, V.polarizedPeriodMap hΓ t ∈ PolarizedQuotient.mk Γ '' D)
    (hp : p = (V.data.p (whole X)).toNat)

theorem test_iff (j : ℕ) : ∀ᶠ x in 𝓝 (0:Space k d), divisor x ≠ 0 → M.AnalyticSource f (raise P.m x) →
    ∀ z, down z = x.1 → ∀ (C : polarizedFrames V.weight V.label (V.Q b)), C.val = P.mark η z * P.F x →
    PolarizedQuotient.mk Γ C = V.polarizedPeriodMap hΓ (M.point (f (raise P.m x))) →
    ∀ (J : Fin c ≃ flagStabilizer Γ C) (e : Fin c → RationalChange r),
    (∀ i, (J i).val = V.transportChange η * e i * (V.transportChange η)⁻¹) →
    ((V.domainBranch hs hΓ hQ hI hD hm hp).SourceOrder j f (raise P.m x) ↔
      test V.label P.N P.F p j x (fun i => action P.N (-z) * (e i).l * action P.N z)) := by
  let W := V.domainBranch hs hΓ hQ hI hD hm hp
  filter_upwards [P.unwinds.analytic.eventually_analyticAt,P.around_reference hΓ η] with x ha hh hx hf z hz C hC hq J e he
  let g := raise P.m ∘ move x
  let A := P.mark η z
  let H := fun t => A * frame P.N P.F x t
  have hg : AnalyticAt ℂ g 0 := (analytic_raise P.m _).comp (analytic_move analyticAt_const analyticAt_id)
  have h₀ : g 0 = raise P.m x := congrArg (raise P.m) (move_zero x)
  let v := W.val ∘ f ∘ g
  have hv : ContinuousAt v 0 := W.continuous.continuousAt.comp (hf _ hg h₀).continuousAt_point
  have hH : AnalyticAt ℂ H 0 := HodgeMinors.Relative.analytic_mul analyticAt_const
    (analytic_frame P.logs analyticAt_const analyticAt_id rfl ha)
  have hH₀ : H 0 = C.val := by rw [show H 0 = A * frame P.N P.F x 0 from rfl,frame_zero,hC]
  have hv₀ : v 0 = W.val (f (raise P.m x)) := congrArg (W.val ∘ f) h₀
  obtain ⟨_,⟨L⟩⟩ := W.charts (v 0)
  have hL : W.val (f (raise P.m x)) ∈ L.region := by rw [← hv₀];exact L.mem
  have hq' : PolarizedQuotient.mk Γ C = (v 0).val := by rw [hv₀];exact hq
  have hvals : orbitList J ∘ H = values V.label P.N P.F x (fun i => action P.N (-z) * (e i).l * action P.N z) := by
    funext t
    apply congrArg BranchFrame.moments
    funext i
    change BranchFrame.normalize V.label C.val (J i).val.l (A * frame P.N P.F x t) = _
    rw [he,hC]
    exact BranchFrame.normalize_transport V.label (P.mark_det η z) (P.mark_conjugate η (e i) z) _ _
  refine (W.sourceOrder_iff hf hg h₀ L hL (exists_local_section P.m P.positive x hx)).trans ?_
  have h := thick_orbitList_iff hQ hI hD J L hq' hv hH hH₀ (hh z hz) p j
  rw [hvals] at h
  exact h

end
end ZilberPink.Coordinates.Variation.PowerCusp

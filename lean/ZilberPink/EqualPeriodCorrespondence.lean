import ZilberPink.ADDAgreement

/-!
# Equal periods at the same disk parameter

Intersect the logarithmic correspondence with the analytic
equation identifying the original disk parameters. If some
nearby parameter values are omitted, the scalar projection
of this intersection has constant germ.
-/

namespace ZilberPink.Coordinates.LogPair

open Filter Set HodgeMinors ComplexGerms Energy.Hermitian.EndCover DomainQuotient
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {r s : ℝ} {f g : ℂ → X} {x : X} {P P' : RationalChange d}
    {D : V.LogDisk 0 r f x P} {E : V.LogDisk 0 s g x P'}
    {H H' : ℂ → Mat d} {Γ : Subgroup (RationalChange d)}
    (hs : M.Smooth) (hΓ : V.monodromyGroup x ≤ Γ)
    (hD : D.Lift H) (hE : E.Lift H') (hP : P ∈ V.monodromyGroup x) (hP' : P' ∈ V.monodromyGroup x)
    {e : RationalChange d} (he : e ∈ Γ)
    (hneq : ¬ ∀ᶠ t in 𝓝[≠] (0:ℂ), V.hodgePeriodMap hΓ hs (M.point (f t)) =
      V.hodgePeriodMap hΓ hs (M.point (g t)))

include hD hE hP hP' he hneq

private theorem near_distinct {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    {c : ℂ} (hc : c * b = a) (hn : e.l * D.N = c • (E.N * e.l)) (w : ℂ) :
    let F := powerDisk 0 r D.m ∘ left b
    let G := powerDisk 0 s E.m ∘ right a
    ∀ᶠ u in 𝓝 ((0:ℂ),w), u.1 ≠ 0 → u ∈ correspondence D E e a b → F u ≠ G u := by
  intro F G
  let S := correspondence D E e a b ∩ {u | F u - G u = 0}
  have h₁ := analytic_left b (0,w)
  have h₂ := analytic_right a (0,w)
  have hF : AnalyticAt ℂ F (0,w) := (analytic_powerDisk ..).comp h₁
  have hG : AnalyticAt ℂ G (0,w) := (analytic_powerDisk ..).comp h₂
  have hz : F (0,w) = 0 := by simp [F,left,hb.ne',powerDisk_zero D.pos]
  have hS : ZerosAt S (0,w) := (zerosAt_correspondence D E e ha hb w).inter (ZerosAt.zero (hF.fun_sub hG))
  let U := {t : ℂ | t ≠ 0 → V.hodgePeriodMap hΓ hs (M.point (f t)) = V.hodgePeriodMap hΓ hs (M.point (g t))}
  have hu : U ∉ 𝓝 (F (0,w)) := by rw [hz]; exact mt eventually_nhdsWithin_iff.mpr hneq
  have ht : Tendsto (left b) (𝓝 (0,w)) (𝓝 0) := by
    simpa only [left,zero_pow hb.ne'] using h₁.continuousAt.tendsto
  have ht' : Tendsto (right a) (𝓝 (0,w)) (𝓝 0) := by
    simpa only [right,zero_pow ha.ne',zero_mul] using h₂.continuousAt.tendsto
  have hv : ∀ᶠ u in 𝓝 ((0:ℂ),w), u ∈ S → F u ∈ U := by
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp (hD.period_branch hs hΓ hP)),
      ht'.eventually (eventually_nhdsWithin_iff.mp (hE.period_branch hs hΓ hP'))] with u hu hu' hm hne
    have h₀ : u.1 ≠ 0 := by
      intro h
      apply hne
      simp only [F,Function.comp_apply,left,h,zero_pow hb.ne',powerDisk_zero D.pos]
    let z := (b:ℂ)*logCoord u.1
    obtain ⟨hz,hz'⟩ := at_logarithm u h₀ hc
    obtain ⟨B,hB,hb⟩ := hu (pow_ne_zero _ h₀) z hz
    obtain ⟨C,hC,hc'⟩ := hu' (mul_ne_zero (pow_ne_zero _ h₀) (Complex.exp_ne_zero _)) _ hz'
    have hf := (mem_correspondence_iff D E e hn u z).mp hm.1
    have hBC : project (Γ := Γ) B = project C := by
      apply Subtype.ext
      apply (PolarizedQuotient.mk_eq_iff Γ B.val C.val).mpr
      refine ⟨e,he,fun p => ?_⟩
      rw [hB,hC]
      exact (hf p).symm.trans (columnSpace_mul ..)
    have hFG : F u = G u := sub_eq_zero.mp hm.2
    exact (hb.symm.trans (hBC.trans hc')).trans (congrArg (V.hodgePeriodMap hΓ hs ∘ M.point ∘ g) hFG.symm)
  filter_upwards [hS.eventually_eq_of_omitted hF hu hv] with u hu h₀ hm heq
  exact powerDisk_ne hr (pow_ne_zero _ h₀) ((hu ⟨hm,sub_eq_zero.mpr heq⟩).trans hz)

theorem eventually_distinct (hr : 0 < r) {c : ℚ} (hc : 0 < c)
    (hn : e.l * D.N = (c:ℂ) • (E.N * e.l)) (C : ℝ) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ v : ℂ, v ≠ 0 → ‖logCoord v - (c:ℂ)*logCoord t‖ ≤ C →
      (∀ p, step V.label (e.l * D.frame t (logCoord t)) p = step V.label (E.frame v (logCoord v)) p) →
      powerDisk 0 r D.m t ≠ powerDisk 0 s E.m v := by
  obtain ⟨a,b,ha,hb,hc'⟩ := rational_ratio hc
  let F := powerDisk 0 r D.m ∘ left b
  let G := powerDisk 0 s E.m ∘ right a
  have hk : ∀ᶠ t in 𝓝 (0:ℂ), ∀ w ∈ Metric.closedBall (0:ℂ) C, t ≠ 0 → (t,w) ∈ correspondence D E e a b →
      F (t,w) ≠ G (t,w) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    exact fun w _ => near_distinct hs hΓ hD hE hP hP' he hneq ha hb hr hc' hn w
  filter_upwards [(root_tendsto hb).eventually hk,self_mem_nhdsWithin] with t ht ht' v hv hC heq
  let w := logCoord v - (c:ℂ)*logCoord t
  let u := (root b t,w)
  have h₁ : left b u = t := root_pow hb ht'
  have h₂ : right a u = v := right_root hb hc' hv
  have h₃ : (c:ℂ)*logCoord t + u.2 = logCoord v := by dsimp only [u,w]; ring
  have hmem : u ∈ correspondence D E e a b := by
    apply (mem_correspondence_iff D E e hn u (logCoord t)).mpr
    rwa [h₁,h₂,h₃]
  have hw : w ∈ Metric.closedBall (0:ℂ) C := by rwa [Metric.mem_closedBall,dist_zero_right]
  have h : F u ≠ G u := ht w hw (Complex.exp_ne_zero _) hmem
  simpa only [F,G,Function.comp_apply,h₁,h₂] using h

end
end ZilberPink.Coordinates.LogPair

import ZilberPink.ADDEquations
import ZilberPink.ADDCorrespondence

/-!
# Agreement of coincident period germs under a fixed marking

The difference of the rescaled logarithms is allowed to
vary in a bounded set. The period maps can be ramified.
Only local variation of both values is required.
-/

namespace ZilberPink.Coordinates.LogPair

open Filter Set HodgeMinors ComplexGerms PeriodEnds Energy.Hermitian.EndCover DomainQuotient
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {r s : ℝ} {f g : ℂ → X} {x : X} {P P' : RationalChange d}
    {D : V.LogDisk 0 r f x P} {E : V.LogDisk 0 s g x P'}
    {H H' : ℂ → Mat d} {Γ : Subgroup (RationalChange d)}
    (hs : M.Smooth) (hΓ : V.monodromyGroup x ≤ Γ)
    (hD : D.Lift H) (hE : E.Lift H') (hP : P ∈ V.monodromyGroup x) (hP' : P' ∈ V.monodromyGroup x)
    {e : RationalChange d} (he : e ∈ Γ)

include hD hE hP hP' he

private theorem near_agreement {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs' : 0 < s)
    {c : ℂ} (hc : c * b = a) (hn : e.l * D.N = c • (E.N * e.l)) (w : ℂ) :
    let q := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f
    let q' := V.hodgePeriodMap hΓ hs ∘ M.point ∘ g
    let F := powerDisk 0 r D.m ∘ left b
    let G := powerDisk 0 s E.m ∘ right a
    ∀ᶠ u in 𝓝 ((0:ℂ),w), u.1 ≠ 0 → u ∈ correspondence D E e a b →
      Varies q (F u) → Varies q' (G u) → map q (𝓝 (F u)) = map q' (𝓝 (G u)) := by
  intro q q' F G
  let S := correspondence D E e a b
  have h₁ := analytic_left b (0,w)
  have h₂ := analytic_right a (0,w)
  have hF : AnalyticAt ℂ F (0,w) := (analytic_powerDisk ..).comp h₁
  have hG : AnalyticAt ℂ G (0,w) := (analytic_powerDisk ..).comp h₂
  have h₁' : Tendsto (left b) (𝓝 (0,w)) (𝓝 0) := by
    simpa only [left,zero_pow hb.ne'] using h₁.continuousAt.tendsto
  have h₂' : Tendsto (right a) (𝓝 (0,w)) (𝓝 0) := by
    simpa only [right,zero_pow ha.ne',zero_mul] using h₂.continuousAt.tendsto
  have hv : ∀ᶠ u in 𝓝 ((0:ℂ),w), u.1 ≠ 0 → u ∈ S → q (F u) = q' (G u) := by
    filter_upwards [h₁'.eventually (eventually_nhdsWithin_iff.mp (hD.period_branch hs hΓ hP)),
      h₂'.eventually (eventually_nhdsWithin_iff.mp (hE.period_branch hs hΓ hP'))] with u hu hu' hne hm
    let z := (b:ℂ)*logCoord u.1
    obtain ⟨hz,hz'⟩ := at_logarithm u hne hc
    obtain ⟨B,hB,hb⟩ := hu (pow_ne_zero _ hne) z hz
    obtain ⟨C,hC,hc'⟩ := hu' (mul_ne_zero (pow_ne_zero _ hne) (Complex.exp_ne_zero _)) _ hz'
    have hf := (mem_correspondence_iff D E e hn u z).mp hm
    have hBC : project (Γ := Γ) B = project C := by
      apply Subtype.ext
      apply (PolarizedQuotient.mk_eq_iff Γ B.val C.val).mpr
      refine ⟨e,he,fun p => ?_⟩
      rw [hB,hC]
      exact (hf p).symm.trans (columnSpace_mul ..)
    exact hb.symm.trans (hBC.trans hc')
  have hS := zerosAt_correspondence D E e ha hb w
  filter_upwards [hS.eventually_germ_eq_of_correspondence (q := q) (q' := q') hF hG,hv.eventually_nhds]
    with u hu hv hn hm hvar hvar'
  refine hu hm (fun h => hn (congrArg Prod.fst h)) (isolates hb D.pos E.pos hr hs' hn) hvar hvar' ?_
  apply eventually_nhdsWithin_iff.mpr
  exact (hv.and (continuous_fst.continuousAt.eventually_ne hn)).mono fun _ h => h.1 h.2

theorem eventually_germ_eq (hr : 0 < r) (hs' : 0 < s) {c : ℚ} (hc : 0 < c)
    (hn : e.l * D.N = (c:ℂ) • (E.N * e.l)) (C : ℝ) :
    let q := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f
    let q' := V.hodgePeriodMap hΓ hs ∘ M.point ∘ g
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ v : ℂ, v ≠ 0 → ‖logCoord v - (c:ℂ)*logCoord t‖ ≤ C →
      (∀ p, step V.label (e.l * D.frame t (logCoord t)) p = step V.label (E.frame v (logCoord v)) p) →
      Varies q (powerDisk 0 r D.m t) → Varies q' (powerDisk 0 s E.m v) →
      map q (𝓝 (powerDisk 0 r D.m t)) = map q' (𝓝 (powerDisk 0 s E.m v)) := by
  intro q q'
  obtain ⟨a,b,ha,hb,hc'⟩ := rational_ratio hc
  let F := powerDisk 0 r D.m ∘ left b
  let G := powerDisk 0 s E.m ∘ right a
  have hk : ∀ᶠ t in 𝓝 (0:ℂ), ∀ w ∈ Metric.closedBall (0:ℂ) C, t ≠ 0 → (t,w) ∈ correspondence D E e a b →
      Varies q (F (t,w)) → Varies q' (G (t,w)) → map q (𝓝 (F (t,w))) = map q' (𝓝 (G (t,w))) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    exact fun w _ => near_agreement hs hΓ hD hE hP hP' he ha hb hr hs' hc' hn w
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
  have h := ht w hw (Complex.exp_ne_zero _) hmem
  change Varies q (F u) → Varies q' (G u) → map q (𝓝 (F u)) = map q' (𝓝 (G u)) at h
  simpa only [F,G,Function.comp_apply,h₁,h₂] using h

end
end ZilberPink.Coordinates.LogPair

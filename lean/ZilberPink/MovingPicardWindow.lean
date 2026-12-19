import ZilberPink.MovingPicardForm

/-!
# Extending a central arithmetic solution over a uniform fine sheet

The radius of the initially given germ may vary arbitrarily
with the sample. No analytic continuation is assumed.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {b : ℕ → X} {h κ g : ℝ} {d m e : ℕ}
    (W : M.SampleWindow L u κ j Z b) (G : ℕ → Vec W.dim → Vec m)

namespace SampleWindow

namespace AffineSystem

open Metric

variable {W G} (D : W.AffineSystem m)

def shrink (hu : Tendsto u (L : Filter ℕ) atTop) (hk : 0 < κ) (hg : κ < g) :
    (W.shrink hu hk hg).AffineSystem m :=
  ⟨D.q,D.C,D.low_q,D.low_C,D.survives⟩

def SolvesNear (G : ℕ → Vec W.dim → Vec m) : Prop :=
  ∀ᶠ a in (L : Filter ℕ), ∀ᶠ t in 𝓝 (W.center a), AnalyticAt ℂ (G a) t ∧ D.Equation a (G a) t

variable (hb : M.BaseSamples L u h j Z b) (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u h (fun a => M.chart j (b a) i)) (hk : h < κ)

include hb hu hm hk in
theorem exists_inner_extension (hf : D.SolvesNear G) :
    ∀ᶠ a in (L : Filter ℕ), ∃ F : Vec W.dim → Vec m, F =ᶠ[𝓝 (W.center a)] G a ∧
      ∀ t ∈ ball (W.center a) (fineRadius u κ a / 2), AnalyticAt ℂ F t ∧ D.Equation a F t := by
  let B : ℝ := (m+1)*n*(8*W.dim)
  filter_upwards [D.estimates hb hu hm hk,W.spec,W.derivative,hf,fineRadius_le hu.2 (hu.1.trans_lt hk) 2 B]
    with a he hw hd hf hs
  let k := Real.exp (2*fineScale u κ a)
  let R := fineRadius u κ a
  have hk' : 0 < k := Real.exp_pos _
  have hR : 0 < R := Real.exp_pos _
  let b' : ℝ := n*(8*W.dim)*k*(R/2)
  have hb' : 0 ≤ b' := by unfold b'; positivity
  have hsmall : ((m:ℝ)+1)*b' < 1 := by
    rw [neg_mul,Real.exp_neg] at hs
    have h' := mul_le_mul_of_nonneg_right hs hk'.le
    change B*R*k ≤ k⁻¹*k at h'
    rw [inv_mul_cancel₀ hk'.ne'] at h'
    unfold B at h'
    unfold b'
    linarith only [h']
  let U := ball (W.center a) (R/2)
  have hU : U ⊆ W.region a := ball_subset_ball (half_lt_self hR).le
  have hq (t) (ht : t ∈ U) := (he _ (hU ht)).1
  have ha (i l t) (ht : t ∈ U) (v) : AnalyticAt ℂ (D.form a i l) (t,v) :=
    D.analytic_form a (hw.2.1 _ (hU ht)).2.1 (hq _ ht) _ _ _
  have hs (i l t) (ht : t ∈ U) (v) (hv : ‖v‖ < R/2) : ‖D.form a i l (t,v)‖ ≤ b' :=
    D.bound_form a hk'.le (he _ (hU ht)).2 (hd _ (ball_subset_closedBall ht)) hv.le _ _
  have hh : ∀ᶠ t in 𝓝 (W.center a), MovingPicard.AffineAt (D.form a) (G a) t := by
    filter_upwards [ball_mem_nhds _ (half_pos hR),hf] with t ht hf
    exact (D.affineAt_iff _ (hq _ ht)).mpr hf
  obtain ⟨F,he,hF⟩ := MovingPicard.exists_affine_extension (half_pos hR) hb' hsmall ha hs hh
  exact ⟨F,he,fun t ht => (D.affineAt_iff _ (hq _ ht)).mp (hF _ ht)⟩

include hb hu hm hk in
theorem exists_extension (hg : κ < g) (hf : D.SolvesNear G) :
    ∃ F : ℕ → Vec W.dim → Vec m, (∀ᶠ a in (L : Filter ℕ), F a =ᶠ[𝓝 (W.center a)] G a) ∧
      (D.shrink hu.2 (hu.1.trans_lt hk) hg).Solves F := by
  classical
  let P := fun a (F : Vec W.dim → Vec m) => F =ᶠ[𝓝 (W.center a)] G a ∧
    ∀ t ∈ ball (W.center a) (fineRadius u κ a / 2), AnalyticAt ℂ F t ∧ D.Equation a F t
  let F := fun a => if h : ∃ F, P a F then h.choose else G a
  have hF : ∀ᶠ a in (L : Filter ℕ), P a (F a) := by
    filter_upwards [D.exists_inner_extension hb hu hm hk hf] with a h
    change ∃ F, P a F at h
    simpa only [F,dif_pos h] using h.choose_spec
  refine ⟨F,hF.mono fun _ h => h.1,?_⟩
  filter_upwards [hF,eventually_inner hu.2 (hu.1.trans_lt hk) hg] with a h hs t ht
  have ht' : dist t (W.center a) < fineRadius u g a := mem_ball.mp ht
  exact h.2 t (mem_ball.mpr (ht'.trans (by linarith only [hs])))

end AffineSystem
end SampleWindow
end
end ZilberPink.Coordinates.ProjectiveModel

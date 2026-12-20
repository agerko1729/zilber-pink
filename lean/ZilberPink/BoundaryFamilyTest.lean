import ZilberPink.BoundaryFamilyLink
import ZilberPink.BoundaryFamilyInterior
import ZilberPink.BoundaryFamilyPuncture
import ZilberPink.BoundaryPositivityStratum

/-! The end test records the limiting filtration and normalized residue
in local coordinates on one cyclic cover. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates PlaneVariation HodgeMinors WeightEstimate PathCover BoundaryPositivity
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (AffineLine.model P) r}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Data E r} {s : E} {F : E × ℂ → Mat r} {x : punctured P} {p : Pole P}

structure Center (H : Data E r) (s : E) (F : E × ℂ → Mat r) (x : punctured P)
    (R : Realization V (H.coeff s)) : Prop where
  domain : H.D s = punctured P
  base : H.x = x.val
  initial : H.L s = mark R x
  flags : FlatForm.Adapted R (fun z => F (s,z))

variable {R : Realization V (H.coeff s)} {J : V.EndBasis (line P) p}
  {g : E → ℂ → ℂ} {T : ℂ × E → Mat r}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem Center.reached (h : Center H s F x R) {z : ℂ} {M : Mat r} (hm : H.reaches s z M) :
    Reach (punctured P) (H.coeff s) x.val (mark R x) z M := by
  simpa only [Data.reaches,h.domain,h.base,h.initial] using hm

def cyclicFrame (J : V.EndBasis (line P) p) (R : Realization V (H.coeff s)) (g : E → ℂ → ℂ)
    (T : ℂ × E → Mat r) (F : E × ℂ → Mat r) (t : ℂ × E) :=
  let q := t.1 ^ J.G.D.m
  cyclicGauge J R t.1 * (T (q,t.2))⁻¹ * F (t.2,g t.2 q)

structure EndTest (J : V.EndBasis (line P) p) (R : Realization V (H.coeff s)) (g : E → ℂ → ℂ)
    (T : ℂ × E → Mat r) (F : E × ℂ → Mat r) where
  N : E → Mat r
  B : ℂ × E → Mat r
  C : ℂ × E → Mat r
  scalar : ℂ
  nonzero : scalar ≠ 0
  analytic : AnalyticAt ℂ B (0,s)
  basis : (B (0,s)).det ≠ 0
  comparison : AnalyticAt ℂ C (0,s)
  intertwines : ∀ᶠ y in 𝓝 s, (C (0,y)).det ≠ 0 ∧ C (0,y) * N y = (scalar • (-J.G.D.N)) * C (0,y)
  steps : ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → ∀ i,
    step V.label (C t * B t) i = step V.label (cyclicFrame J R g T F t) i

variable (D : EndTest J R g T F)

def EndTest.Ranks (y : E) := Stratum V.label (D.N s) (D.B (0,s)) (D.N y) (D.B (0,y))

theorem EndTest.positive (h : Center H s F x R) (hg : g s = axis p) (hT : H.Link s g T) :
    ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → D.Ranks t.2 →
      Isotropic V.weight V.label (V.Q J.x) (phase (-J.G.D.N) (logCoord t.1) * cyclicFrame J R g T F t) →
      (phase (-J.G.D.N) (logCoord t.1) * cyclicFrame J R g T F t).det ≠ 0 →
      phase (-J.G.D.N) (logCoord t.1) * cyclicFrame J R g T F t ∈ polarizedFrames V.weight V.label (V.Q J.x) := by
  obtain ⟨S,hN,hr,hS⟩ := central_pencil J R h.flags
  have hf : ∀ i, step V.label (D.C (0,s)*D.B (0,s)) i = step V.label (S.A 0) i := by
    have ha : AnalyticAt ℂ (fun z => D.C (z,s)*D.B (z,s)) 0 :=
      (Relative.analytic_mul D.comparison D.analytic).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    apply step_eq_center ha S.analytic (by rw [det_mul];exact mul_ne_zero D.intertwines.self_of_nhds.1 D.basis) S.det
    have ht : Tendsto (fun z : ℂ => (z,s)) (𝓝[≠] 0) (𝓝 (0,s)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    filter_upwards [hS,ht.eventually D.steps,(power_limit J.G.D.pos).eventually hT.center,self_mem_nhdsWithin]
      with z hs hd he hn i
    rw [hd hn,cyclicFrame,he,inv_one,mul_one,hg,hs]
  have hi := D.intertwines
  rw [←hN] at hi
  have he := stratum_end S hr D.nonzero D.comparison D.analytic D.basis hi hf
  rw [←hN]
  filter_upwards [he,D.steps] with t he hs hn hR hI hd
  have hu := isotropic_phase S.shift S.nilp (-logCoord t.1) hI
  rw [←mul_assoc,phase_neg_mul,one_mul] at hu
  have hk : Isotropic V.weight V.label (V.Q J.x) (D.C t * D.B t) := by
    simpa only [Isotropic,hs hn] using hu
  obtain ⟨_,B,hB,hf⟩ := he hR hk (logCoord t.1) (exp_turn_logCoord hn)
  exact ⟨hd,B,hB,fun i => (mul_steps _ (hs hn) i).symm.trans (hf i)⟩

end
end ZilberPink.Fuchsian.BoundaryFamily

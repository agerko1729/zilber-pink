import ZilberPink.BoundaryFamilyTest

/-! Descent of the end test from the cyclic coordinate to the
moving punctured line. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates PlaneVariation HodgeMinors WeightEstimate PathCover BoundaryPositivity
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (AffineLine.model P) r}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Data E r} {s : E} {F : E × ℂ → Mat r} {x : punctured P} {p : Pole P}
  {R : Realization V (H.coeff s)} {J : V.EndBasis (line P) p}
  {g : E → ℂ → ℂ} {T : ℂ × E → Mat r}

def powerMap (m : ℕ) (t : ℂ × E) := (t.1^m,t.2)

omit [NormedSpace ℂ E] in
theorem powerMap_limit {m : ℕ} (hm : 0 < m) : Tendsto (powerMap m) (𝓝 ((0:ℂ),s)) (𝓝 (0,s)) := by
  have ht : Continuous (powerMap (E:=E) m) := (continuous_fst.pow m).prodMk continuous_snd
  simpa only [powerMap,zero_pow hm.ne'] using ht.tendsto ((0:ℂ),s)

omit [NormedSpace ℂ E] in
theorem of_powerMap {m : ℕ} (hm : 0 < m) {B : ℂ × E → Prop}
    (h : ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → B (powerMap m t)) :
    ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → B t := by
  obtain ⟨U,hU,W,hW,h⟩ := mem_nhds_prod_iff.mp h
  have hu : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ y ∈ W, B (z,y) := by
    apply eventually_of_power hm
    filter_upwards [nhdsWithin_le_nhds hU,self_mem_nhdsWithin] with z hz hn y hy
    exact h (show (z,y) ∈ U ×ˢ W from ⟨hz,hy⟩) hn
  filter_upwards [(continuous_fst.tendsto ((0:ℂ),s)).eventually (eventually_nhdsWithin_iff.mp hu),
    (continuous_snd.tendsto ((0:ℂ),s)).eventually hW] with t ht hy hn
  exact ht hn t.2 hy

theorem isotropic_isometry {w : ℤ} {a : Fin r → ℤ} {Q Q' : Matrix (Fin r) (Fin r) ℚ}
    (e : RationalChange r) (he : ∀ v u, pairing Q' (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    {B : Mat r} (h : Isotropic w a Q B) : Isotropic w a Q' (e.l * B) := by
  intro i u v hu hv
  rw [step,columnSpace_mul] at hu hv
  obtain ⟨_,hu,rfl⟩ := hu
  obtain ⟨_,hv,rfl⟩ := hv
  rw [he]
  exact h i _ _ hu hv

theorem EndTest.local_polar (D : EndTest J R g T F) (h : Center H s F x R) (hr : H.Regular s)
    (hg : g s = axis p) (hT : H.Link s g T) :
    ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → D.Ranks t.2 → H.Admissible V.weight V.label (form V x) F t.2 →
      (F (t.2,g t.2 t.1)).det ≠ 0 → H.Polar V.weight V.label (form V x) F t.2 (g t.2 t.1) := by
  apply of_powerMap J.G.D.pos
  filter_upwards [D.positive h hg hT,(powerMap_limit J.G.D.pos).eventually hT.solves,
    (continuous_snd.tendsto ((0:ℂ),s)).eventually hr.fibers,
    (continuous_fst.tendsto ((0:ℂ),s)).eventually (Metric.ball_mem_nhds 0 zero_lt_one)]
    with t hp hs ha h₁ hn hR hi hd
  let q := t.1 ^ J.G.D.m
  obtain ⟨_,_,_,M,hM,hN⟩ := hs (pow_ne_zero _ hn)
  let N := T (q,t.2)*M
  change H.reaches t.2 (g t.2 q) N at hN
  have hM' := h.reached hM
  rw [hg] at hM'
  obtain ⟨e,he,hQ⟩ := cyclic_mark J R hn (mem_ball_zero_iff.mp h₁).le hM'
  let B := N⁻¹ * F (t.2,g t.2 q)
  have hb : B.det ≠ 0 := by
    rw [show B = _ from rfl,det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr (hN.det ha.1 ha.2.1))).ne_zero hd
  have hk : phase (-J.G.D.N) (logCoord t.1) * cyclicFrame J R g T F t = e.l * B := by
    have hu := isUnit_iff_ne_zero.mpr (hM.det hr.fibers.self_of_nhds.1 hr.det)
    unfold cyclicFrame B N q
    rw [←he,Matrix.mul_inv_rev]
    simp only [mul_assoc,mul_nonsing_inv_cancel_left _ _ hu]
  rw [hk] at hp
  have hv := polar_isometry e hQ (hp hn hR (isotropic_isometry e hQ (hi.2 _ _ hN))
    (by rw [det_mul];exact mul_ne_zero e.det_left_ne_zero hb))
  rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr e.det_left_ne_zero)] at hv
  exact hi.polar ha.1 hN hv

end
end ZilberPink.Fuchsian.BoundaryFamily

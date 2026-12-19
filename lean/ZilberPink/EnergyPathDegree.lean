import ZilberPink.EnergyPathConstants
import ZilberPink.EnergyPathFinite
import ZilberPink.EnergyPathImage

/-!
# Equality of reachable covering degrees

The depth and cutoff constants are fixed functions of
the growth bound, the base configuration, the degree
bound, and the energy at the marked point.
-/

namespace ZilberPink.PathCover

open Energy Energy.Hermitian Energy.Cut Set MeasureTheory

variable {P : Finset ℂ} {w : punctured P} {t : ℝ}
  (H : PuncturedLine (puncturedCover P w) P (point w) t)
  {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {π : Ω → punctured P} (hc : IsCoveringMap π) (u : π ⁻¹' {w})
  {μ ν : Measure Ω} {e : Ω → ℝ} {d : ℕ} {M : ℝ}

theorem reachedFiber_of_wordDepth (hM : 0 < M) (hdeg : 1 ≤ d)
    (ha : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).EuclideanArea μ)
    (he : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).Regular e) (hp : ∀ x, 0 < e x)
    (hd : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).GradientBound μ e (fun z => M * H.cuspScale.uniformDensity z))
    (hf : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).WeakFlux e ν)
    (hcount : let T := wordDepth M P.card d t (e u.val)
      (PlaneAtlas.ofCovering (isOpen_punctured P) hc).LowFibers e
      (Cutoff.depthRegion P H.cuspScale.ε H.cuspScale.R (2*T)) (2*T) d)
    {Y : Type*} [TopologicalSpace Y] {f : Ω → Y} {σ : Y → punctured P}
    (hf' : Continuous f) (hσ : IsCoveringMap σ) (hcomm : ∀ x, σ (f x) = π x)
    (hi : {x | f x = f u.val ∧ e x ≤ 2 * wordDepth M P.card d t (e u.val)}.Subsingleton)
    (hfin : (reachedFiber σ (f u.val)).Finite) (hcard : (reachedFiber σ (f u.val)).ncard ≤ d) :
    (reachedFiber π u.val).Finite ∧ (reachedFiber π u.val).ncard = (reachedFiber σ (f u.val)).ncard := by
  let b := wordParameters P.card d t (e u.val) hdeg H.scale (hp u.val)
  let c := wordConstants M P.card
  let T := wordDepth M P.card d t (e u.val)
  have hT : T = c.multiplier * b.X := wordDepth_eq hM.le hdeg H.scale (hp u.val)
  have hr : (16:ℝ)*8 = c.step := by norm_num [c,wordConstants]
  have hK : 1+t+Real.log (P.card+1) ≤ b.K := by
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < P.card+1 by positivity)
    change 1+t+Real.log (P.card+1) ≤ 1+t+P.card
    linarith only [hh]
  have hm : 7200000*(M+1)+2 ≤ c.count := by
    simp only [c,wordConstants,abs_of_pos hM,le_refl]
  have hl : ((reachedFiber σ (f u.val)).ncard : ℝ) ≤ b.d := Nat.cast_le.mpr hcard
  obtain ⟨hs,hle⟩ := finite_reachedFiber (c := c) (b := b) H hc u hM ha he hp hd hf hcount le_rfl rfl hT
    (energyLip_bound T) (wordConstants_upper hM.le) hr rfl hK hm hf' hσ hcomm hi hfin hl
  refine ⟨hs,hle.antisymm ?_⟩
  rw [← image_reachedFiber hc hσ hf' hcomm u.val]
  exact ncard_image_le hs

end ZilberPink.PathCover

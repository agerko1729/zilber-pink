import ZilberPink.AAESamples

/-!
# Necessity of the sampling criterion in normalized directions
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates
noncomputable section

variable {n m k h : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {x z : ℕ → Vec m} (N : MaximalSystem L u z)
    {P : ℕ → Matrix (Fin n) (Fin m) ℂ} {Q : ℕ → Matrix (Fin h) (Fin n) ℂ}
    {W : ℕ → Matrix (Fin m) (Fin h) ℂ} {v : ℕ → Matrix (Fin m) (Fin k) ℂ}

theorem smallOnProjectedBall_of_samples (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hc : ∀ i, Negligible L u g (fun a => x a i - z a i))
    (hs : Samples L u g x W) (hQ : ∀ i j, Moderate L u g (fun a => Q a i j))
    (he : ∀ᶠ a in (L : Filter ℕ), Q a * (P a * W a) = 1)
    (hr : ∀ᶠ a in (L : Filter ℕ), (v a).mulVecLin.range ≤ (W a).mulVecLin.range) :
    N.SmallOnProjectedBall g x P v := by
  intro i hi w hw
  have hf : Negligible L u g (fun a => MvPolynomial.eval (x a) (N.p a i)) := by
    apply ((N.system.low i).eval hu hs.point hc).2.congr
    filter_upwards [N.system.zero] with a h
    rw [h i hi,sub_zero]
  let b := fun a => (Q a).mulVec ((P a).mulVec (w a))
  have hb (j) : Moderate L u g (fun a => b a j) := by
    apply Moderate.sum hu Finset.univ
    intro l _
    apply (hQ j l).mul hu
    apply (moderate_one L u g).of_norm_le
    exact hw.mono fun _ h => (h.2 l).trans norm_one.ge
  have hv : ∀ᶠ a in (L : Filter ℕ), (W a).mulVec (b a) = w a := by
    filter_upwards [he,hr,hw] with a h he hw
    obtain ⟨t,ht⟩ := he hw.1
    change (W a).mulVec t = w a at ht
    suffices h' : b a = t by rwa [h']
    unfold b
    rw [← ht,Matrix.mulVec_mulVec _ (P a),Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  have hd (j) := (hs.small _ (N.system.low i) hf j).mul_moderate hu (hb j)
  apply (Negligible.sum hu Finset.univ (fun j _ => hd j)).congr
  filter_upwards [hv] with a h
  rw [← h]
  exact (Matrix.dotProduct_mulVec (gradient (N.p a i) (x a)) (W a) (b a)).symm

end
end ZilberPink.Precision.Locus.MaximalSystem

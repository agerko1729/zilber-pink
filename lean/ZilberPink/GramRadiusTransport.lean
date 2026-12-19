import ZilberPink.GramRadiusCenters
import ZilberPink.GramRadiusInvariant
import ZilberPink.GramVolumeCircle

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian GramField GramLeak GramVolume MeasureTheory RiemannCover PathCover FrameTaylor
variable {P : Finset ℂ} {w w' : punctured P} {A B : Disk}

theorem transport_bound (ha : A.region ⊆ punctured P) (hw : A.center = w.val)
    (hb : B.region ⊆ punctured P) (hw' : B.center = w'.val) :
    ∃ L L' : ℝ, 0 ≤ L ∧ 0 ≤ L' ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (r : ℕ) (ρ : G →* Equiv.Perm (Fin r))
        (H : FlatMetric (flat D) (rep ρ)), IntegrableOn H.baseDensity (flat D).base →
        ∀ (x : M.layer w) (y : M.layer w') (X Y : Frame (Fin r)),
        H.value x.val = metric X → H.value y.val = metric Y →
        ∀ (j k : ℕ) (c b : ℝ), 0 ≤ c → Control H A j c → Control H B k b →
        ∀ (h : M.IsArithmetic) (F : ArithmeticFrame.Frame D h) (u v : M.Ω) (d l : ℕ) (s t : ℂ),
          let E := H.total (flat D).base
          let a := cost M.S.degree j r L E c + centerCost j k r L' E c b
          let T := F.cauchyTransport ρ u v d l
          let U := circle F ρ u v d l s t
          leak T (copies d X) (copies d Y) ≤ logVol T + d*a ∧
            leak U (copies d X) (copies l Y) ≤ logVol U + (max d l:ℕ)*a := by
  obtain ⟨L,hL,hp⟩ := exists_invariant ha hw
  obtain ⟨K,hK,he⟩ := center_bound ha hw hb hw'
  refine ⟨L,K,hL,hK,fun n M _ G _ _ D r ρ H hi x y X Y hx hy j k c b hc hu hv h F u v d l s t => ?_⟩
  let E := H.total (flat D).base
  let a := cost M.S.degree j r L E c + centerCost j k r K E c b
  obtain ⟨Z,hZ,hc'⟩ := hp n M G D r ρ H hi x X hx j c hc hu
  have h₀ := (abs_le.mp (he n M G D r ρ H hi x y Z hZ j k c b hu hv)).1
  have hs : leak 1 X Z + leak 1 Z Y ≤ a := by
    simp only [potential,hx,hy] at h₀
    rw [leak_metric Z X,Matrix.conjTranspose_one,one_mul,mul_one] at hc'
    rw [leak_metric Z Y,Matrix.conjTranspose_one,one_mul,mul_one]
    unfold a E
    linarith only [h₀,hc']
  have hg (q : ℕ) (T : Matrix (Modes (Fin r) q) (Modes (Fin r) d) ℂ)
      (hT : T * gram (copies d Z) = gram (copies q Z) * T) :
      leak T (copies d X) (copies q Y) ≤ logVol T + (max d q:ℕ)*a := by
    have h := change_frame T (copies d X) (copies d Z) (copies q Y) (copies q Z)
    rw [identity_repeat,identity_repeat,leak_of_intertwine hT] at h
    have hd := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left d q) : (d:ℝ) ≤ ↑(max d q))
      (leak_nonneg 1 X Z)
    have hq := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right d q) : (q:ℝ) ≤ ↑(max d q))
      (leak_nonneg 1 Z Y)
    linarith only [h,hd,hq,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (max d q))]
  have h₁ := hg d _ (commute_transport F ρ u v d l Z hZ).eq
  rw [max_self] at h₁
  exact ⟨h₁,hg l _ (commute_circle F ρ u v d l s t Z hZ)⟩

end
end ZilberPink.GramRadius

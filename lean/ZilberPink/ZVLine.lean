import ZilberPink.ZVWhole
import ZilberPink.ZVTransport
import ZilberPink.ZKWhole

/-!
# Energy for the monodromy of a moving punctured line

At each nearby configuration we transport the original
representation to the fundamental group of its complement.
The variation is required only at the initial configuration.
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Filter Function PathCover Energy.Cut
open scoped Topology

noncomputable section

variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (w : punctured P)

def pointsOf (t : P → ℂ) : Finset ℂ := Finset.univ.image t

theorem exists_lipschitz_motion :
    ∃ (B : MotionBumps (Subtype.val : P → ℂ)) (e : (P → ℂ) → ℂ ≃ₜ ℂ) (U : Set (P → ℂ)) (E : (P → ℂ) → ℝ),
      U ∈ 𝓝 Subtype.val ∧ E Subtype.val = wholeEnergy V w ∧
      (∀ t ∈ U, (e t : ℂ → ℂ) = B.motion t ∧ ContDiff ℝ 1 ((e t).symm : ℂ → ℂ) ∧
        ∃ h : e t '' punctured P = punctured (pointsOf t),
          let X := puncturedCover (pointsOf t) (planeEquiv (e t) h w)
          let ρ := moveRep (e t) h w (V.loopMatrices (classicalLine P) w)
          (wholeValues X ρ).Nonempty ∧ E t = Energy.Cut.wholeEnergy X ρ) ∧
      (V.data.p (whole (Space P)) = 0 → ∀ t ∈ U, E t = 0) ∧
      ∃ L : NNReal, LipschitzOnWith (36*‖wholeEnergy V w‖₊*L) E U ∧
        (0 < V.data.p (whole (Space P)) → (∀ t ∈ U, 0 < E t) ∧ LipschitzOnWith (18*L) (Real.log ∘ E) U) := by
  obtain ⟨B⟩ := exists_motionBumps (q := (Subtype.val : P → ℂ)) Subtype.val_injective
  have hx : (puncturedCover P w).base = (range (Subtype.val : P → ℂ))ᶜ := by
    change (P : Set ℂ)ᶜ = _
    ext z
    simp
  obtain ⟨e,U,hU,hm,hc,hz,L,hL,hp⟩ := B.lipschitz_infimum hx (whole_energy_nonempty V w)
  refine ⟨B,e,U,_,hU,hc,?_,fun h => hz ((whole_zero_iff_period V w).mpr h),
    L,hL,fun h => hp ((whole_positive_iff_period V w).mpr h)⟩
  intro t ht
  obtain ⟨he,hd,hs,hne⟩ := hm t ht
  have hi : e t '' punctured P = punctured (pointsOf t) := by
    change (moveCover (puncturedCover P w) (e t)).base = _
    rw [hs]
    simp [punctured,pointsOf]
  exact ⟨he,hd,hi,(wholeValues_moveRep (e t) hi w _).symm ▸ hne,wholeEnergy_moveRep (e t) hi w _⟩

end
end ZilberPink.Coordinates.AffineLine

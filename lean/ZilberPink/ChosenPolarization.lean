import ZilberPink.PolarizedQuotient

/-!
# Polarization of the lifted period image
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q P : Matrix (Fin r) (Fin r) ℚ} {D B : Mat r}

theorem Polarized.of_rational_isometry (hB : Polarized w a Q B) (hD : Polarized w a P D)
    (e : RationalChange r)
    (hpair : ∀ v u, pairing P (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) :
    Polarized w a P (e.l * B) := by
  let T := e.l
  change Polarized w a P (T * B)
  change ∀ v u, pairing P (T.mulVec v) (T.mulVec u) = pairing Q v u at hpair
  have hd : T.det ≠ 0 := e.det_left_ne_zero
  have hr : T.map (starRingEnd ℂ) = T := by
    ext i j
    obtain ⟨q, hq⟩ := e.l_rat i j
    simp [T, ← hq]
  have hstar (v : Vec r) : star (T.mulVec v) = T.mulVec (star v) := by
    have he : star (T.mulVec v) = (T.map (starRingEnd ℂ)).mulVec (star v) :=
      funext fun i => (starRingEnd ℂ).map_mulVec T v i
    rwa [hr] at he
  refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hd hB.basis,
    hD.nondegenerate, hD.parity, ?_, ?_, ?_⟩
  · rintro p _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, he⟩ := hB.realForm p _ ⟨v, hv, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstar, he]
  · rintro p q _ _ ⟨v, hv, rfl⟩ ⟨u, hu, rfl⟩ hpq
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hpair,
      hB.orthogonal p q _ _ ⟨v, hv, rfl⟩ ⟨u, hu, rfl⟩ hpq]
  · rintro p _ ⟨v, hv, rfl⟩ hn
    have hne : B.mulVec v ≠ 0 := by
      intro h
      exact hn (by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])
    have hp := hB.positive p _ ⟨v, hv, rfl⟩ hne
    rw [← Matrix.mulVec_mulVec, hstar, hpair]
    exact hp

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {x z : X} {Γ : Subgroup (RationalChange r)}

theorem polarized_transportedFrame (γ : Path (M.point x) (M.point z)) :
    Polarized V.weight V.label (V.Q z) (V.transportedFrame γ).val :=
  (V.polarized _ _ (V.covers x)).of_rational_isometry (V.polarized _ _ (V.covers z))
    (V.transportChange γ) (V.transportChange_isometry γ)

variable [IrreducibleSpace X] (hΓ : V.monodromyGroup z ≤ Γ)

theorem chosenImage_polarized
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (Z : Subvariety X) : V.chosenImage hΓ Z ⊆ polarizedFrames V.weight V.label (V.Q z) := by
  intro C h
  obtain ⟨hd, x, _, γ, e, he, hc⟩ := (V.mem_chosenImage_iff hΓ Z C).mp h
  have hB := V.polarized_transportedFrame γ
  refine ⟨hd, e.l * (V.transportedFrame γ).val, hB.of_rational_isometry hB e (hQ e he), fun p => ?_⟩
  rw [hc, RationalChange.comp_image, ← V.step_transportedFrame]
  exact (columnSpace_mul _ _ _).symm

end Variation
end ZilberPink.Coordinates
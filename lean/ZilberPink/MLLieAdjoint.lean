import ZilberPink.MLAdjoint
import ZilberPink.EqualOrbit

/-!
# Weil adjoints in the monodromy Lie algebra

On loop matrices the adjoint is a conjugated transpose.
This complex-linear map preserves their algebraic closure.
The closure is also invariant under complex conjugation.
-/

namespace ZilberPink.Coordinates

open Matrix Set
open scoped ComplexOrder

variable {r : ℕ}

private theorem transpose_in_lie {G : Set (Mat r)} {A : Mat r} (h : A ∈ lie G) :
    A.transpose ∈ lie (transpose '' G) := by
  obtain ⟨f, h₀, hm, ha⟩ := h
  exact ⟨fun t => (f t).transpose, by simp only [h₀, transpose_one],
    hm.mono (fun _ ht => ⟨_, ht, rfl⟩), fun i j => ha j i⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X}

theorem exists_lie_monodromy_adjoint (h : V.NormalMonodromy z) {A : Mat r} (ha : A ∈ lie (V.algebraicMonodromy z)) :
    ∃ T ∈ lie (V.algebraicMonodromy z), A.conjTranspose * weilForm V.weight V.label (V.Q z) (V.H z z) =
      weilForm V.weight V.label (V.Q z) (V.H z z) * T := by
  let W := weilForm V.weight V.label (V.Q z) (V.H z z)
  have hu : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp (weil_posDef (V.polarized z z (V.covers z))).isUnit
  let G := V.algebraicMonodromy z
  have hG := V.rational_algebraicMonodromy z
  have hm : MapsTo (fun T : Mat r => W⁻¹ * T.transpose * W) G G := by
    apply hG.mapsTo_frameClosure
    · intro i j
      exact FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
        (FrameRegular.const (W⁻¹ i l)).mul (FrameRegular.entry k l)).mul (FrameRegular.const (W k j))
    · rintro _ ⟨e, _, rfl⟩
      exact e.det_left_ne_zero
    · intro T hT
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero (W.isUnit_nonsing_inv_det hu).ne_zero hT.1) hu.ne_zero
    · rintro _ ⟨e, he, rfl⟩
      obtain ⟨T, ht, he⟩ := V.exists_monodromy_adjoint h he
      change e.l.conjTranspose * W = W * T at he
      have hr : e.l.conjTranspose = e.l.transpose := by
        ext i j
        obtain ⟨q, hq⟩ := e.l_rat j i
        simp [← hq]
      change W⁻¹ * e.l.transpose * W ∈ G
      rw [mul_assoc, ← hr, he, W.nonsing_inv_mul_cancel_left _ hu]
      exact ht
  have hs : MapsTo (sandwich W⁻¹ W) (transpose '' G) G := by rintro _ ⟨T, ht, rfl⟩; exact hm ht
  have he : sandwich W⁻¹ W 1 = 1 := by change W⁻¹ * 1 * W = 1; rw [mul_one, W.nonsing_inv_mul hu]
  have hx := sandwich_lie_of_mapsTo hs he (transpose_in_lie (hG.conj_mem_lie ha))
  refine ⟨W⁻¹ * A.conjTranspose * W, hx, ?_⟩
  change A.conjTranspose * W = W * (W⁻¹ * A.conjTranspose * W)
  rw [mul_assoc, W.mul_nonsing_inv_cancel_left _ hu]

end Variation
end ZilberPink.Coordinates

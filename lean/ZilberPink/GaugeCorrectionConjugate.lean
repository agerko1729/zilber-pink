import ZilberPink.GaugeCorrectionRealization
import ZilberPink.PlaneConjugateEnds

/-!
# The conjugate bracket has the same complex Lie type

The Betti structure constants are integral. Evaluation
at the inverse-conjugate parameter therefore supplies
a single fiber identification.
-/

namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates Matrix AffineLine
noncomputable section

variable {r s : ℕ}

private theorem br_map (E : IntegralEmbedding (r*r) s) (σ : ArithmeticAut) (u v : Vec s) :
    E.br ℂ (σ ∘ u) (σ ∘ v) = σ ∘ E.br ℂ u v := by
  have he : E.adjointMap ℂ (σ ∘ u) = σ.toRingHom.mapMatrix (E.adjointMap ℂ u) := by
    ext i j
    change (∑ k, (E.structureMatrix (Segre.index i j) k:ℂ) * σ (u k)) =
      σ (∑ k, (E.structureMatrix (Segre.index i j) k:ℂ) * u k)
    simp only [map_sum,map_mul,map_intCast]
  rw [← E.adjoint_mulVec,← E.adjoint_mulVec,he]
  exact funext fun i => (σ.toRingHom.map_mulVec _ _ i).symm

variable {P : Finset ℂ} {V : Variation (model P) r} {z : Space P} {D : V.MonodromySplit (smooth P) z}
    {a : Fin D.s → ℤ} {U : Data D.s}

theorem Presents.conjugate_type (h : Presents D a U) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (σ : ArithmeticAut) (x : Space P) :
    ∃ T : Mat D.s, T.det ≠ 0 ∧ BracketMap T (D.E.br ℂ) (bracket (act U σ) (coord x)) := by
  obtain ⟨_,_,C,_,hb⟩ := h
  let y := of (σ.symm (coord x)) (off_arithmetic hp σ.symm (coord_notMem x))
  let B := C.C y (coord y)
  have ht : BracketMap B (D.E.br ℂ) (bracket U (coord y)) :=
    fun u v => ((C.bracket_frame _ y u v).symm).trans (hb y _ _)
  refine ⟨σ.toRingHom.mapMatrix B,?_,?_⟩
  · rw [← RingHom.map_det]
    exact (map_ne_zero σ.toRingHom).mpr (C.det y)
  intro u v
  have hs : Function.Surjective (fun w : Vec D.s => σ ∘ w) := fun w =>
    ⟨σ.symm ∘ w,funext fun i => σ.apply_symm_apply (w i)⟩
  obtain ⟨u,rfl⟩ := hs u
  obtain ⟨v,rfl⟩ := hs v
  have he (w : Vec D.s) : (σ.toRingHom.mapMatrix B).mulVec (σ ∘ w) = σ ∘ B.mulVec w :=
    funext fun i => (σ.toRingHom.map_mulVec B w i).symm
  have hh : σ (coord y) = coord x := σ.apply_symm_apply _
  rw [br_map,he,he,he,← hh,bracket_acted,ht u v]

theorem Presents.correct_conjugate (h : Presents D a U) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (σ : ArithmeticAut) (C : Realization D.moving.variation (conjugate σ (U none)))
    (hf : ∀ x p, C.filtration x p = step a 1 p) : Presents D a (act U σ) := by
  obtain ⟨T,hd,ht⟩ := h.conjugate_type hp σ z
  exact presents_of_flatData D (h.flat_conjugate hp σ) (fun i => (h.1 i).conjugated hp σ)
    (h.2.2.choose.conjugate_logarithmicEnds h.2.1 hp σ) C hf hd ht

end
end ZilberPink.Fuchsian.FilteredLine

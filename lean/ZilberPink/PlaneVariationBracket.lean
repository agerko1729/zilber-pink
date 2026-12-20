import ZilberPink.PlaneVariationExistence
import ZilberPink.PlaneVariationStructure

/-! A simultaneous realization over the complex numbers of the moving system, its filtration and its bracket. -/

namespace ZilberPink.Coordinates

open PlaneVariation Matrix
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ}
    {M : ProjectiveModel X n} {V : Variation M d} {hs : M.Smooth} {z : X}

namespace Variation.MonodromySplit

theorem flat_bracket (D : V.MonodromySplit hs z) :
    Operation.Flat (D.E.adjointMap ℂ) D.moving.variation := by
  intro x y γ v
  let U := D.moving.variation.transportChange γ
  have h := D.bracketMatrix_transport γ
  change D.E.bracketMatrix * U.l = EndHodge.action U.l * D.E.bracketMatrix at h
  change EndHodge.unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec (U.l.mulVec v)) * U.l =
    U.l * EndHodge.unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec v)
  rw [D.E.structureMatrix_complex,mulVec_mulVec,h,← mulVec_mulVec,EndHodge.action,
    EndHodge.unpack_mulVec,inv_eq_right_inv U.lv,mul_assoc,U.vl,mul_one]

variable {P : Finset ℂ} {W : Variation (AffineLine.model P) d}
    {hW : (AffineLine.model P).Smooth} {w : AffineLine.Space P} (D : W.MonodromySplit hW w)
    (F : Global D.moving.variation (line_curve P))

theorem regular_bracket :
    ∃ b : Fin D.s → ℂ → Mat D.s, (∀ i, Fuchsian.Regular P (b i)) ∧ ∀ x u v,
      F.realization.bracket (D.E.br ℂ) x u v = ∑ i, u i • ((b i (AffineLine.coord x)).mulVec v) := by
  let J : Operation D.s := D.E.adjointMap ℂ
  let b := fun i : Fin D.s => F.transformed J (Pi.single i 1)
  refine ⟨b,fun i => F.regular_transformed J _ D.flat_bracket,fun x u v => ?_⟩
  let C := (F.F (AffineLine.coord x))⁻¹
  have hc : F.realization.C x (AffineLine.coord x) = C := by
    change F.C x (AffineLine.coord x) = _
    simpa only [line_coord] using F.C_self (AffineLine.coord x)
  rw [Fuchsian.Realization.bracket,hc,← D.E.adjoint_mulVec ℂ]
  exact J.transformed_sum C u v

theorem exists_regular_bracket_realization :
    ∃ (A : ℂ → Mat D.s) (C : Fuchsian.Realization D.moving.variation A) (b : Fin D.s → ℂ → Mat D.s),
      Fuchsian.Regular P A ∧ Fuchsian.LogarithmicEnds P A ∧
      (∀ x p, C.filtration x p = step D.moving.variation.label 1 p) ∧
      (∀ i, Fuchsian.Regular P (b i)) ∧ ∀ x u v,
        C.bracket (D.E.br ℂ) x u v = ∑ i, u i • ((b i (AffineLine.coord x)).mulVec v) := by
  obtain ⟨G,hG⟩ := D.moving.variation.exists_adapted_global (line_curve P)
  obtain ⟨b,hb,he⟩ := D.regular_bracket G
  exact ⟨G.connection,G.realization,b,G.regular,G.logarithmicEnds,G.adapted_filtration hG,hb,he⟩

end Variation.MonodromySplit
end
end ZilberPink.Coordinates

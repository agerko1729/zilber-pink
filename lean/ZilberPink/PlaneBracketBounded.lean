import ZilberPink.PlaneBracketReframe
import ZilberPink.FlagDegreeAdapted
import ZilberPink.GaugeLineMoving

/-! A common degree bound for the differential system and the bracket of the moving variation. -/

namespace ZilberPink.Coordinates.PlaneVariation

open PlaneFlag Fuchsian Matrix
noncomputable section

def operationBound (r m : ℕ) := m + 1 + 3*r*(3*m+2) + (r+2)*flagBound r m

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} (V : Variation M r) (hf : Curve M P f)

def Global.operationData {V : Variation M r} {hf : Curve M P f} (F : Global V hf) (J : Operation r) :
    FilteredLine.Data r := fun k => k.elim F.connection (fun i => F.transformed J (Pi.single i 1))

theorem exists_bounded_frame :
    ∃ F : Global V hf, F.Adapted ∧ ∀ J : Operation r, J.Flat V → ∀ k,
      ∃ N : PolMat r, DegreeLE N (operationBound r P.card) ∧
        ∀ t ∉ P, evaluate N t = poles P t • F.operationData J k t := by
  obtain ⟨D⟩ := (V.planeAtlas hf).exists_splitting
  obtain ⟨B,hb,hn,ha⟩ := bounded_adaptation D
  refine ⟨Global.reframe D.frame B hn,ha,fun J hJ k => ?_⟩
  cases k with
  | none =>
    obtain ⟨N,hN,he⟩ := Global.bounded_connection B hn D hb
    refine ⟨N,hN.mono ?_,he⟩
    unfold operationBound
    gcongr <;> omega
  | some i => exact Global.bounded_transformed B hn J D hb hJ i

end
end ZilberPink.Coordinates.PlaneVariation

namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates AffineLine PlaneVariation PlaneFlag
noncomputable section

variable {P : Finset ℂ} {n : ℕ} {V : Variation (model P) n} {z : Space P}
    (D : V.MonodromySplit (smooth P) z)

theorem presents_operationData (F : Global D.moving.variation (line_curve P)) (ha : F.Adapted) :
    Presents D D.moving.variation.label (F.operationData (D.E.adjointMap ℂ)) := by
  let J : Operation D.s := D.E.adjointMap ℂ
  refine ⟨?_,F.logarithmicEnds,F.realization,F.adapted_filtration ha,fun x u v => ?_⟩
  · rintro (_|i)
    · exact F.regular
    exact F.regular_transformed J _ D.flat_bracket
  have he : F.realization.C x (coord x) = (F.F (coord x))⁻¹ := by
    change F.C x (coord x) = _
    simpa only [line_coord] using F.C_self (coord x)
  rw [Realization.bracket,he,← D.E.adjoint_mulVec ℂ]
  exact J.transformed_sum _ u v

theorem exists_bounded_presentation :
    ∃ (A : Data D.s) (N : Option (Fin D.s) → PolMat D.s), Presents D D.moving.variation.label A ∧
      (∀ k, DegreeLE (N k) (operationBound D.s P.card)) ∧
      ∀ k t, t ∉ P → evaluate (N k) t = poles P t • A k t := by
  obtain ⟨F,ha,h⟩ := exists_bounded_frame D.moving.variation (line_curve P)
  choose N hn he using h (D.E.adjointMap ℂ) D.flat_bracket
  exact ⟨_,N,presents_operationData D F ha,hn,he⟩

end
end ZilberPink.Fuchsian.FilteredLine

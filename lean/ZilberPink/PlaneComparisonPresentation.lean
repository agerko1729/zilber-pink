import ZilberPink.PlaneComparisonReframe
import ZilberPink.PlaneBracketBounded

/-!
# A bounded adapted presentation with bounded horizontal comparisons

The same change of frame works for the connection, flat
bilinear operations and all global horizontal comparisons
with coefficient conjugates.
-/

namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates AffineLine PlaneVariation PlaneFlag
noncomputable section

def gaugeBound (r m : ℕ) := 2*r*(3*m+2) + (r+1)*flagBound r m

variable {P : Finset ℂ} {r : ℕ}

theorem exists_comparison_frame {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {f : ℂ → X} (V : Variation M r) (hf : Curve M P f) (hp : ∀ z ∈ P, IsAlgebraic ℚ z) :
    ∃ F : Global V hf, F.Adapted ∧ ComparisonBound P F.connection (gaugeBound r P.card) ∧
      ∀ J : Operation r, J.Flat V → ∃ N, Numerator P (F.operationData J) N ∧
        BoundedBy N (operationBound r P.card) := by
  obtain ⟨D⟩ := (V.planeAtlas hf).exists_splitting
  obtain ⟨B,hb,hn,ha⟩ := bounded_adaptation D
  let F := Global.reframe D.frame B hn
  refine ⟨F,ha,Global.comparison_reframe D hp hb hn,fun J hJ => ?_⟩
  have hk (k : Option (Fin r)) : ∃ N : PolMat r, DegreeLE N (operationBound r P.card) ∧
      ∀ t ∉ P, evaluate N t = poles P t • F.operationData J k t := by
    cases k with
    | none =>
      obtain ⟨N,hN,he⟩ := Global.bounded_connection B hn D hb
      refine ⟨N,hN.mono ?_,he⟩
      unfold operationBound
      gcongr <;> omega
    | some i => exact Global.bounded_transformed B hn J D hb hJ i
  choose N hN he using hk
  exact ⟨N,he,hN⟩

theorem exists_comparison_bound {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    ∃ (U : Data D.s) (N : Numerators D.s), Presents D D.moving.variation.label U ∧
      Numerator P U N ∧ BoundedBy N (operationBound D.s P.card) ∧
      ComparisonBound P (U none) (gaugeBound D.s P.card) := by
  obtain ⟨F,ha,hc,he⟩ := exists_comparison_frame D.moving.variation (line_curve P) hp
  obtain ⟨N,hn,hb⟩ := he (D.E.adjointMap ℂ) D.flat_bracket
  exact ⟨_,N,presents_operationData D F ha,hn,hb,hc⟩

end
end ZilberPink.Fuchsian.FilteredLine

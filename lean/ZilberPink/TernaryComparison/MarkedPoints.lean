import ZilberPink.TernaryComparison.LieAlgebras

/-!
# The point projector for rational ternary monodromy

The acting matrices are the local principal Galois sections on the
moving adjoint. For the frozen pair, both sections lie above the same
absolute Galois element and each acts on its own fiber.
`marked_comparison` and `frozen_comparison` include the degree of a
field supporting these sections. Neither result bounds the denominator
of the invariant projector.
-/

/-! ## The marked section preserves the point Hodge Lie projector -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine PathCover RiemannCover Matrix CurveAction Filter Set
open HalfTurns Arithmetic DyadicOrbit.MatrixRows
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {y : Space P}
    {D : V.MonodromySplit (smooth P) y}
    {J K : LieIdeal ℂ (D.movingLie ℂ)} {B C : Block D.s}
    {h : (identityCover P).projection.Arithmetic} {hy : (model P).AlgebraicPoint y}
    (S : IntegralExtension (h.galoisAction hy) (D.moving.variation.dyadicPi y))
    {b c : punctured P}
    (hb : (model P).AlgebraicPoint (mark b)) (hc : (model P).AlgebraicPoint (mark c))
    (U : (identityCover P).projection.MarkedPair (mark b) y (S.curveMark hb))
    (U' : (identityCover P).projection.MarkedPair (mark c) y (S.curveMark hc))
    (γ : Path ((model P).point (mark b)) ((model P).point y))
    (δ : Path ((model P).point (mark c)) ((model P).point y))
    (ι : ℚ_[2] →+* ℂ)

local notation "W" => D.moving.variation

theorem section_bracket {p : S.curveMark hb} (hp : p ∈ S.markFour hb U γ) :
    inComplex (S.localAction hb U γ) ι p ∈ D.E.bracketGroup :=
  GroupRigidity.monodromy_preserves_bracket (D.rebase (mark b)) (mark b)
    (Variation.FullMonodromyLie.generic_le (D.rebase (mark b)).fullLie (section_generic S hb U γ ι hp))

/-- Equivariance of rational Hodge maps on the point Lie subspace of the source. -/
theorem section_on_point (hT : TernaryIdeals D)
    {A : Mat D.s} (hrA : ∀ σ : ℂ ≃+* ℂ, A.map σ = A)
    (hA : WeightZeroMap A (W).label ((W).H (mark b) (mark b)) (W).label ((W).H (mark c) (mark c)))
    {p : S.curveMark hb} {q : S.curveMark hc}
    (hp : p ∈ S.markFour hb U γ) (hq : q ∈ S.markFour hc U' δ) (e : p.val = q.val)
    {v : Vec D.s} (hv : v ∈ pointCoordinates D (mark b)) :
    (inComplex (S.localAction hc U' δ) ι q).mulVec (A.mulVec v) =
      A.mulVec ((inComplex (S.localAction hb U γ) ι p).mulVec v) := by
  refine intertwines_on_point hT hrA hA (section_vectors S hb U γ ι hT hp)
    (section_vectors S hc U' δ ι hT hq) ?_ ?_ hv
  · intro J B _ hB
    exact (hB.rebase (mark b)).commute_projection (section_generic S hb U γ ι hp)
  · intro J K B C hJ hB hK hC R hR hh
    exact section_similitude S hb hc U U' γ δ ι hB hJ hC hK hR
      (hh.maps_step ((W).polarized _ _ ((W).covers _)).basis ((W).polarized _ _ ((W).covers _)).basis 1)
      hp hq e

theorem section_normalizer (hT : TernaryIdeals D)
    {p : S.curveMark hb} (hp : p ∈ S.markFour hb U γ) :
    inComplex (S.localAction hb U γ) ι p ∈ normalizer ((W).pointLieSpace (mark b)) := by
  apply point_normalizer_of_coordinates D (mark b) (section_bracket S hb U γ ι hp)
  obtain ⟨A, hA⟩ := pointCoordinates_projector D (mark b)
  intro v hv
  have hE := section_on_point S hb hb U U γ γ ι hT A.rational hA hp hp rfl hv
  rw [A.fixes v hv] at hE
  rw [hE]
  exact A.lands _

/-- The two elements must lie above the same absolute Galois automorphism.
Neither marked period map is required to be immersive. -/
theorem section_pair_normalizer (hT : TernaryIdeals D)
    {p : S.curveMark hb} {q : S.curveMark hc}
    (hp : p ∈ S.markFour hb U γ) (hq : q ∈ S.markFour hc U' δ) (e : p.val = q.val) :
    HodgeSum.block (inComplex (S.localAction hb U γ) ι p) (inComplex (S.localAction hc U' δ) ι q) ∈
      normalizer (((W).frozenPair (mark b)).pointLieSpace (mark c)) := by
  refine pair_normalizer D _ _ (section_bracket S hb U γ ι hp) (section_bracket S hc U' δ ι hq)
    ?_ ?_ ?_ ?_
  · exact fun {A} hr ht {v} hv => section_on_point S hb hb U U γ γ ι hT hr ht hp hp rfl hv
  · exact fun {A} hr ht {v} hv => section_on_point S hb hc U U' γ δ ι hT hr ht hp hq e hv
  · exact fun {A} hr ht {v} hv => section_on_point S hc hb U' U δ γ ι hT hr ht hq hp e.symm hv
  · exact fun {A} hr ht {v} hv => section_on_point S hc hc U' U' δ δ ι hT hr ht hq hq rfl hv

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## One arithmetic extension and comparison fields of linear degree -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine PathCover RiemannCover CurveAction Matrix DyadicOrbit.MatrixRows Set
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {y : Space P}
    (D : V.MonodromySplit (smooth P) y)
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hy : (model P).AlgebraicPoint y)
local notation "G" => PolynomialCover.projection (identityCover P)
local notation "galois" => PolynomialCover.arithmetic (identityCover P) hP
local notation "W" => D.moving.variation

private theorem coordinate_adjoin (b : punctured P) :
    IntermediateField.adjoin ℚ (range ((model P).chart 0 (mark b))) =
      IntermediateField.adjoin ℚ {b.val} := by
  rw [chart_zero]
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact one_mem _
    · exact IntermediateField.subset_adjoin ℚ _ (mem_singleton b.val)
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ rfl
  exact IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩

/-- One integral extension on the fixed lattice of the moving adjoint. At
each algebraic mark the comparison field works simultaneously for every
connecting path and every abstract embedding of the dyadic field. -/
theorem marked_comparison (hT : TernaryIdeals D) :
    ∃ (S : IntegralExtension ((galois).galoisAction hy) ((W).dyadicPi y))
      (s : (W).GenericMark y (whole (Space P))) (A : ℕ),
      (∀ d, Tensor.LineComparison S.atFour (W).weight (W).label s.frame d) ∧
      ∀ (b : punctured P) (hb : (model P).AlgebraicPoint (mark b)),
        ∃ (U : (G).MarkedPair (mark b) y (S.curveMark hb)) (L : IntermediateField ℚ Kbar),
          FiniteDimensional ℚ L ∧ (galois).chartField hb ≤ L ∧
          Module.finrank ℚ L ≤ A * (minpoly ℚ b.val).natDegree ∧
          ∀ γ : Path ((model P).point (mark b)) ((model P).point y),
            L.fixingSubgroup = (S.markFour hb U γ).map (S.curveMark hb).subtype ∧
            ∀ (ι : ℚ_[2] →+* ℂ) (p : S.curveMark hb), p.val ∈ L.fixingSubgroup →
              let X := inComplex (S.localAction hb U γ) ι p
              X ∈ normalizer ((W).pointLieSpace (mark b)) ∧
              (EndHodge.action (EndHodge.action X)).mulVec ((W).gradingVector (mark b)) =
                (W).gradingVector (mark b) := by
  have hf := ProjectiveModel.CurveProjection.Arithmetic.finiteTrace_ternary
    (A := LineProduct.base P) (galois) hy D hT
  obtain ⟨S, s, hs, h⟩ := (galois).moving_comparison hy D hf
  refine ⟨S, s, 4^(D.s*D.s) * S.curveGround.index, hs, fun b hb => ?_⟩
  obtain ⟨U, L, hL, hbL, he, hd⟩ := h (mark b) hb
  refine ⟨U, L, hL, hbL, ?_, fun γ => ⟨he γ, fun ι p hp => ?_⟩⟩
  · have ha := (galois).planePoint_algebraic hb
    change IsAlgebraic ℚ (planePoint ((G).f (mark b))).val at ha
    rw [identity_projection] at ha
    have ha' : IsIntegral ℚ b.val := ha.isIntegral
    rw [show (G).j = 0 from rfl, coordinate_adjoin, IntermediateField.adjoin.finrank ha'] at hd
    exact hd
  rw [he γ] at hp
  obtain ⟨u, hu, hup⟩ := hp
  have hp' : p ∈ S.markFour hb U γ := (Subtype.ext hup : u = p) ▸ hu
  have hz := section_normalizer S hb U γ ι hT hp'
  exact ⟨hz, (W).gradingVector_fixed (mark b) hz⟩

/-- The same extension works for every pair. For a fixed frozen point
the degree bound is linear in the degree of the varying point. -/
theorem frozen_comparison (hT : TernaryIdeals D) :
    ∃ (S : IntegralExtension ((galois).galoisAction hy) ((W).dyadicPi y)) (A : ℕ),
      ∀ (b c : punctured P) (hb : (model P).AlgebraicPoint (mark b)) (hc : (model P).AlgebraicPoint (mark c)),
        ∃ (U : (G).MarkedPair (mark b) y (S.curveMark hb)) (U' : (G).MarkedPair (mark c) y (S.curveMark hc))
          (L : IntermediateField ℚ Kbar),
          FiniteDimensional ℚ L ∧ (galois).chartField hb ⊔ (galois).chartField hc ≤ L ∧
          Module.finrank ℚ L ≤ A * (minpoly ℚ b.val).natDegree * (minpoly ℚ c.val).natDegree ∧
          ∀ (γ : Path ((model P).point (mark b)) ((model P).point y))
            (δ : Path ((model P).point (mark c)) ((model P).point y))
            (g : GalQ), g ∈ L.fixingSubgroup →
            ∃ (p : S.curveMark hb) (q : S.curveMark hc),
              p.val = g ∧ q.val = g ∧ p ∈ S.markFour hb U γ ∧ q ∈ S.markFour hc U' δ ∧
              ∀ (ι : ℚ_[2] →+* ℂ),
                let Z := HodgeSum.block (inComplex (S.localAction hb U γ) ι p) (inComplex (S.localAction hc U' δ) ι q)
                let F := (W).frozenPair (mark b)
                Z ∈ normalizer (F.pointLieSpace (mark c)) ∧
                Commute (EndHodge.action Z) (F.gradingProjector (mark c)).val := by
  obtain ⟨S, _, A, _, h⟩ := marked_comparison D hP hy hT
  refine ⟨S, A*A, fun b c hb hc => ?_⟩
  obtain ⟨U, L, hL, hbL, hd, he⟩ := h b hb
  obtain ⟨U', L', hL', hcL, hd', he'⟩ := h c hc
  haveI := hL
  haveI := hL'
  refine ⟨U, U', L⊔L', inferInstance, sup_le_sup hbL hcL, ?_, fun γ δ g hg => ?_⟩
  · calc
      _ ≤ Module.finrank ℚ L * Module.finrank ℚ L' := IntermediateField.finrank_sup_le L L'
      _ ≤ (A * (minpoly ℚ b.val).natDegree) * (A * (minpoly ℚ c.val).natDegree) := Nat.mul_le_mul hd hd'
      _ = _ := by ring
  have hh : g ∈ L.fixingSubgroup := fun t => hg ⟨t.val, (le_sup_left : L ≤ L ⊔ L') t.property⟩
  have hk : g ∈ L'.fixingSubgroup := fun t => hg ⟨t.val, (le_sup_right : L' ≤ L ⊔ L') t.property⟩
  rw [(he γ).1] at hh
  rw [(he' δ).1] at hk
  obtain ⟨p, hp, ep⟩ := hh
  obtain ⟨q, hq, eq⟩ := hk
  refine ⟨p, q, ep, eq, hp, hq, fun ι => ?_⟩
  have hz := section_pair_normalizer S hb hc U U' γ δ ι hT hp hq (ep.trans eq.symm)
  let F := (W).frozenPair (mark b)
  exact ⟨hz, GradingProjector.commute_normalizer (F.polarized _ _ (F.covers _)) (F.gradingProjector _) hz⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

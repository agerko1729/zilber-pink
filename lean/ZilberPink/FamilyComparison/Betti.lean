import ZilberPink.FamilyComparison.Envelopes
import ZilberPink.FamilyComparison.FieldAction
import ZilberPink.MeridianOrbitBetti
import ZilberPink.RelativeLineIndex
import ZilberPink.ScalarOrbitSpread
import ZilberPink.TubeEnvelopeDefs
import ZilberPink.TubeExceptionalMatch

/-!
# A necessary and sufficient trace test for Betti inclusion

The test uses automorphisms fixing the algebraic numbers, punctures and mark.
It concerns representations on fundamental groups. It supplies no horizontal flags.
-/

/-!
## Geometric character orbits at a generic parameter

Spreading the fiber inclusion gives a map into the tube with finite
index on fundamental groups. The chosen marking need not be arithmetic
-/

namespace ZilberPink.Coordinates.TubeModel

open Set Function Arithmetic Energy.Characters PathCover AffineLine ClosedFamily RelativeLine
noncomputable section

variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {q r : ℕ}
    {v : Fin q → RelativeLine.Site ht} {F : Family T.M.Points q}

private def baseProjection (v : Fin q → RelativeLine.Site ht) : RelativeLine.Map (stable v) ht where
  f y := y.val.fst
  regular := regular_base v
  equivariant σ y := by
    let k := T.M.stableOverAlgebraics_segre line.M ht AffineLine.stable
    have h := ((T.product line).M.sameCoordinates_restrictOpen (region_open v)).act_eq (stable v) k σ y
    exact congrArg ProjectiveModel.Product.fst (h.trans (T.M.act_segre line.M ht AffineLine.stable σ y.val))

variable (h : Presents v F) (t : T.M.Points) (hg : T.M.arithmeticClosure {T.M.value t} = univ)

include h hg in
theorem Presents.exists_faithful_comparison :
    ∃ (D : FaithfulSpread (plane (F.X t).P) (MeridianOrbit.center F t))
      (φ : D.total →* FundamentalGroup F.Tube (F.mark t)),
      φ.range.FiniteIndex ∧ (MeridianOrbit.split F t).conjugation.comp φ = D.splitExact.conjugation := by
  let A := plane (F.X t).P
  let z := MeridianOrbit.center F t
  let S := MeridianOrbit.split F t
  obtain ⟨K, g, he, hg', hi, ha⟩ := A.exists_equivariant_spread_map (obj v) (h.fiber_regular t) (stable v) z
  let u : C(K.S.M.Points, F.Tube) := ⟨h.homeo ∘ hg'.onPoints, h.homeo.continuous.comp hg'.onPoints.continuous⟩
  have hu (x : A.X) : u (K.S.M.point (K.i x)) = F.inclusion t (planePoint x) :=
    congrArg (fun a => h.homeo ((obj v).M.point a)) (congrFun hi x)
  let φ := FundamentalGroup.mapOfEq u (show u (K.S.M.point (K.i z)) = F.mark t from hu z)
  have hf (a : A.M.Loops z) : φ (K.fiberLoops a) = MeridianOrbit.inclusion F t a := by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (.mk γ) = a at hγ
    subst a
    change φ (.fromPath (.mk (γ.map K.regular_i.onPoints.continuous))) = _
    simp only [φ, FundamentalGroup.mapOfEq_apply]
    exact congrArg (fun p : Path (F.mark t) (F.mark t) => FundamentalGroup.fromPath (.mk p))
      (Path.ext (funext fun s => hu (A.M.value (γ s))))
  let D : FaithfulSpread A z := ⟨K, he, fun a b hab => S.faithful ((hf a).symm.trans ((congrArg φ hab).trans (hf b)))⟩
  let p := (baseProjection v).comp (show RelativeLine.Map K.stableS (stable v) from ⟨g, hg', ha⟩)
  have hp : p.f (K.i z) = T.M.value t := congrArg (baseProjection v).f (congrFun hi z)
  have hd : DenseRange p.f := p.dominant (z := K.i z) (by rw [hp, hg])
  have hind : ((F.projLoops t).comp φ).range.FiniteIndex := by
    have hb : p.regular.onPoints (K.S.M.point (K.i z)) = t := congrArg T.M.point hp
    have heq : (F.projLoops t).comp φ = FundamentalGroup.mapOfEq p.regular.onPoints hb := by
      apply MonoidHom.ext
      intro a
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
      change FundamentalGroup.fromPath (.mk γ) = a at hγ
      subst a
      simp only [MonoidHom.comp_apply, φ, FundamentalGroup.mapOfEq_apply]
      exact (FundamentalGroup.mapOfEq_apply p.regular.onPoints hb γ).symm
    rw [heq]
    exact based_finiteIndex p.regular.onPoints _ (p.regular.finiteIndex_of_denseRange hd _)
  refine ⟨D, φ, finiteIndex_of_extensions φ _ _ _ (MonoidHom.id (A.M.Loops z)) S.split S.exact_range
    (fun a => ⟨_, hf a⟩) hind (by rw [MonoidHom.range_eq_top.mpr surjective_id]; infer_instance), ?_⟩
  ext a b
  apply S.faithful
  change MeridianOrbit.inclusion F t (S.conjugation (φ a) b) = MeridianOrbit.inclusion F t (D.splitExact.conjugation a b)
  rw [S.conjugation_val,← hf (D.splitExact.conjugation a b), D.splitExact.conjugation_val, map_mul, map_mul, map_inv, hf]

include h hg in
theorem Presents.finite_iff_stableBetti (V : Variation (model (F.X t).P) r) (y : Space (F.X t).P) :
    F.FiniteHodgeOrbit t V ↔ V.StableBetti (A := plane (F.X t).P) y := by
  refine ⟨fun hf => (MeridianOrbit.stable_of_finite h t V hf).change_point y, fun hs => ?_⟩
  obtain ⟨D, φ, hφ, he⟩ := h.exists_faithful_comparison t hg
  apply MeridianOrbit.orbit_of_model
  apply (finite_traceOrbit_iff_pull _ _ φ hφ).mpr
  rw [he]
  let z := MeridianOrbit.center F t
  let f := fun a => (V.integerPiMatrices z a).trace
  have hm : matrixTrace (FaithfulSpread.matrices (A := plane (F.X t).P) (z := z) V ℚ) = (Int.castRingHom ℚ) ∘ f :=
    funext fun a => (AddMonoidHom.map_trace (Int.castRingHom ℚ) _).symm
  have hf := (D.finite_iff_stableBetti V y).mpr hs
  rw [FaithfulSpread.FiniteTraceOrbit, hm] at hf
  exact (ScalarOrbit.map_orbit D.splitExact.conjugation (Int.castRingHom ℚ) Int.cast_injective f).1.mp hf

theorem Envelope.finite_iff_stableBetti {P : Finset ℂ} {w : ℂ} (D : Envelope P w)
    (V : Variation (model (D.F.X D.b).P) r) (y : Space (D.F.X D.b).P) :
    D.F.FiniteHodgeOrbit D.b V ↔ V.StableBetti (A := plane (D.F.X D.b).P) y :=
  D.presents.finite_iff_stableBetti D.b D.generic V y

end
end ZilberPink.Coordinates.TubeModel

/-!
## Betti inclusion from a finite dyadic character orbit

The inclusion concerns the entire monodromy representation.
The ambient representation carries no asserted Hodge filtration
-/

namespace ZilberPink.Coordinates.AffineLine

open Arithmetic RiemannCover TubeModel ClosedFamily
noncomputable section

variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (x : Space P)

/-- Finiteness at any one mark suffices. The stable model can be obtained
from an arithmetic envelope with a constant algebraic mark. -/
theorem stableBetti_of_complex_orbit
    (hf : (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite)
    (y : Space P) : V.StableBetti (A := plane P) y := by
  obtain ⟨w, hw,⟨D⟩⟩ := envelope_nonempty P
  have h : ∀ (U : Variation (model (D.F.X D.b).P) r) (a : Space (D.F.X D.b).P),
      (traceOrbit (complexAction a) (matrixTrace (U.dyadicPi a))).Finite →
        U.StableBetti (A := plane (D.F.X D.b).P) a := by
    intro U a ha
    have ht := finite_complex_change U a (RiemannCover.mark (D.F.X D.b).w) ha
    have ho := ((D.realizesTransport hw).orbit_bound D.F D.b U ht).1
    exact (MeridianOrbit.stable_of_finite D.presents D.b U ho).change_point a
  rw [D.center] at h
  exact (h V x hf).change_point y

/-- In each faithful spread the integral inclusion has an integral left
inverse. Equivariance of that inverse is not required. -/
theorem spread_of_complex_orbit
    (hf : (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite)
    {y : Space P} (D : FaithfulSpread (plane P) y) :
    D.FiniteTraceOrbit V ∧ D.HasPrimitiveInclusion V := by
  have h := (D.finite_iff_stableBetti V y).mpr (stableBetti_of_complex_orbit V x hf y)
  exact ⟨h,(D.finite_iff_primitive V).mp h⟩

open Fuchsian.SpinSquare

theorem stableBetti_small (h : r ≤ 3 ∨ V.monodromyDimension x ≤ 5)
    (y : Space P) : V.StableBetti (A := plane P) y :=
  stableBetti_of_complex_orbit V x (h.elim (complex_orbit_le_three x V) (complex_orbit_dimension_le_five x V)) y

theorem spread_small (h : r ≤ 3 ∨ V.monodromyDimension x ≤ 5)
    {y : Space P} (D : FaithfulSpread (plane P) y) :
    D.FiniteTraceOrbit V ∧ D.HasPrimitiveInclusion V :=
  spread_of_complex_orbit V x (h.elim (complex_orbit_le_three x V) (complex_orbit_dimension_le_five x V)) D

end
end ZilberPink.Coordinates.AffineLine

/-!
## The trace criterion for an inclusion in a Betti representation on a stable base
-/

namespace ZilberPink.Coordinates.AffineLine
open Energy.Characters TubeModel ClosedFamily Arithmetic RiemannCover
noncomputable section
variable {P : Finset ℂ} {r : ℕ}

private theorem stableBetti_iff_algebraic_mark (V : Variation (model P) r) (x : PathCover.punctured P)
    (hx : IsAlgebraic ℚ x.val) (y : Space P) :
    V.StableBetti (A := plane P) y ↔ ((fun f => RiemannCover.character V x ∘ f) '' coefficientActions x P).Finite := by
  obtain ⟨D, hD⟩ := exists_action_envelope P hx x.property
  let z := (D.F.X D.b).w
  have h : ∀ (W : Variation (model (D.F.X D.b).P) r) (a : Space (D.F.X D.b).P)
      (t : PathCover.punctured (D.F.X D.b).P), t.val = x.val →
      (W.StableBetti (A := plane (D.F.X D.b).P) a ↔
        ((fun f => RiemannCover.character W t ∘ f) '' coefficientActions t P).Finite) := by
    intro W a t ht
    have he : t = z := Subtype.ext (ht.trans (D.mark D.b).symm)
    rw [he,← D.finite_iff_stableBetti W a]
    exact (D.F.finite_iff_coefficient_orbit D.b W hD).1
  rw [D.center] at h
  exact h V y x rfl

/-- This condition fixes every algebraic number as well as the mark
and the punctures. The field action can be smaller than the full marked
complex action. -/
theorem stableBetti_iff_coefficient_orbit (V : Variation (model P) r) (x : PathCover.punctured P) (y : Space P) :
    V.StableBetti (A := plane P) y ↔ (coefficientOrbit V x).Finite := by
  obtain ⟨u, hn, hu⟩ := Specialization.algebraic_near x.val ((PathCover.isOpen_punctured P).mem_nhds x.property)
  let t : PathCover.punctured P := ⟨u, hn⟩
  exact (stableBetti_iff_algebraic_mark V t hu y).trans
    ⟨finite_coefficient_change V t x, finite_coefficient_change V x t⟩

theorem primitive_iff_coefficient_orbit (V : Variation (model P) r) (x : PathCover.punctured P)
    {y : Space P} (D : FaithfulSpread (plane P) y) :
    D.HasPrimitiveInclusion V ↔ (coefficientOrbit V x).Finite :=
  (D.finite_iff_primitive V).symm.trans ((D.finite_iff_stableBetti V y).trans (stableBetti_iff_coefficient_orbit V x y))

end
end ZilberPink.Coordinates.AffineLine

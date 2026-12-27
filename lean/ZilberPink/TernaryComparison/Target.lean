import ZilberPink.FilteredLie.Curves
import ZilberPink.TubeInductionConclusion
import ZilberPink.SpinProductRepresented
import ZilberPink.TannakianVariation
import ZilberPink.PunctureAlignPersistent
import ZilberPink.PermutedSpinSystem
import ZilberPink.QuadraticSlicePoles
import ZilberPink.QuadraticSliceMonodromy
import ZilberPink.TernaryRigidity.Orbits
import ZilberPink.TernaryDescent.Tests
import ZilberPink.ArithmeticMatchBound

/-!
# Rational ternary ideals from a family of quotient maps

It suffices that the quotients are respected on a finite-index
subgroup of ordinary loops and take values in the vertical
algebraic monodromy group.
-/

namespace ZilberPink.Coordinates

open Set Matrix Module Fuchsian SpinSquare Dimension
open private SmallMaps SmallMaps.ternary from ZilberPink.FilteredLie.Gluing
noncomputable section

variable {A B : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation B.M s}
    {x : A.X} {y : B.X}

private theorem smallMaps_of_projections {ι : Type} (R : ι → MTQuotient s r)
    (hr : ∀ v, (∀ i, (R i).q.mulVec v = 0) → v = 0)
    (hm : ∀ i T, T ∈ lie (W.algebraicMonodromy y) →
      (R i).Respects T ∧ (R i).l T ∈ lie (V.algebraicMonodromy x))
    (h : SmallMaps (S := A) V x) : SmallMaps (S := B) W y := by
  intro T hT hn
  obtain ⟨i, hi⟩ : ∃ i, (R i).l T ≠ 0 := by
    by_contra! hh
    apply hn
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [zero_mulVec]
    apply hr
    intro i
    rw [mulVec_mulVec, (hm i T hT).1, hh, Matrix.zero_mul, zero_mulVec]
  let Q := R i
  obtain ⟨n, f, h₁, h₂, h₃, h₄⟩ := h _ (hm i T hT).2 hi
  refine ⟨n, f.comp Q.l, h₁, ?_, ?_, ?_⟩
  · rw [Submodule.map_comp]
    apply le_trans _ h₂
    apply Submodule.finrank_mono
    apply Submodule.map_mono
    rintro _ ⟨Z, hZ, rfl⟩
    exact (hm i Z hZ).2
  · intro σ X
    simp only [LinearMap.comp_apply, Q.l_map, h₃]
  intro X hX Y hY
  rw [LinearMap.comp_apply, map_sub Q.l, Q.l_mul (hm i X hX).1, Q.l_mul (hm i Y hY).1]
  exact h₄ _ (hm i X hX).2 _ (hm i Y hY).2

private theorem smallMaps_change {z : A.X} (h : SmallMaps (S := A) V z) :
    SmallMaps (S := A) V x := by
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point x) (A.M.point z)
  let e := V.transportChange γ
  apply smallMaps_of_projections (fun _ : Unit => MTQuotient.ofChange e) _ _ h
  · intro v hv
    exact e.flatEquiv.injective ((hv ()).trans (map_zero e.flatEquiv).symm)
  · intro _ T hT
    refine ⟨?_, e.maps_lie (V.transport_maps_algebraicMonodromy γ) hT⟩
    change e.l * T = e.l * T * e.v * e.l
    rw [mul_assoc, e.vl, mul_one]

private theorem smallMaps_moving (E : V.MonodromySplit A.smooth x)
    (h : TernaryIdeals (A := A) E) : SmallMaps (S := A) E.moving.variation x := by
  let U := E.moving.variation
  obtain ⟨z, _, hz⟩ := (U.group_isGreatest (whole A.X)).1
  apply smallMaps_change (z := z)
  let H := lieSpace (U.rational_algebraicMonodromy z)
  have hU := (U.polarized z z (U.covers z)).basis
  have hp : H ≤ U.pointLieSpace z := by
    intro X hX
    have ht : X ∈ lie (U.genericGroup z) := U.lie_algebraicMonodromy_le A.smooth z hX
    rw [U.genericGroup_eq_of_max A.smooth hz] at ht
    exact ht
  obtain ⟨n, P, hP⟩ := h.local_splittings
  obtain ⟨F, hF⟩ := hP z
  have hs := hF.self.1
  have hc (j) : (P j).Compatible 0 U.label (U.H z z) (F z j).label (F z j).H := hs.proj j
  intro X hX hn
  obtain ⟨j, hj⟩ : ∃ j, (P j).l X ≠ 0 := by
    by_contra! hh
    apply hn
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    have hi (j) : (P j).q.mulVec (X.mulVec v) = 0 := by
      rw [mulVec_mulVec, (hc j).respects_lie hU (hp hX), hh, Matrix.zero_mul, zero_mulVec]
    rw [zero_mulVec, ← one_mulVec (X.mulVec v), ← hs.total, sum_mulVec]
    simp only [← mulVec_mulVec, hi, mulVec_zero, Finset.sum_const_zero]
  let L := P j
  have hL := hc j
  have hr {Y} (hy : Y ∈ H) : L.Respects Y := hL.respects_lie hU (hp hy)
  refine ⟨3, L.l, hj, ?_, L.l_map, ?_⟩
  · have ht : H.map L.l ≤ Joint.L (F z j).polarized := by
      rw [← show (U.pointLieSpace z).map L.l = Joint.L (F z j).polarized from
        hL.map_lieSpace hU (F z j).polarized.basis]
      exact Submodule.map_mono hp
    exact (Submodule.finrank_mono (ht.trans (Joint.lie_skew _))).trans (Joint.skew_bound (F z j).polarized)
  · intro Y hy Z hz
    rw [map_sub, L.l_mul (hr hy), L.l_mul (hr hz)]

theorem ternary_of_quotients (E : V.MonodromySplit A.smooth x) (h : TernaryIdeals (A := A) E)
    (D : W.MonodromySplit B.smooth y) {ι : Type} (R : ι → MTQuotient s E.s)
    (hr : ∀ v, (∀ i, (R i).q.mulVec v = 0) → v = 0)
    (L : Subgroup (B.M.Loops y)) [L.FiniteIndex]
    (hl : ∀ g ∈ L, ∀ i, ∃ Z ∈ E.moving.variation.algebraicMonodromy x,
      (R i).q * W.piMatrices _ g = Z * (R i).q) : TernaryIdeals (A := B) D := by
  apply SmallMaps.ternary _ D
  apply smallMaps_of_projections R hr _ (smallMaps_moving E h)
  intro i T hT
  let P := R i
  let G := E.moving.variation.algebraicMonodromy x
  let K := {g : Mat s | g.det ≠ 0 ∧ P.Respects g ∧ P.l g ∈ G}
  have hK : RationalGroup K := P.rational_preimage (E.moving.variation.rational_algebraicMonodromy x)
  have hle : lie (W.algebraicMonodromy y) ⊆ lie K := by
    apply lie_matrixClosure_subset hK (W.index_loopChange y L)
    rintro _ ⟨⟨g, hg, rfl⟩, _⟩
    obtain ⟨Z, hZ, he⟩ := hl g hg i
    have eq : W.piMatrices _ g = (W.loopChange y g).l := by
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
      change FundamentalGroup.fromPath (.mk γ) = g at hγ
      subst g
      rfl
    rw [eq] at he
    change (W.loopChange y g).l.det ≠ 0 ∧ P.Respects _ ∧ P.l _ ∈ G
    rw [MTQuotient.Respects, P.l_eq he]
    exact ⟨(W.loopChange y g).det_left_ne_zero, he, hZ⟩
  exact ⟨P.respects_lie_of_forall (fun _ hg => hg.2.1) (hle hT),
    P.maps_lie_of_mapsTo (fun _ hg => hg.2.2) (hle hT)⟩

end
end ZilberPink.Coordinates

/-!
## Rational ternary ideals under induction

On the normal core, the cosets are fixed. Projection to each
coset followed by undoing the rational lattice change gives
a separating family of quotients.
-/

namespace ZilberPink.Coordinates.DeckFiltration

open Set Function Arithmetic DirectImage Fuchsian SpinSquare Dimension
noncomputable section

variable {A B : ModelObj} {z : A.X} {x : B.X} {r : ℕ} {U : Variation B.M r}
    (E : U.MonodromySplit B.smooth x) {w : ℤ} {a : Fin E.s → ℤ} {Q : Square ℚ E.s}
    (D : DeckFiltration A z w a Q) {H : Subgroup (A.M.Loops z)} [H.FiniteIndex]
    {ρ : H →* Square ℚ E.s}

private theorem ternary_induced (hE : TernaryIdeals (A := B) E) (F : CosetFrames H)
    (L : IntegralRepresentation ρ) (V : Variation A.M (F.q * E.s))
    (hV : V.integerPiMatrices z = F.induce L.σ)
    (hm : ∀ g, (ρ g).map (algebraMap ℚ ℂ) ∈ E.moving.variation.algebraicMonodromy x) :
    SpinProduct.HasTernaryIdeals (B := A) V := by
  obtain ⟨K⟩ := V.exists_monodromySplit_smooth A.smooth z
  let P := fun i : Fin F.q => projection (r := E.s) i
  let R := fun i => (MTQuotient.ofChange L.e.reverse).comp (P i)
  have hr (v : Vec (F.q * E.s)) (hv : ∀ i, (R i).q.mulVec v = 0) : v = 0 := by
    refine slot_ext fun i => ?_
    have hi := hv i
    change (L.e.v * (P i).q).mulVec v = 0 at hi
    rw [← Matrix.mulVec_mulVec] at hi
    have hj : (P i).q.mulVec v = 0 := L.e.reverse.flatEquiv.injective
      (hi.trans (map_zero L.e.reverse.flatEquiv).symm)
    rw [show P i = projection i from rfl, projection, MTQuotient.byIndex_mulVec] at hj
    exact hj
  refine ⟨z, K, ternary_of_quotients E hE K R hr H.normalCore ?_⟩
  intro g hg i
  have hi : F.perm g i = i := by
    apply F.coset.injective
    rw [F.coset_perm, ← F.represents]
    change QuotientGroup.mk (g⁻¹ * F.rep i) = (QuotientGroup.mk (F.rep i) : _ ⧸ H)
    apply QuotientGroup.eq.mpr
    simpa only [mul_inv_rev, inv_inv] using hg (F.rep i)⁻¹
  let b := F.entry g i
  have hp : (P i).q * V.piMatrices _ g = (L.σ b).map (Int.castRingHom ℂ) * (P i).q := by
    rw [← V.integerPiMatrices_cast, hV]
    change (P i).q * (blocks (F.perm g) (fun j => L.σ (F.entry g j))).map (Int.castRingHom ℂ) = _
    rw [blocks_map]
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, show P i = projection i from rfl,
      projection, MTQuotient.byIndex_mulVec, MTQuotient.byIndex_mulVec]
    have he := slot_blocks (F.perm g) (fun j => (L.σ (F.entry g j)).map (Int.castRingHom ℂ)) v i
    rw [hi] at he
    exact he
  refine ⟨_, hm b, ?_⟩
  change (L.e.v * (P i).q) * V.piMatrices _ g = (ρ b).map (algebraMap ℚ ℂ) * (L.e.v * (P i).q)
  rw [Matrix.mul_assoc, hp, L.compares, RationalChange.act]
  simp only [← Matrix.mul_assoc, L.e.vl, Matrix.one_mul]

theorem exists_induced_ternary (hE : TernaryIdeals (A := B) E) (h : D.RationalAction ρ)
    (L : IntegralRepresentation ρ)
    (hm : ∀ g, (ρ g).map (algebraMap ℚ ℂ) ∈ E.moving.variation.algebraicMonodromy x) :
    ∃ (W : WeightedVariation A.M w) (T : Matrix (Fin W.r) (Fin E.s) ℂ),
      SpinProduct.HasTernaryIdeals (B := A) W.V ∧ W.r = H.index * E.s ∧
      Injective T.mulVec ∧ ∀ g : H, W.V.piMatrices (A.M.point z) g.val * T = T * (ρ g).map (algebraMap ℚ ℂ) := by
  letI := A.M.pathConnected_points
  obtain ⟨S⟩ := PathCover.exists_deckSections (A.M.point z) (TraceBound.base_hasBasis A.smooth)
  obtain ⟨F⟩ := exists_cosetFrames H
  let K := (D.change L.e).induced F
  let V := K.variation (F.induce L.σ) (D.induced_action F h L) S
  let W : WeightedVariation A.M w := ⟨_, V, rfl⟩
  let T : Matrix (Fin (F.q * E.s)) (Fin E.s) ℂ := insertAt F.ref * L.e.l
  have hi : F.q = H.index := by
    change F.q = Nat.card (_ ⧸ H)
    rw [← Nat.card_congr F.coset, Nat.card_fin]
  have hT := ternary_induced E hE F L V (K.integerPi_eq _ _ _) hm
  refine ⟨W, T, hT, congrArg (fun k => k * E.s) hi, ?_, ?_⟩
  · intro x y he
    change (insertAt F.ref * L.e.l).mulVec x = (insertAt F.ref * L.e.l).mulVec y at he
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at he
    have hj := congrArg L.e.v.mulVec (insertAt_injective F.ref he)
    simpa only [Matrix.mulVec_mulVec, L.e.vl, Matrix.one_mulVec] using hj
  intro g
  have hr : V.integerPiMatrices z = F.induce L.σ := K.integerPi_eq _ _ _
  have hh := congrArg (fun T : Matrix (Fin (F.q * E.s)) (Fin E.s) ℤ => T.map (Int.castRingHom ℂ)) (F.induce_ref L.σ g)
  dsimp only at hh
  rw [Matrix.map_mul, Matrix.map_mul, insertAt_map, L.compares] at hh
  change V.piMatrices (A.M.point z) g.val * (insertAt F.ref * L.e.l) =
    (insertAt F.ref * L.e.l) * (ρ g).map (algebraMap ℚ ℂ)
  rw [← V.integerPiMatrices_cast, hr, ← Matrix.mul_assoc, hh, RationalChange.act]
  simp only [Matrix.mul_assoc, L.e.vl, Matrix.mul_one]

end
end ZilberPink.Coordinates.DeckFiltration

/-!
## The lift acts inside the original algebraic monodromy

The defining equations are rational, so they can be tested
directly on the rational closure of the vertical action.
-/

namespace ZilberPink.Energy.Characters.Family.VerticalLift

open Set Coordinates PathCover AffineLine Arithmetic
noncomputable section

variable {B : Type} [TopologicalSpace B] {q r : ℕ} {F : Family B q} {x : B}
    {V : Variation (model (F.X x).P) r}
    {E : V.MonodromySplit (smooth _) (ClosedFamily.mark (F.X x).w)}
    (L : F.VerticalLift x V E)

theorem act_monodromy (g : L.H) :
    L.act g ∈ E.moving.variation.algebraicMonodromy (ClosedFamily.mark (F.X x).w) := by
  let U := E.moving.variation
  let z := ClosedFamily.mark (F.X x).w
  let f := algebraMap ℚ ℂ
  obtain ⟨P, hP⟩ := (U.rational_algebraicMonodromy z).equations
  change L.act g ∈ U.algebraicMonodromy z
  rw [hP]
  refine ⟨L.act_det g, fun p hp => ?_⟩
  let a := MvPolynomial.rename (finProdFinEquiv : Fin E.s × Fin E.s ≃ _) p
  have ev (A : Arithmetic.Square ℚ E.s) :
      MvPolynomial.eval₂ f (fun ij => (A.map f) ij.1 ij.2) p =
        f (MvPolynomial.eval (entries A) a) := by
    rw [show a = MvPolynomial.rename finProdFinEquiv p from rfl, MvPolynomial.eval_rename,
      MvPolynomial.eval₂_comp]
    congr 1
    funext ij
    simp only [Function.comp_apply, entries, Equiv.symm_apply_apply, Matrix.map_apply]
  change MvPolynomial.eval₂ f (fun ij => ((L.extension.matrixAction g).map f) ij.1 ij.2) p = 0
  rw [ev, ← map_zero f]
  apply congrArg f
  apply inClosure_iff_entries.mp (L.geometric g) a
  rintro _ ⟨u, rfl⟩
  obtain ⟨c, rfl⟩ := (F.splitExact x).kernelEquiv.surjective u
  have hv := U.piMatrices_mem_algebraicMonodromy (ClosedFamily.onClassical (F.X x).w c)
  rw [hP] at hv
  apply f.injective
  rw [map_zero, ← ev, F.rational_loop]
  exact hv.2 p hp

end
end ZilberPink.Energy.Characters.Family.VerticalLift

/-!
## Arithmetic loop realizations with rational ternary targets
-/

namespace ZilberPink.Energy.Characters.Family.VerticalLift

open Function Set Coordinates PathCover TubeModel
noncomputable section

variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {q r : ℕ} {v : Fin q → RelativeLine.Site ht}
    {F : Family T.M.Points q} {x : T.M.Points} {V : Variation (AffineLine.model (F.X x).P) r}
    {J : V.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark (F.X x).w)}
    (L : F.VerticalLift x V J) (h : Presents v F)

theorem exists_ternary_inclusion
    (htJ : Fuchsian.SpinSquare.Dimension.TernaryIdeals (A := ClosedFamily.plane (F.X x).P) J)
    (hf : L.HasFlags h) :
    ∃ (W : WeightedVariation (obj v).M 0) (A : Matrix (Fin W.r) (Fin J.s) ℂ),
      SpinProduct.HasTernaryIdeals (B := obj v) W.V ∧ W.r = L.H.index * J.s ∧ Injective A.mulVec ∧ ∀ g : (AffineLine.model (F.X x).P).Loops (ClosedFamily.mark (F.X x).w),
        (W.V.pullback (h.fiber_regular x)).piMatrices _ g * A = A * J.moving.variation.piMatrices _ g := by
  letI : (L.subgroup h).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, L.index_subgroup h]
    exact Subgroup.finiteIndex_iff.mp L.finite
  obtain ⟨D, hD⟩ := hf
  let ρ := L.extension.matrixAction.comp (L.intoTube h)
  let R : IntegralRepresentation ρ :=
    ⟨L.marking.e, L.marking.σ.comp (L.intoTube h), fun g => L.marking.compares _⟩
  have hρ : D.RationalAction ρ := fun g => ⟨L.isometry _, hD g⟩
  obtain ⟨W, A, htW, hr, hi, hA⟩ := DeckFiltration.exists_induced_ternary
    (B := ClosedFamily.plane (F.X x).P) J D htJ hρ R (fun g => L.act_monodromy (L.intoTube h g))
  rw [L.index_subgroup h] at hr
  refine ⟨W, A, htW, hr, hi, fun g => ?_⟩
  let z := ClosedFamily.mark (F.X x).w
  obtain ⟨u, hu⟩ := ClosedFamily.onto_classical g
  let a := (h.fiber_regular x).loops z g
  have he : tubeLoops h a = F.vertical x u := by
    rw [show a = (h.fiber_regular x).loops z (ClosedFamily.onClassical (F.X x).w u) from congrArg _ hu.symm]
    exact tubeLoops_vertical h u
  let b : L.subgroup h := ⟨a, (show tubeLoops h a ∈ L.H from he.symm ▸ (L.incl u).property)⟩
  have hb : L.intoTube h b = L.incl u := Subtype.ext he
  have hm : (ρ b).map (algebraMap ℚ ℂ) = J.moving.variation.piMatrices _ g := by
    change L.act (L.intoTube h b) = _
    rw [hb, L.act_incl, ← hu]
    rfl
  rw [W.V.piMatrices_pullback (h.fiber_regular x), ← hm]
  exact hA b

theorem exists_ternary_realization
    (htJ : Fuchsian.SpinSquare.Dimension.TernaryIdeals (A := ClosedFamily.plane (F.X x).P) J)
    (hf : L.HasFlags h) :
    ∃ R : V.MovingLoopRealization (AffineLine.smooth _),
      SpinProduct.HasTernaryIdeals (B := R.B) R.W.V ∧ R.C = ClosedFamily.plane (F.X x).P ∧ R.B = obj v ∧ R.W.r = L.H.index * J.s := by
  let B := ClosedFamily.plane (F.X x).P
  let z := ClosedFamily.mark (F.X x).w
  obtain ⟨W, A, htW, hr, hi, hA⟩ := L.exists_ternary_inclusion h htJ hf
  have hc : IsCoveringMap B.M.regular_id.onPoints := by
    apply PathCover.covering_clopen
    · exact Topology.IsEmbedding.id
    change IsClopen (range id)
    rw [range_id]
    exact isClopen_univ
  have hd (γ : Path (B.M.point z) (B.M.point z)) :
      ((W.V.pullback (h.fiber_regular x)).transportChange γ).l * A =
        A * ((J.moving.variation.pullback B.M.regular_id).transportChange γ).l := by
    let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
    change (W.V.pullback (h.fiber_regular x)).piMatrices _ g * A =
      A * (J.moving.variation.pullback B.M.regular_id).piMatrices _ g
    rw [J.moving.variation.piMatrices_pullback B.M.regular_id]
    exact hA g
  obtain ⟨K, hK⟩ := (W.V.pullback (h.fiber_regular x)).exists_loopMap_of_injective
    (J.moving.variation.pullback B.M.regular_id) z A hi hd
  let R : V.MovingLoopRealization (AffineLine.smooth _) :=
    ⟨B, id, B.M.regular_id, hc, Function.surjective_id, fun y => finite_singleton y, z, J,
      obj v, stable v, W, h.fiber x, h.fiber_regular x, K, hK⟩
  exact ⟨R, htW, rfl, rfl, hr⟩

end
end ZilberPink.Energy.Characters.Family.VerticalLift

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

open PathCover Fuchsian Fuchsian.Infinitesimal Equations.Filtered Family
open Fuchsian.SpinSquare.Dimension
open private eq_plane from ZilberPink.PunctureAlignPersistent

theorem ternary_realization_of_motion {r : ℕ} {P : Finset ℂ} {x : punctured P}
    (hx : IsAlgebraic ℚ x.val) {U : Variation (AffineLine.model P) r}
    (E : U.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark x))
    (hE : TernaryIdeals (A := ClosedFamily.plane P) E)
    (h : MotionAligns E.moving.variation x) :
    ∃ R : U.MovingLoopRealization (AffineLine.smooth P), SpinProduct.HasTernaryIdeals (B := R.B) R.W.V := by
  obtain ⟨A⟩ := exists_envelope P hx x.property
  let H := fun X : Plane => ∀ (W : Variation (AffineLine.model X.P) r)
    (B : W.MonodromySplit (AffineLine.smooth X.P) (ClosedFamily.mark X.w)),
      TernaryIdeals (A := ClosedFamily.plane X.P) B → MotionAligns B.moving.variation X.w →
        ∃ R : W.MovingLoopRealization (AffineLine.smooth X.P), SpinProduct.HasTernaryIdeals (B := R.B) R.W.V
  have ht : H (A.F.X A.b) := by
    intro W B hT hB
    have m := A.persistent_of_motion hx B hB
    obtain ⟨L⟩ := m.lift
    obtain ⟨R, hR, _⟩ := L.exists_ternary_realization A.presents hT (L.hasFlags_of_persistent A.presents A.hj A.hp m)
    exact ⟨R, hR⟩
  rw [eq_plane _ x A.center (A.mark A.b)] at ht
  exact ht U E hE h

end TubeModel
end
end ZilberPink.Coordinates

/-!
## Arithmetic matches with full rational ternary targets

The target may depend on the source point. Fix the source, target
base and target rank. Among targets with full monodromy Lie
algebra only finitely many sets of matched source points occur.
-/

namespace ZilberPink.Coordinates

open Function Set WeightedVariation Fuchsian Fuchsian.SpinSquare SpinProduct
noncomputable section

namespace WeightedVariation

variable {A : ModelObj} (V : WeightedVariation A.M 0)

def ternaryMatchSets : Set (Set A.X) :=
  {S | ∃ (B : ModelObj) (W : WeightedVariation B.M 0),
    B.M.StableOverAlgebraics ∧ FullTernary (A := B) W.V ∧ V.matchedPoints W = S}

theorem countable_ternaryMatchSets : (V.ternaryMatchSets (A := A)).Countable := by
  let H := ⋃ i, ⋃ r, V.fullMatchSets (ArithmeticBase.obj i) r
  have hH : H.Countable := countable_iUnion fun _ => countable_iUnion fun _ =>
    (V.finite_fullMatchSets _ _).countable
  apply hH.mono
  rintro _ ⟨B, W, hb, ht, rfl⟩
  obtain ⟨i, ⟨F⟩⟩ := ArithmeticBase.exists_iso B hb
  let U := pullback F.inverse W
  obtain ⟨x, _, _, hu⟩ := ht.pull_iso F
  refine mem_iUnion₂.mpr ⟨i, U.r, U.V, U.weight, x, hu, ?_⟩
  ext a
  exact ⟨fun ⟨y, hy⟩ => ⟨F.map.symm y, hy⟩, fun ⟨y, hy⟩ => ⟨F.map y, by
    change V.OrbitMatch W a (F.map.symm (F.map y))
    rwa [F.map.symm_apply_apply]⟩⟩

theorem finiteOptima_of_ternaryMatches (h : RankOneProducts.FrozenTernaryTest)
    (hm : ∀ x : A.X, ∃ S ∈ V.ternaryMatchSets (A := A), x ∈ S) : V.V.FiniteOptima := by
  let H := V.ternaryMatchSets (A := A)
  letI : Countable H := V.countable_ternaryMatchSets.to_subtype
  choose B W hb ht he using fun i : H => (show ∃ (B : ModelObj) (W : WeightedVariation B.M 0),
    B.M.StableOverAlgebraics ∧ FullTernary (A := B) W.V ∧ V.matchedPoints W = i.val from i.property)
  apply V.finiteOptima_of_countable_matches B W
  · intro i
    obtain ⟨x, D, hD, _⟩ := ht i
    exact h.finiteOptima (hb i) ⟨x, D, hD⟩
  intro x
  obtain ⟨S, hS, hx⟩ := hm x
  let i : H := ⟨S, hS⟩
  refine ⟨i, ?_⟩
  change x ∈ V.matchedPoints (W i)
  rwa [he]

end WeightedVariation

namespace AffinePrincipal
open PathCover.QuadraticSlice

theorem ternary_matches {d : ℕ} (p : PrimeChart.Pol d) (hp : p ≠ 0) :
    let A := obj p hp
    ∀ V : WeightedVariation A.M 0, FullTernary (A := A) V.V →
      ∀ y : A.X, ∃ S ∈ V.ternaryMatchSets (A := A), y ∈ S := by
  intro A V ⟨z, D, ht, hv⟩ y
  cases d with
  | zero =>
    let C := ModelObj.origin
    let w := Classical.arbitrary C.X
    let hf := C.M.regular_const A.M y
    let R := pullback hf V
    have hs : Surjective (fun _ : C.X => y) := by
      intro u
      have he : back p y = back p u := Subtype.ext (funext fun i => Fin.elim0 i)
      exact ⟨w, (into_back p y).symm.trans ((congrArg _ he).trans (into_back p u))⟩
    have hr := (V.V.pullback_fullMonodromyLie_iff_of_dense hf hs.denseRange w).mpr (hv.at_point y)
    have hD : HasTernaryIdeals (B := A) V.V := ⟨z, D, ht⟩
    obtain ⟨b, E, hE⟩ := hD.pullback (B := C) hf
    exact ⟨_, ⟨C, R, ModelObj.origin_stable, ⟨b, E, hE, hr.at_point b⟩, rfl⟩, w, V.orbitMatch_self y⟩
  | succ d =>
    let x := back p y
    obtain ⟨q, u, N, _, _, _, hl⟩ := exists_slices hp
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x.val‖
    let n := max N m
    let c := (n : ℂ) • u
    let b := endTerm q c x
    let P := poles q c b
    let B := ClosedFamily.plane P
    let f : B.X → A.X := mapPlane q c b
    have hf : B.M.RegularInCharts A.M f := regular q c b
    have hh (t : B.X) : Surjective (FundamentalGroup.map hf.onPoints (B.M.point t)) :=
      hl x n (le_max_left _ _) (hm.le.trans (Nat.cast_le.mpr (le_max_right _ _))) _
    let t := AffineLine.of 1 (one_valid q c x)
    have he : f t = y := (mapPlane_one q c x).trans (into_back p y)
    let W := pullback hf V
    have hW := hv.pullback_of_loops (A := B) (B := A) hf hh t
    let a := ScottMotion.defaultMark P
    have ha := ScottMotion.defaultMark_algebraic P
    obtain ⟨E⟩ := W.V.exists_monodromySplit_smooth B.smooth (ClosedFamily.mark a)
    have hE := ht.pullback_of_loops (B := B) hf hh E
    have ho := (EllipticMotion.omits_iff_moving E).mp (Permuted.omits_ternary E hE a)
    obtain ⟨R, w, K, hK⟩ := TubeModel.ternary_realization_of_motion ha E hE (ho.aligns ha)
    obtain ⟨v, hv⟩ := W.moving_matches_of_loopRealization (A := B) hW R K t
    let T := K.moving.weighted
    refine ⟨V.matchedPoints T, ⟨R.B, T, R.stable, full_moving hK, rfl⟩, v, ?_⟩
    rw [← he]
    exact hv

end AffinePrincipal

/-- All complex bases and closed inputs reduce to algebraic marks and
algebraic test points of full ternary systems on arithmetic principal opens. -/
theorem BKU.ternaryConjecture_iff_frozenTernaryTest :
    BKU.TernaryConjecture ↔ RankOneProducts.FrozenTernaryTest := by
  constructor
  · intro h
    exact RankOneProducts.frozenTernaryTest_iff_finiteOptima.mpr
      (fun A _ => BKU.ternaryConjecture_iff_finiteOptima.mp h A)
  intro h
  apply BKU.ternaryConjecture_iff_principal.mpr
  intro d p hp r W hw ht
  let U : WeightedVariation (AffinePrincipal.obj p hp).M 0 := ⟨r, W, hw⟩
  exact U.finiteOptima_of_ternaryMatches h (AffinePrincipal.ternary_matches p hp U ht)

end
end ZilberPink.Coordinates

import ZilberPink.Recenter.Joint
import ZilberPink.Recenter.Comparisons

/-!
# Regularity of the transported Lie projector at all orbit ranks
-/

/-!
## Projector transport at nearby conjugate points

On a principal open, compare ternary summands separately, retaining
rational matches between highest lines. The point Lie algebra of the
sum is normalized in one neighborhood for every automorphism that
sends the center to the given point of the plot.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Fuchsian Fuchsian.SpinSquare Filter Matrix WeightedVariation
open scoped Topology
noncomputable section

variable {d r m : ℕ} {p : PrimeChart.Pol d}

/-- A moving ternary patch whose comparison matrices respect the polarization up to scale. -/
structure NearSlot (hp : p ≠ 0) {x : (obj p hp).X}
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m) where
  V : Variation (obj p hp).M 3
  weight : V.weight = 0
  positive : 0 < V.data.p (whole (obj p hp).X)
  D : V.ArithmeticPatch L
  center : D.i = x
  similitude : ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut,
    (σ.toRingHom.mapMatrix (D.c 0))⁻¹ * D.c t ∈ similitudeGroup (V.Q x)

namespace NearSlot
variable {hp : p ≠ 0} {x : (obj p hp).X}
    {L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m} (S T : NearSlot hp L)

def frame : Dimension.Frame :=
  let h := S.weight ▸ S.V.polarized x x (S.V.covers x)
  ⟨S.V.label, S.V.Q x, S.V.H x x, h, shape_of_adjacent h (S.V.adjacent_of_positive_period S.positive)⟩

def matrix (t : Vec m) (σ : ArithmeticAut) : Mat 3 :=
  (σ.toRingHom.mapMatrix (S.D.c 0))⁻¹ * S.D.c t

def Single (ha : PrimeChart.ArithmeticProjection.Algebraic p) : Prop :=
  ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, (stable p ha hp).act σ x = L.g t →
    (S.frame.rank = 1 → S.matrix t σ ∈ normalizer (Joint.L S.frame.polarized)) ∧
    (S.frame.rank = 0 → ∀ X ∈ Joint.L S.frame.polarized, Commute (S.matrix t σ) X)

def Pair (ha : PrimeChart.ArithmeticProjection.Algebraic p) : Prop :=
  ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, (stable p ha hp).act σ x = L.g t →
    S.frame.rank = 1 → ∀ R : RationalChange 3, Cross.Similarity S.frame.Q T.frame.Q R →
      R.l.mulVec '' piece S.frame.label S.frame.H 1 = piece T.frame.label T.frame.H 1 →
      ∃ c : ℂ, c ≠ 0 ∧ T.matrix t σ * R.l = c • (R.l * S.matrix t σ)

end NearSlot

variable {B : ModelObj} {x : B.X} {V : Variation B.M r}
    {L : B.M.ImmersedPlot (whole B.X) x m}

/-- The marking is required separately to equal the center. Only
automorphisms carrying the center to the specified plot point are tested. -/
def NearNormalizing (hb : B.M.StableOverAlgebraics) (D : V.ArithmeticPatch L) : Prop :=
  ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, hb.act σ x = L.g t →
    (σ.toRingHom.mapMatrix (D.c 0))⁻¹ * D.c t ∈ normalizer (V.pointLieSpace x)

/-- At an algebraic center every arithmetic automorphism fixes the point. -/
theorem NearNormalizing.algebraic_projector {D : V.ArithmeticPatch L} {hb : B.M.StableOverAlgebraics}
    (h : NearNormalizing (B := B) hb D) (hx : B.M.AlgebraicPoint x) :
    ∀ i, IsAlgebraic ℚ ((EndHodge.action (EndHodge.action (D.c 0))).mulVec (V.gradingVector x) i) := by
  intro i
  refine LowerDimension.algebraic_of_local_fixed (.of_forall fun y hy => ?_)
  obtain ⟨σ, rfl⟩ := hy
  have hn := h.self_of_nhds σ ((hb.act_of_algebraicPoint σ hx).trans L.center.symm)
  exact congrFun (V.gradingVector_conjugate x σ D.invertible hn).symm i

theorem NearNormalizing.allConjugatesMatch {D : V.ArithmeticPatch L} {hb : B.M.StableOverAlgebraics}
    (h : NearNormalizing (B := B) hb D) (hi : D.i = x) (P : ProjectiveModel.FieldProjection hb L) :
    (D.projectorPatch (B := B)).AllConjugatesMatch P (V.gradingVector x) := by
  have hj : B.M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have he (t : Vec P.d) :
      (D.projectorPatch (B := B)).transported P (V.gradingVector x) t =
        (EndHodge.action (EndHodge.action (D.c (P.f t)))).mulVec (V.gradingVector x) := by
    change (EndHodge.action (EndHodge.action (D.remark.c (P.f t)))).mulVec _ = _
    rw [remark_c_of_center (B := B) hi]
  filter_upwards [P.tendsto.eventually h, P.tendsto.eventually L.chart, P.chart] with t ht hL hc σ hσ
  have hy : hb.act σ x = L.g (P.f t) := by
    apply B.M.eq_of_chart_eq (hb.chart_act σ hj).1 hL
    rw [(hb.chart_act σ hj).2, ← P.C.center, ← hσ]
    exact hc.symm
  rw [he, he, P.origin]
  exact V.gradingVector_conjugate x σ D.invertible (ht σ hy)

section Principal
variable (hp : p ≠ 0) {x z : (obj p hp).X}
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m)
    (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (h₁ : ∀ S : NearSlot hp L, S.Single ha)
    (h₂ : ∀ S T : NearSlot hp L, S.Pair T ha)

include h₁ h₂ in
theorem exists_patch_near_sum (l : List (WeightedVariation (obj p hp).M 0))
    (hl : ∀ U ∈ l, U.r = 3 ∧ 0 < U.V.data.p (whole (obj p hp).X)) :
    ∃ D : (sum l).V.ArithmeticPatch L, D.i = x ∧ NearNormalizing (B := obj p hp) (stable p ha hp) D := by
  obtain ⟨D, n, S, P, hi, hs, hc⟩ := split_patch_list (B := obj p hp) (L := L) l hl
    (I := NearSlot hp L) NearSlot.frame id (fun t σ U => U.matrix t σ) (by
      intro V hw hm
      obtain ⟨E, he, hh⟩ := ternary_similitude hp L ha V
      exact ⟨E, ⟨V, hw, hm, E, he, hh⟩, he, rfl, rfl, fun _ _ => rfl⟩)
  refine ⟨D, hi, ?_⟩
  filter_upwards [eventually_all.mpr fun i => h₁ (S i),
    eventually_all.mpr fun i => eventually_all.mpr fun j => h₂ (S i) (S j),
    (analytic_det_frame D.analytic).continuousAt.eventually_ne D.invertible] with t hsing hpair hd σ hσ
  let T := (σ.toRingHom.mapMatrix (D.c 0))⁻¹ * D.c t
  have ht : T.det ≠ 0 := by
    have h : (σ.toRingHom.mapMatrix (D.c 0)).det ≠ 0 := by
      rw [← RingHom.map_det, map_ne_zero]; exact D.invertible
    rw [show T = (σ.toRingHom.mapMatrix (D.c 0))⁻¹ * D.c t from rfl, det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr h)).ne_zero hd
  have he (i) : (P i).l T = (S i).matrix t σ := (P i).l_eq (hc i t σ)
  have hT (i) : (P i).Respects T := by rw [MTQuotient.Respects, he]; exact hc i t σ
  let V := (sum l).V
  have hw : V.weight = 0 := (sum l).weight
  have hB : Polarized 0 V.label (V.Q x) (V.H x x) := by
    simpa only [hw] using V.polarized x x (V.covers x)
  change T ∈ normalizer (V.pointLieSpace x)
  rw [show V.pointLieSpace x = Joint.L hB by simp only [Variation.pointLieSpace, Joint.L, hw]]
  refine hs.normalizes hB ht hT (fun i hi => ?_) (fun i hi => ?_) (fun i j hi e hE hp => ?_)
  · rw [he]; exact (hsing i σ hσ).1 hi
  · rw [he]; exact (hsing i σ hσ).2 hi
  rw [he, he]
  exact hpair i j σ hσ hi e hE hp

end Principal

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Simultaneous tests for nearby conjugates

On the arithmetic conjugacy orbit the marked point group is
locally constant. A rational match returned by the two-arc
argument therefore preserves the appropriate central lines.
In orbit dimension one, projective uniqueness identifies it.
In dimension zero, the highest line and the algebraic eigenvalues
of a rational rotation force centralization of the point Lie algebra.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Fuchsian Fuchsian.SpinSquare Filter
open scoped Topology
noncomputable section

variable {d m : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {x : (obj p hp).X}
    {L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m}
    (S T : NearSlot hp L) (ha : PrimeChart.ArithmeticProjection.Algebraic p)

namespace NearSlot

private theorem affine {σ : ArithmeticAut} {y : (obj p hp).X} (h : (stable p ha hp).act σ x = y) :
    σ ∘ (back p x).val = (back p y).val := by
  subst y
  exact funext fun i => (congrFun ((stable p ha hp).chart_act σ (nonzero p x)).2 i.succ).symm

private theorem on_plot {P : (obj p hp).X → Prop} (h : (obj p hp).M.Near x P) :
    ∀ᶠ t in 𝓝 0, P (L.g t) := by
  apply L.plot.eventually_of_near
  rwa [L.center]

private theorem returns :
    ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, (stable p ha hp).act σ x = L.g t →
      ∀ R : RationalChange 3, Cross.Similarity S.frame.Q T.frame.Q R →
      R.l.mulVec '' piece S.frame.label S.frame.H 1 = piece T.frame.label T.frame.H 1 →
      ∃ e : RationalChange 3, Cross.Similarity S.frame.Q T.frame.Q e ∧
        e.l.mulVec '' piece S.frame.label S.frame.H 1 = piece T.frame.label T.frame.H 1 ∧
        ∃ c : ℂ, T.matrix t σ * e.l = c • (R.l * S.matrix t σ) := by
  have he := persistent_matches hp ha S.V T.V S.weight T.weight S.positive T.positive x
  have ht := on_plot (L := L) he
  filter_upwards [ht, compared_line S.D S.center S.weight S.positive,
    compared_line T.D T.center T.weight T.positive] with t ht hS hT σ hy R hR hm
  have hh := affine ha hy
  obtain ⟨_, _, _, hU⟩ := hS σ hh.symm
  obtain ⟨_, _, _, hV⟩ := hT σ hh.symm
  obtain ⟨e, he, hl, hj⟩ := returns_similarity ha hh hU hV S.weight T.weight S.positive T.positive hR hm
  exact ⟨e, he, (ht ⟨σ, hy.symm⟩ e he).mp hl, hj⟩

theorem pair : S.Pair T ha := by
  filter_upwards [returns S T ha, T.similitude] with t h ht σ hy hr R hR he
  exact point_match S.frame T.frame hr (ht σ).1 hR he (h σ hy R hR he)

theorem single : S.Single ha := by
  by_cases hz : S.frame.rank = 0
  swap
  · filter_upwards [S.similitude] with t ht σ _
    exact ⟨fun hr => point_normalizes S.frame hr (ht σ), fun h => (hz h).elim⟩
  have hr : S.V.pointOrbitRank x = 0 := by
    rw [S.V.chart_orbitRank (S.V.covers x)]
    simpa only [Dimension.Frame.rank, frame, Joint.rank, Joint.L, Variation.chartLieSpace, S.weight] using hz
  have he := persistent_pieces hp ha S.V x hr
  have ht := on_plot (L := L) he
  filter_upwards [ht, returns S S ha, S.similitude, compared_line S.D S.center S.weight S.positive]
    with t ht hh hs hD σ hy
  obtain ⟨N, u, v, h⟩ := hD σ (affine ha hy).symm
  have hv : v 0 ∈ piece S.V.label (S.V.H x x) 1 := by
    rw [← ht ⟨σ, hy.symm⟩ 1]
    simpa only [arc_zero, shift_zero] using h.right.self_of_nhds.2
  exact ⟨fun hr => point_normalizes S.frame hr (hs σ), fun _ =>
    point_centralizes S.frame hz σ (hs σ) ⟨v 0, hv, h.nonzero, u 0, h.source.high, h.value⟩ (hh σ hy)⟩

end NearSlot
end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Regularity of the transported Lie projector

On a principal affine open over the algebraic numbers, fix a point
and transport its Mumford–Tate Lie projector. In the indicated
systems, its coordinates are regular over the algebraic numbers on
the germ of the arithmetic envelope of the point. This holds also
where the orbit dimension drops or the period differential vanishes.
No estimate on the size of a defining rational function is obtained.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal WeightedVariation Fuchsian.SpinSquare.Dimension
noncomputable section
variable {d r m : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0)
    (ha : PrimeChart.ArithmeticProjection.Algebraic p) {x z : (obj p hp).X}
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m)

/-- The same patch works for every field projection, even for
summands linked by extra rational Hodge tensors at the mark. -/
theorem regular_projector_sum (l : List (WeightedVariation (obj p hp).M 0))
    (hl : ∀ U ∈ l, U.r = 3 ∧ 0 < U.V.data.p (whole (obj p hp).X)) :
    ∃ E : (sum l).V.ArithmeticPatch L, E.i = x ∧ NearNormalizing (B := obj p hp) (stable p ha hp) E ∧
      ∀ P : ProjectiveModel.FieldProjection (stable p ha hp) L,
        CovariantRow.Regular P.C ((E.projectorPatch (B := obj p hp)).transported P ((sum l).V.gradingVector x)) := by
  obtain ⟨E, he, hn⟩ := exists_patch_near_sum hp L ha (fun S => S.single ha) (fun S T => S.pair T ha) l hl
  exact ⟨E, he, hn, fun P => (hn.allConjugatesMatch he P).regular⟩

variable {V : Variation (obj p hp).M r} (D : V.MonodromySplit (obj p hp).smooth z)
    (h : TernaryIdeals (A := obj p hp) D)
include h

/-- It suffices that loops preserve each rational ternary ideal. -/
theorem regular_projector_of_invariant_ideals
    (hi : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J → ∀ g ∈ D.moving.variation.monodromyGroup z,
      Set.MapsTo g.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J)) :
    ∃ E : D.moving.variation.ArithmeticPatch L, E.i = x ∧ NearNormalizing (B := obj p hp) (stable p ha hp) E ∧
      ∀ P : ProjectiveModel.FieldProjection (stable p ha hp) L,
        CovariantRow.Regular P.C ((E.projectorPatch (B := obj p hp)).transported P
          (D.moving.variation.gradingVector x)) := by
  obtain ⟨l, hT, hr, hq⟩ := moving_sum_of_ideals (B := obj p hp) D h hi
  obtain ⟨F, hf, hn, _⟩ := regular_projector_sum hp ha L l hT
  obtain ⟨E, he, ht⟩ := transfer_normalizer (B := obj p hp) hf hq hr (sum l).weight
  have hE : NearNormalizing (B := obj p hp) (stable p ha hp) E :=
    hn.mono fun t h σ hσ => ht t σ (h σ hσ)
  exact ⟨E, he, hE, fun P => (hE.allConjugatesMatch he P).regular⟩

/-- Two sufficient monodromy hypotheses on the moving variation. -/
theorem regular_projector_adjoint
    (hg : D.moving.variation.UnipotentGenerators z ∨ NeatLevel (D.moving.variation.monodromyGroup z)) :
    ∃ E : D.moving.variation.ArithmeticPatch L, E.i = x ∧ NearNormalizing (B := obj p hp) (stable p ha hp) E ∧
      ∀ P : ProjectiveModel.FieldProjection (stable p ha hp) L,
        CovariantRow.Regular P.C ((E.projectorPatch (B := obj p hp)).transported P
          (D.moving.variation.gradingVector x)) :=
  regular_projector_of_invariant_ideals hp ha L D h (fun J hJ =>
    hg.elim (D.preserves_ideal_of_unipotent_generators J hJ) (D.preserves_ideal_of_neat J hJ))

end
end ZilberPink.Coordinates.FlagJets.Recenter

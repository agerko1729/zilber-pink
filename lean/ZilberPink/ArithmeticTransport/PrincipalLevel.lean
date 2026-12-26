import Mathlib.FieldTheory.Galois.Infinite
import ZilberPink.AdjointTraceCriterion
import ZilberPink.ArithmeticTransport.FiberActions
import ZilberPink.ArithmeticTransport.GenericComparison
import ZilberPink.ArithmeticTransport.IntegralExtension

/-!
# Finite trace orbit, generic comparison and marking fields

Finite trace orbit for the original variation is equivalent to an
integral extension for its moving adjoint with compatible sections.
The full level-four action compares with generic Hodge lines in
every tensor degree. One field per mark works for all paths.
-/

namespace ZilberPink.Coordinates
open CurveAction SemidirectProduct Arithmetic
noncomputable section

theorem CurveAction.IntegralExtension.finiteTrace {F G : Type} [Group F] [Group G]
    [TopologicalSpace F] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    {α : G →* MulAut F} {r : ℕ} {ρ : F →* Square ℚ_[2] r} (S : IntegralExtension α ρ) :
    (traceOrbit α (matrixTrace ρ)).Finite := by
  haveI := S.base.quotient_finite_of_isOpen S.opened
  haveI : S.base.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine (finite_trace_of_fixed α (matrixTrace ρ) S.base ?_).1
  intro g hg u
  let a := anchorIn α S.base ⟨g, hg⟩
  let b := fibreIn α S.base
  have e : a * b u * a⁻¹ = b (α g u) := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    change inr g * inl u = (inl (α g u) : Total α) * inr g
    ext <;> simp
  change (ρ (α g u)).trace = (ρ u).trace
  rw [← S.restricts, ← S.restricts]
  change ((S.τ (b (α g u))).map _).trace = ((S.τ (b u)).map _).trace
  rw [← e, map_mul, map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.trace_mul_comm,
    ←mul_assoc, ←Matrix.map_mul, ←map_mul, inv_mul_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _), one_mul]

namespace ProjectiveModel.CurveProjection.Arithmetic
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (h : G.Arithmetic)
    {y : X} (hy : M.AlgebraicPoint y) {hs : M.Smooth} {V : Variation M r}
    (D : V.MonodromySplit hs y)

/-- The trace is that of the original representation. The extension
acts on the given lattice of the moving adjoint. -/
theorem finiteTrace_iff_integral :
    h.FiniteTrace hy V ↔
      ∃ S : IntegralExtension (h.galoisAction hy) (D.moving.variation.dyadicPi y),
        S.curveMark hy = S.curveGround ∧ ∀ x (hx : M.AlgebraicPoint x), G.MarkedPair x y (S.curveMark hx) := by
  rw [← h.hasAdjoint_iff_finiteTrace hy D]
  constructor
  · intro ht
    obtain ⟨S⟩ := ProjectiveModel.CurveProjection.Arithmetic.HasAdjoint.integral D h hy ht
    exact S.exists_marked
  rintro ⟨S, _, _⟩
  haveI := h.compactSpace_galoisGroup hy
  exact (h.hasAdjoint_iff hy D).mpr S.finiteTrace

end ProjectiveModel.CurveProjection.Arithmetic
end
end ZilberPink.Coordinates

/-!
## Marked sections of the full level-four group and their number fields
-/

namespace ZilberPink.Coordinates.CurveAction.IntegralExtension

open RiemannCover PrincipalLevel Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} {h : G.Arithmetic}
    {x y : X} {V : Variation M r} {hy : M.AlgebraicPoint y}
    (S : IntegralExtension (h.galoisAction hy) (V.dyadicPi y))
    (hx : M.AlgebraicPoint x) (A : G.MarkedPair x y (S.curveMark hx))
    (γ δ : Path (M.point x) (M.point y))

def markFour := S.four.comap (S.atCurve hx A γ)

def sectionFour : S.markFour hx A γ →* S.four :=
  ((S.atCurve hx A γ).comp (S.markFour hx A γ).subtype).codRestrict _ fun t => t.property

theorem sectionFour_continuous : Continuous (S.sectionFour hx A γ) :=
  ((S.continuous_atCurve hx A γ).comp continuous_subtype_val).subtype_mk _

theorem markFour_path : S.markFour hx A γ = S.markFour hx A δ := by
  have hn : S.four.Normal := by unfold four levelFour; infer_instance
  have aux (p q : Path (M.point x) (M.point y)) : S.markFour hx A p ≤ S.markFour hx A q := by
    intro g hg
    let t := fibreIn (h.galoisAction hy) S.base (Trace.eta _ (.fromPath (.mk (p.symm.trans q))))
    have he : S.atCurve hx A q g = t * S.atCurve hx A p g * t⁻¹ :=
      Subtype.ext (A.curveSection_path h hx hy p q g)
    change S.atCurve hx A q g ∈ S.four
    rw [he]
    exact hn.conj_mem _ hg t
  exact le_antisymm (aux γ δ) (aux δ γ)

theorem four_open : IsOpen (S.four : Set S.full) := by
  refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
  filter_upwards [(S.continuous.tendsto g).eventually (DyadicOrbit.MatrixRows.near_digits 2 _)] with t ht
  exact (mem_levelFour S.τ t).mpr (ht.trans ((mem_levelFour S.τ g).mp hg))

include γ in
theorem markFour_field :
    ∃ L : IntermediateField ℚ Kbar, FiniteDimensional ℚ L ∧ h.chartField hx ≤ L ∧
      (∀ p : Path (M.point x) (M.point y),
        L.fixingSubgroup = (S.markFour hx A p).map (S.curveMark hx).subtype) ∧
      Module.finrank ℚ L ≤ (4^(r*r) * S.curveGround.index) *
        Module.finrank ℚ (IntermediateField.adjoin ℚ (range (M.chart G.j x))) := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  let H := (S.markFour hx A γ).map (S.curveMark hx).subtype
  have hm : IsOpen (S.curveMark hx : Set GalQ) := S.curveGround_open.inter (h.chartField hx).fixingSubgroup_isOpen
  have hh : IsOpen (H : Set GalQ) := hm.isOpenMap_subtype_val _ (S.four_open.preimage (S.continuous_atCurve hx A γ))
  let L := IntermediateField.fixedField H
  have he : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hh⟩
  haveI : FiniteDimensional ℚ L := (InfiniteGalois.isOpen_iff_finite L).mp (he.symm ▸ hh)
  refine ⟨L, inferInstance,(IntermediateField.le_iff_le H _).mpr ?_, ?_, ?_⟩
  · rintro _ ⟨g, _, rfl⟩; exact g.property.2
  · intro p; rw [S.markFour_path hx A p γ]; exact he
  have hi : S.markFour hx A γ = levelFour (S.τ.comp (S.atCurve hx A γ)) := by
    ext g
    change S.atCurve hx A γ g ∈ levelFour S.τ ↔ _
    rw [mem_levelFour, mem_levelFour]
    rfl
  rw [L.finrank_eq_fixingSubgroup_index, he]
  unfold H
  rw [Subgroup.index_map,(MonoidHom.ker_eq_bot_iff _).mpr (S.curveMark hx).subtype_injective,
    sup_bot_eq, Subgroup.range_subtype, hi, mul_assoc]
  exact Nat.mul_le_mul (index_levelFour _).2 (S.curveMark_index hx).2

end
end ZilberPink.Coordinates.CurveAction.IntegralExtension

/-!
## Whole-curve comparison in the moving lattice

The integral representation is fixed before choosing any additional
algebraic point. It extends the full principal geometric action
-/

namespace ZilberPink.Coordinates

open CurveAction PrincipalLevel RiemannCover Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {hs : M.Smooth} {y : X}

namespace CurveAction.IntegralExtension

variable {B : Type} [Group B] [TopologicalSpace B] {α : B →* MulAut (M.LoopCompletion y)}
    (S : IntegralExtension α (V.dyadicPi y))

omit [IrreducibleSpace X] in
private theorem restricts_completed (u : M.LoopCompletion y) :
    S.τ (fibreIn α S.base u) = Trace.completedMatrices (V.integerPiMatrices y) u := by
  ext i j
  exact Subtype.ext (congrFun (congrFun (S.restricts u) i) j)

def geometricFour :
    levelFour (Trace.completedMatrices (V.integerPiMatrices y)) →* S.four :=
  ((fibreIn α S.base).comp (levelFour _).subtype).codRestrict _ fun u => by
    change fibreIn α S.base u.val ∈ levelFour S.τ
    rw [mem_levelFour, S.restricts_completed]
    exact (mem_levelFour _ _).mp u.property

omit [IrreducibleSpace X] in
theorem atFour_restricts (u : levelFour (Trace.completedMatrices (V.integerPiMatrices y))) :
    S.atFour (S.geometricFour u) = Trace.completedMatrices (V.integerPiMatrices y) u.val :=
  S.restricts_completed u.val

theorem comparison_at_generic (h : V.FullMonodromyLie hs y) :
    ∃ s : V.GenericMark y (whole X), ∀ d, Tensor.LineComparison S.atFour V.weight V.label s.frame d := by
  obtain ⟨u, hu, hm⟩ := (V.group_isGreatest (whole X)).1
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point u) (M.point y)
  let s : V.GenericMark y (whole X) :=
    ⟨u, hu, hm, V.transportChange γ, V.transportChange_integral γ, V.transportChange_isometry γ⟩
  exact ⟨s, S.level_comparison h s γ rfl⟩

end CurveAction.IntegralExtension

variable {P : Finset ℂ} {G : M.CurveProjection P} (h : G.Arithmetic) (hy : M.AlgebraicPoint y)
    (D : V.MonodromySplit hs y)

/-- One principal arithmetic action for the whole moving system. The
comparison concerns the generic frame. -/
theorem ProjectiveModel.CurveProjection.Arithmetic.moving_comparison
    (hf : h.FiniteTrace hy V) :
    let W := D.moving.variation
    ∃ (S : IntegralExtension (h.galoisAction hy) (W.dyadicPi y)) (s : W.GenericMark y (whole X)),
      (∀ d, Tensor.LineComparison S.atFour W.weight W.label s.frame d) ∧
      ∀ x (hx : M.AlgebraicPoint x), ∃ (A : G.MarkedPair x y (S.curveMark hx)) (L : IntermediateField ℚ Kbar),
        FiniteDimensional ℚ L ∧ h.chartField hx ≤ L ∧
        (∀ γ : Path (M.point x) (M.point y),
          L.fixingSubgroup = (S.markFour hx A γ).map (S.curveMark hx).subtype) ∧
        Module.finrank ℚ L ≤ (4^(D.s*D.s) * S.curveGround.index) *
          Module.finrank ℚ (IntermediateField.adjoin ℚ (range (M.chart G.j x))) := by
  obtain ⟨S, _, hS⟩ := (h.finiteTrace_iff_integral hy D).mp hf
  obtain ⟨s, hc⟩ := S.comparison_at_generic D.fullLie
  letI := M.pathConnected_points
  exact ⟨S, s, hc, fun x hx => ⟨hS x hx,
    S.markFour_field hx (hS x hx) (PathConnectedSpace.somePath (M.point x) (M.point y))⟩⟩

end
end ZilberPink.Coordinates

import ZilberPink.Continuation
import ZilberPink.DominatingModel

/-!
# Period bounds on a smooth connected dominating model

Pull the variation back to the model. Its period dimension
is the maximum rank over plots composed with the map from
the model, independently of the chosen markings.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r k : ℕ} {M : ProjectiveModel X n}
    {Y : Subvariety X}

/-- The set with the analytic cover is Zariski preirreducible.
The proof uses Zariski density of each nonempty open piece of a chart. -/
theorem AnalyticCover.isPreirreducible {S : Set X} (h : AnalyticCover M S) :
    IsPreirreducible S := by
  obtain ⟨C, hC⟩ := h
  apply isPreirreducible_iff_isClosed_union_isClosed.mpr
  intro A B hA hB hab
  by_cases h : S ⊆ A
  · exact Or.inl h
  right
  obtain ⟨x, hx, hx'⟩ := not_subset.mp h
  obtain ⟨i, u, hu, rfl⟩ := C.covers hx
  exact C.subset_of_patch hC hB i (C.dense_avoid hC hA h i).1 ⟨⟨u, hu⟩, hx'⟩
    (fun t ht => (hab (C.lands i t.property)).resolve_left ht)

namespace DominatingModel

variable (D : DominatingModel M (Y : Set X))

theorem maps_into (y : D.Y) : D.f y ∈ (Y : Set X) :=
  D.range_eq.subset ⟨y, rfl⟩

theorem irreducibleSpace : IrreducibleSpace D.Y := by
  apply (irreducibleSpace_def D.Y).mpr
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  obtain ⟨y, _⟩ := D.range_eq.symm ▸ hx
  exact ⟨⟨y, mem_univ _⟩, (D.smooth.analyticCover D.connected).isPreirreducible⟩

theorem preimage_near {P : X → Prop} {y : D.Y} (h : M.Near (D.f y) P) :
    D.N.Near y (fun t => P (D.f t)) := by
  obtain ⟨A⟩ := D.smooth.exists_local_plot y
  apply A.near_of_eventually
  exact (D.regular.preservesPlots A.plot).eventually_of_near (P := P) (by rwa [Function.comp_apply, A.center])

end DominatingModel

namespace Variation

variable (V : Variation M r) (D : DominatingModel M (Y : Set X))

/-- Bound the period ranks of all plots from the model, in any
marking at the image of the center. -/
def ModelPeriodBound (p : ℤ) : Prop :=
  ∀ {k : ℕ} {g : Vec k → D.Y} {i : X} {B : Vec k → Mat r},
    D.N.Plot g → D.f (g 0) ∈ V.patch i → HorizontalFrame V.label (V.H i ∘ D.f ∘ g) B →
      (flagRank V.label B : ℤ) ≤ p

/-- Pull back the variation, choosing any available marking at
the image of each point. -/
def modelVariation (c : D.Y → X) (hc : ∀ y, D.f y ∈ V.patch (c y)) : Variation D.N r where
  weight := V.weight
  label := V.label
  patch i := D.f ⁻¹' V.patch (c i)
  covers := hc
  openPatch i y h := D.preimage_near (V.openPatch (c i) (D.f y) h)
  change i j y := V.change (c i) (c j) (D.f y)
  id_change i y := V.id_change (c i) (D.f y)
  cocycle i j l y := V.cocycle (c i) (c j) (c l) (D.f y)
  locallyConstant i j y hi hj := D.preimage_near (V.locallyConstant (c i) (c j) (D.f y) hi hj)
  Q i := V.Q (c i)
  H i y := V.H (c i) (D.f y)
  polarized i y := V.polarized (c i) (D.f y)
  isometry i j y := V.isometry (c i) (c j) (D.f y)
  compatibility i j y := V.compatibility (c i) (c j) (D.f y)
  transversality i d g hg := V.transversality (c i) d (D.f ∘ g) (D.regular.preservesPlots hg)

/-- Ranks actually attained on plots from the model. -/
def modelPeriodRanks : Set ℤ :=
  {p | ∃ (k : ℕ) (g : Vec k → D.Y) (i : X) (B : Vec k → Mat r),
    D.N.Plot g ∧ D.f (g 0) ∈ V.patch i ∧ HorizontalFrame V.label (V.H i ∘ D.f ∘ g) B ∧
      (flagRank V.label B : ℤ) = p}

theorem modelPeriodBound_iff_upperBound (p : ℤ) :
    V.ModelPeriodBound D p ↔ p ∈ upperBounds (V.modelPeriodRanks D) := by
  constructor
  · rintro h _ ⟨_, _, _, _, hg, hi, hb, rfl⟩
    exact h hg hi hb
  · exact fun h _ g i B hg hi hb => h ⟨_, g, i, B, hg, hi, hb, rfl⟩

attribute [local instance] DominatingModel.irreducibleSpace

theorem modelVariation_period_isGreatest (c : D.Y → X) (hc : ∀ y, D.f y ∈ V.patch (c y)) :
    IsGreatest (V.modelPeriodRanks D) ((V.modelVariation D c hc).data.p (whole D.Y)) := by
  classical
  let W := V.modelVariation D c hc
  constructor
  · obtain ⟨i, g, B, hg, hi, hb, hk⟩ :=
      Nat.findGreatest_spec (Nat.zero_le (r * r)) (W.periodTest_zero (whole D.Y).isIrreducible.1)
    exact ⟨_, g, c i, B, hg, hi.self_of_nhds.1, hb,
      congrArg (fun n : ℕ => (n : ℤ)) (flagRank_eq_dim hb.flags.self_of_nhds.1 hk)⟩
  · rintro p ⟨d, g, i, B, hg, hi, hb, rfl⟩
    have hh := D.regular.preservesPlots hg
    obtain ⟨A, ha⟩ := V.transversality (c (g 0)) d (D.f ∘ g) hh
      (hh.eventually_of_near (V.openPatch _ _ (hc (g 0))))
    rw [flagRank_eq_of_flagKernel_eq hb.flags.self_of_nhds.1 ha.flags.self_of_nhds.1
      (V.chart_flagKernel hh (hc (g 0)) hi hb ha)]
    exact W.flagRank_le_period (Z := whole D.Y) hg (.of_forall fun _ => mem_univ _) (W.covers _) ha

/-- The maximum of the period ranks on the model. -/
noncomputable def modelPeriodRank : ℤ :=
  (V.modelVariation D D.f (fun y => V.covers (D.f y))).data.p (whole D.Y)

theorem modelPeriodRank_isGreatest : IsGreatest (V.modelPeriodRanks D) (V.modelPeriodRank D) :=
  V.modelVariation_period_isGreatest D D.f (fun y => V.covers (D.f y))

theorem modelPeriodBound_iff (p : ℤ) : V.ModelPeriodBound D p ↔ V.modelPeriodRank D ≤ p := by
  rw [V.modelPeriodBound_iff_upperBound]
  have h := V.modelPeriodRank_isGreatest D
  exact ⟨fun hp => hp h.1, fun hp _ hk => (h.2 hk).trans hp⟩

theorem modelPeriodRank_le_period [IrreducibleSpace X] : V.modelPeriodRank D ≤ V.data.p Y := by
  apply (V.modelPeriodBound_iff D _).mp
  intro k g i B hg hi hb
  exact V.flagRank_le_period (D.regular.preservesPlots hg)
    (.of_forall fun t => D.maps_into (g t)) hi hb

end Variation
end ZilberPink.Coordinates

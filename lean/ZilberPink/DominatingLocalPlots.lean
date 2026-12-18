import ZilberPink.ComplexTopology
import ZilberPink.ModelRankLift
import ZilberPink.PeriodGerm

/-!
# Generic period rank in the charts of a dominating model

On the model, a rank bound on one germ holds everywhere.
A bound on a relative germ of the image also bounds all plots
from the model. The local lifting theorem transfers this bound to
every plot in the image.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r k : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Y : Subvariety X} (D : DominatingModel M (Y : Set X))

attribute [local instance] DominatingModel.irreducibleSpace

private theorem model_connected : IsPreconnected (D.N.value ⁻¹' (whole D.Y : Set D.Y)) := by
  letI := D.N.preconnectedSpace_points_iff.mpr D.connected
  exact isPreconnected_univ

private theorem model_plots :
    ∀ y ∈ (whole D.Y : Set D.Y), ∃ k, Nonempty (D.N.LocalPlot (whole D.Y : Set D.Y) y k) :=
  fun y _ => ⟨D.d, D.smooth.exists_local_plot y⟩

/-- Bound the period ranks of all plots centered in a classical
neighborhood on the model. -/
def ModelPeriodBoundGerm (p : ℤ) (y : D.Y) : Prop :=
  D.N.Near y (fun z => ∀ {k : ℕ} {g : Vec k → D.Y} {i : X} {B : Vec k → Mat r},
    g 0 = z → D.N.Plot g → D.f z ∈ V.patch i → HorizontalFrame V.label (V.H i ∘ D.f ∘ g) B →
      (flagRank V.label B : ℤ) ≤ p)

/-- A bound on one germ of the model propagates over the entire model. -/
theorem modelPeriodBoundGerm_iff (p : ℤ) (y : D.Y) :
    V.ModelPeriodBoundGerm D p y ↔ V.ModelPeriodBound D p := by
  constructor
  · intro h
    let W := V.modelVariation D D.f (fun y => V.covers (D.f y))
    apply (V.modelPeriodBound_iff D p).mpr
    apply (W.periodBoundGerm_iff_period_le (model_connected D) (model_plots D) (mem_univ y) p).mp
    exact ProjectiveModel.Near.mono h fun z hz _ k g i B he hg _ hi hb =>
      hz (i := D.f i) he hg hi hb
  · intro h
    apply D.N.near_of_forall
    intro z k g i B he hg hi hb
    exact h hg (he.symm ▸ hi) hb

variable {y : D.Y} {i x : X} {B : Vec k → Mat r}

/-- Any marking available at the center can be used as the
preferred one there in a pullback to the model. -/
private theorem exists_model_marking (hi : D.f y ∈ V.patch i) :
    ∃ c : D.Y → X, c y = i ∧ ∀ z, D.f z ∈ V.patch (c z) := by
  classical
  refine ⟨Function.update D.f y i, Function.update_self .., fun z => ?_⟩
  by_cases h : z = y
  · subst z
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact V.covers _

/-- The ranks on one parametrization of the model test all
plots from the model. -/
theorem modelPeriodBound_iff_local_rank (A : D.N.LocalPlot Set.univ y k) (hi : D.f y ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ D.f ∘ A.g) B) (p : ℤ) :
    V.ModelPeriodBound D p ↔
      ∀ᶠ t in 𝓝 (0 : Vec k), (flagRank V.label (fun s => B (t + s)) : ℤ) ≤ p := by
  obtain ⟨c, rfl, hc⟩ := V.exists_model_marking D hi
  let W := V.modelVariation D c hc
  rw [V.modelPeriodBound_iff, (V.modelPeriodRank_isGreatest D).unique
    (V.modelVariation_period_isGreatest D c hc)]
  exact W.period_le_iff_local_rank (model_connected D) (model_plots D) A (W.covers y) hb p

/-- The largest rank over all plots from the model is attained
on a dense open set of parameters in each local chart. -/
theorem exists_ball_model_period_rank (A : D.N.LocalPlot Set.univ y k) (hi : D.f y ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ D.f ∘ A.g) B) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ t ∈ Metric.ball (0 : Vec k) ε, (flagRank V.label (fun s => B (t + s)) : ℤ) ≤ V.modelPeriodRank D) ∧
      IsOpen {t : Metric.ball (0 : Vec k) ε |
        (flagRank V.label (fun s => B (t.val + s)) : ℤ) = V.modelPeriodRank D} ∧
      Dense {t : Metric.ball (0 : Vec k) ε |
        (flagRank V.label (fun s => B (t.val + s)) : ℤ) = V.modelPeriodRank D} := by
  obtain ⟨c, rfl, hc⟩ := V.exists_model_marking D hi
  let W := V.modelVariation D c hc
  rw [(V.modelPeriodRank_isGreatest D).unique (V.modelVariation_period_isGreatest D c hc)]
  exact W.exists_ball_period_rank (model_connected D) (model_plots D) A (W.covers y) hb

/-- Pull back a bound on the relative germ of the image at any
point to a germ near a preimage, and propagate on the model. -/
theorem modelPeriodBound_of_periodBoundGerm {p : ℤ} (hx : x ∈ (Y : Set X))
    (h : V.PeriodBoundGerm Y p x) : V.ModelPeriodBound D p := by
  obtain ⟨z, rfl⟩ := D.range_eq.symm ▸ hx
  apply (V.modelPeriodBoundGerm_iff D p z).mp
  exact (D.preimage_near h).mono fun u hu k g i B he hg hi hb =>
    hu (D.maps_into u) k (D.f ∘ g) i B (congrArg D.f he) (D.regular.preservesPlots hg)
      (.of_forall fun t => D.maps_into (g t)) hi hb

variable [IrreducibleSpace X]

include D in
theorem periodBoundGerm_iff_of_model (hx : x ∈ (Y : Set X)) (p : ℤ) :
    V.PeriodBoundGerm Y p x ↔ V.data.p Y ≤ p := by
  refine ⟨fun h => V.period_le_of_modelPeriodBound D p (V.modelPeriodBound_of_periodBoundGerm D hx h), fun h => ?_⟩
  apply M.near_of_forall
  intro z _ k f j C he hf hY hj hC
  exact (V.flagRank_le_period hf hY (he.symm ▸ hj) hC).trans h

include D in
/-- Each local parametrization of the image computes its full
period dimension generically.
Other points of the image need not admit local parametrizations. -/
theorem exists_ball_period_rank_of_model (A : M.LocalPlot (Y : Set X) x k) (hi : x ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ A.g) B) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ t ∈ Metric.ball (0 : Vec k) ε, (flagRank V.label (fun s => B (t + s)) : ℤ) ≤ V.data.p Y) ∧
      IsOpen {t : Metric.ball (0 : Vec k) ε |
        (flagRank V.label (fun s => B (t.val + s)) : ℤ) = V.data.p Y} ∧
      Dense {t : Metric.ball (0 : Vec k) ε |
        (flagRank V.label (fun s => B (t.val + s)) : ℤ) = V.data.p Y} :=
  V.exists_ball_rank_of_germ
    (V.periodBoundGerm_iff_of_model D (A.center ▸ A.lands.self_of_nhds)) A hi hb

end ZilberPink.Coordinates.Variation

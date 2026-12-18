import ZilberPink.PlotRanks
import ZilberPink.LocalToGlobal
import ZilberPink.Conjecture

/-!
# Comparison of ranks using a connected analytic cover

An analytic cover is a property of the subset in the base. It does
not involve a marking or any Hodge data. One route to such a cover
is to use the charts of a connected smooth resolution mapping onto
the subvariety. Existence of covers for arbitrary irreducible closed
sets is open in this formalization.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}

/-- Analytic parametrizations whose overlap graph is connected. -/
def AnalyticCover (M : ProjectiveModel X n) (Y : Set X) : Prop :=
  ∃ C : ConnectedPlotCover Y, ∀ i,
    IsOpen (C.chart i).U ∧ IsConnected (C.chart i).U ∧
      ∀ t ∈ (C.chart i).U, M.Plot (fun v => (C.chart i).f (t + v))

namespace Variation

variable (V : Variation M r) {U : Set (Vec d)} {f : Vec d → X}

theorem marking_near_plot {x : Vec d} (hf : M.Plot (fun v => f (x + v))) :
    ∀ᶠ y in 𝓝 x, f y ∈ V.patch (f x) := by
  have hp : ∀ᶠ v in 𝓝 (0 : Vec d), f (x + v) ∈ V.patch (f x) := by
    have hm := V.openPatch (f x) (f x) (V.covers (f x))
    exact hf.eventually_of_near (P := fun y => y ∈ V.patch (f x)) (by simpa using hm)
  have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun y : Vec d => y - x)).tendsto x
  simpa using ht.eventually hp

/-- The connected parameter domain may cross arbitrarily many markings. -/
theorem localRanks_of_connected (ho : IsOpen U) (hc : IsConnected U)
    (hf : ∀ t ∈ U, M.Plot (fun v => f (t + v))) : V.LocalRanks f U := by
  apply V.localRanks_of_neighborhoods ho hc
  intro x hx
  have hu : ∀ᶠ y in 𝓝 x, y ∈ U := ho.mem_nhds hx
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp (hu.and (V.marking_near_plot (hf x hx)))
  refine ⟨Metric.ball x ε, Metric.isOpen_ball, Metric.mem_ball_self he, fun _ hy => (hb hy).1, ?_⟩
  exact V.localRanks_of_plots Metric.isOpen_ball (Metric.isConnected_ball he)
    (fun _ hy => (hb hy).2) (fun _ hy => hf _ (hb hy).1)

theorem rankCover_of_analytic {Y : Subvariety X} (h : AnalyticCover M (Y : Set X)) :
    V.HasRankCover Y := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun i => V.localRanks_of_connected (hC i).1 (hC i).2.1 (hC i).2.2⟩

variable [IrreducibleSpace X]

/-- The equality premise in `Geometry` from a covering property of
the larger subvariety. -/
theorem domain_eq_of_analyticCover {Z Y : Subvariety X} (h : AnalyticCover M (Y : Set X))
    (hle : Z ≤ Y) (hg : V.data.g Z = V.data.g Y) : V.data.a Z = V.data.a Y :=
  V.domain_eq_of_rankCover (V.rankCover_of_analytic h) hle hg

theorem geometry_of_covers
    (h : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (hf : ∀ Z Y : Subvariety X, Z ∈ V.data.special → Z ≤ Y →
      sdim Y - V.data.p Y ≤ sdim Z - V.data.p Z)
    (hd : ∀ Z Y : Subvariety X, Z ∈ V.data.special → Z ≤ Y →
      sdim Y - sdim Z ≤ V.data.a Y - V.data.a Z) :
    Geometry V where
  same hle hg := V.domain_eq_of_analyticCover (h _) hle hg
  fiber hz hzy := hf _ _ hz hzy
  codim hz hzy := hd _ _ hz hzy

end Variation
end ZilberPink.Coordinates

import ZilberPink.WallPlotParameter
import ZilberPink.WallPlotCount
import ZilberPink.CrossingEscape
import ZilberPink.BoundaryCounts
import ZilberPink.AlgebraicTransport

/-!
# Algebraicity of bounded Hodge-class selections on a smooth divisor complement

Adding the entire boundary to each count threshold gives local analytic
equations upstairs, and hence downstairs. Projective Chow then gives
algebraicity of the thresholds. This applies separately to each tensor
variation, without any bound on the order of the original monodromy.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set ProjectiveModel ComplexGerms
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [IrreducibleSpace U] {ho : IsOpen U} (V : Variation (M.restrictOpen ho) r)

private theorem fill_count (x : X) (K l : ℕ) :
    x ∈ fillOpen {u | l ≤ V.classCount K u} ↔ x ∉ U ∨ l ≤ V.classCount K (openValue U x) := by
  by_cases hx : x ∈ U
  · have he := openValue_eq (⟨x,hx⟩ : U)
    rw [or_iff_right (not_not.mpr hx),he]
    exact ⟨fun h => h hx,fun h _ => h⟩
  exact iff_of_true (fun h => (hx h).elim) (Or.inl hx)

theorem analytic_filled_count_of_singleBoundary (hb : M.SingleBoundary U)
    (hw : V.weight = 0) (K l : ℕ) : M.PlotAnalyticSet (fillOpen {x | l ≤ V.classCount K x}) := by
  intro k f hf
  change ZerosAt (f ⁻¹' fillOpen {x | l ≤ V.classCount K x}) 0
  by_cases hx : f 0 ∈ U
  · have ha : ZerosAt {t | l ≤ V.classCount K (openValue U (f t))} 0 := V.analytic_classCount hw K l (hf.openValue hx)
    apply ha.congr
    filter_upwards [hf.eventually_of_near (M.near_of_isOpen ho hx)] with t ht
    change l ≤ V.classCount K (openValue U (f t)) ↔ f t ∈ fillOpen _
    rw [V.fill_count,or_iff_right (not_not.mpr ht)]
  obtain ⟨d,P,q,hq,h₀,he,hp⟩ := hb.parameter hf hx
  have hg : ∀ y, ‖y‖ < 1 → y.1 ≠ 0 → (M.restrictOpen ho).AnalyticSource (openValue U ∘ P) y := by
    intro y hy hn s u hu hu₀
    obtain ⟨hp,hpy⟩ := hp y hy
    exact (hp u hu hu₀).openValue (by simpa only [Function.comp_apply,hu₀] using hpy.mpr hn)
  apply (V.zerosAt_wall_count hw hg hq h₀ K l).congr
  have hsmall : ∀ᶠ t in 𝓝 0, ‖q t‖ < 1 := hq.continuousAt.norm.eventually_lt continuousAt_const (by simp [h₀])
  filter_upwards [hsmall,he] with t ht he
  change P (q t) = f t at he
  change (q t).1 = 0 ∨ l ≤ V.classCount K (openValue U (P (q t))) ↔ f t ∈ fillOpen _
  rw [← he,V.fill_count,(hp _ ht).2,not_ne_iff]

variable [IrreducibleSpace X] (ht : M.Smooth) (hk : M.ClassicallyCompact) (hb : M.SingleBoundary U)

include ht hk hb

theorem isClosed_classCount_of_singleBoundary (hw : V.weight = 0) (K l : ℕ) :
    IsClosed {x | l ≤ V.classCount K x} := by
  apply (isClosed_fillOpen ho _).mp
  exact PlotAnalyticSet.isClosed_of_projective (V.analytic_filled_count_of_singleBoundary hb hw K l) hk.projective ht.2

theorem boundedComponents_of_singleBoundary (hw : V.weight = 0) : V.HasBoundedComponents :=
  V.boundedComponents_of_closed_counts hw (M.smooth_restrictOpen ho ht).2 (V.isClosed_classCount_of_singleBoundary ht hk hb hw)

theorem closedTensorOrbits_of_singleBoundary : V.ClosedTensorOrbits :=
  V.closedTensorOrbits_of_boundedComponents fun m k => (V.tensorVariation m k).boundedComponents_of_singleBoundary ht hk hb rfl

theorem closedTransported_of_singleBoundary : V.ClosedTransported :=
  V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_singleBoundary ht hk hb)

end ZilberPink.Coordinates.Variation

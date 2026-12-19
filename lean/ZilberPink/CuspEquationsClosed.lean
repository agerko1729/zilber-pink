import ZilberPink.CuspEquationsFilled
import ZilberPink.CuspEquationsBoundary
import ZilberPink.WallPlotClosed

/-!
# Algebraicity from bounded logarithmic offsets

The compactification argument is that of `WallPlotClosed`, with the
multivariable count equations in place of the single-wall test.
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

theorem analytic_filled_count_of_boundedBoundary (hb : V.BoundedBoundary)
    (hw : V.weight = 0) (K l : ℕ) : M.PlotAnalyticSet (fillOpen {x | l ≤ V.classCount K x}) := by
  intro k f hf
  change ZerosAt (f ⁻¹' fillOpen {x | l ≤ V.classCount K x}) 0
  by_cases hx : f 0 ∈ U
  · have ha : ZerosAt {t | l ≤ V.classCount K (openValue U (f t))} 0 := V.analytic_classCount hw K l (hf.openValue hx)
    apply ha.congr
    filter_upwards [hf.eventually_of_near (M.near_of_isOpen ho hx)] with t ht
    change l ≤ V.classCount K (openValue U (f t)) ↔ f t ∈ fillOpen _
    rw [V.fill_count,or_iff_right (not_not.mpr ht)]
  obtain ⟨A,P,hP⟩ := hb _ hx
  obtain ⟨q,hq,h₀,he⟩ := A.recover hf rfl
  apply ((P.filled_count hw hP K l).preimage hq h₀).congr
  have hsmall : ∀ᶠ t in 𝓝 0, ‖q t‖ < 1 := hq.continuousAt.norm.eventually_lt continuousAt_const (by simp [h₀])
  filter_upwards [hsmall,he] with t ht he
  change A.g (q t) = f t at he
  change JointCusp.divisor (q t) = 0 ∨ l ≤ V.classCount K (openValue U (A.g (q t))) ↔ f t ∈ fillOpen _
  rw [← he,V.fill_count,(A.source _ ht).2,not_ne_iff]

variable [IrreducibleSpace X] (ht : M.Smooth) (hk : M.ClassicallyCompact) (hb : V.BoundedBoundary)

include ht hk hb

theorem isClosed_classCount_of_boundedBoundary (hw : V.weight = 0) (K l : ℕ) :
    IsClosed {x | l ≤ V.classCount K x} := by
  apply (isClosed_fillOpen ho _).mp
  exact PlotAnalyticSet.isClosed_of_projective (V.analytic_filled_count_of_boundedBoundary hb hw K l) hk.projective ht.2

theorem boundedComponents_of_boundedBoundary (hw : V.weight = 0) : V.HasBoundedComponents :=
  V.boundedComponents_of_closed_counts hw (M.smooth_restrictOpen ho ht).2 (V.isClosed_classCount_of_boundedBoundary ht hk hb hw)

omit hb in
theorem boundedComponents_of_commonBoundary (hc : V.CommonBoundary) (hw : V.weight = 0) : V.HasBoundedComponents :=
  V.boundedComponents_of_boundedBoundary ht hk (hc.bounded hw) hw

end ZilberPink.Coordinates.Variation

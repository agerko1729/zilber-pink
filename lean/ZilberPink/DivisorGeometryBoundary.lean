import ZilberPink.DivisorGeometryDescent
import ZilberPink.DivisorGeometryParameters
import ZilberPink.ExtensionGeometryTorsion

/-!
# Finite peripheral actions at boundary crossings

One may test finite order on the coordinate turns of a
single local parametrization. Alternatively a boundary
contained in coordinate divisors and torsion local
monodromy provide these tests.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PuncturedCube ProjectiveModel
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {U : Set X} [IrreducibleSpace U] {ho : IsOpen U}
    (V : Variation (M.restrictOpen ho) r)

def FiniteBoundaryCharts : Prop :=
  ∀ x ∉ U, ∃ (d : ℕ) (g : Vec d → X),
    g 0 = x ∧ M.Plot g ∧ MapsTo g (region d) U ∧
      (∀ P : X → Prop, (∀ᶠ t in 𝓝 0, P (g t)) → M.Near x P) ∧
      ∃ h : PuncturedCube.Holomorphic (M.restrictOpen ho) (openValue U ∘ g), V.FiniteTurns h

theorem finiteBoundaryCharts_of_torsion (hb : M.CoordinateBoundary U) (ht : V.TorsionLocalMonodromy) :
    V.FiniteBoundaryCharts := by
  intro x hx
  obtain ⟨W,hW,hord⟩ := ht x hx
  obtain ⟨d,g,hg,hplot,hlands,hcov⟩ := hb.parameters hx hW
  have ha : PuncturedCube.Holomorphic (M.restrictOpen ho) (openValue U ∘ g) := by
    intro t ht
    have hh : t ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun i => (ht i).2)
    exact (hplot t hh).openValue (by simpa only [add_zero] using (hlands ht).1)
  refine ⟨d,g,hg,by simpa only [zero_add] using hplot 0 (Metric.mem_ball_self zero_lt_one),
    fun _ ht => (hlands ht).1,hcov,ha,V.finiteTurns_of_torsion ha (W := Subtype.val ⁻¹' W) ?_ hord⟩
  intro t ht
  change (openValue U (g t)).val ∈ W
  rw [val_openValue (hlands ht).1]
  exact (hlands ht).2

variable {V} (h : V.FiniteBoundaryCharts) (hs : (M.restrictOpen ho).Smooth)
    {z : U} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ)

include h hl in
theorem FiniteBoundaryCharts.exists_limit (x : X) (hx : x ∉ U) :
    ∃ b : DomainQuotient Γ (V.hodgeDomain z),
      Tendsto (V.hodgePeriodMap hΓ hs ∘ (M.restrictOpen ho).point ∘ openValue U ∘ M.value)
        (𝓝[M.value ⁻¹' U] (M.point x)) (𝓝 b) := by
  obtain ⟨d,g,hg,hplot,_,hcov,ha,hturn⟩ := h x hx
  let N := M.restrictOpen ho
  have hc : ∀ᶠ t in 𝓝 0, g t ∈ U → ContinuousAt (N.point ∘ openValue U ∘ g) t := by
    filter_upwards [hplot.eventually_plot] with t ht hu
    have hsub : ContinuousAt (fun s => s-t) t := continuousAt_id.sub continuousAt_const
    have hh : ContinuousAt (M.point ∘ g) t := by
      simpa only [Function.comp_def,add_sub_cancel] using ht.continuousAt_point.comp_of_eq hsub (sub_self t)
    exact (M.continuousAt_openValue ho hu).comp_of_eq hh rfl
  obtain ⟨b,hb⟩ := V.period_limit_of_finiteTurns hs hΓ hl ha hturn (A := g ⁻¹' U) hc
  refine ⟨b,fun S hS => eventually_nhdsWithin_iff.mpr ((M.eventually_point_iff x _).mpr ?_)⟩
  exact hcov _ (eventually_nhdsWithin_iff.mp (hb.eventually hS))

end ZilberPink.Coordinates.Variation

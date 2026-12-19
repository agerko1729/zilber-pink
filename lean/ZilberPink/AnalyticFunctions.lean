import ZilberPink.EmbeddingChart
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Geometry.RingedSpace.LocallyRingedSpace

/-!
# Scalar analytic germs given by local ambient coordinates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

/-- Analytic functions in an ambient chart, restricted to the space.
Only the germ of the composite is used. -/
def FactorsAt {B : TopCat.{0}} {d : ℕ} (q : B → Vec d) (x : B) (v : B → ℂ) : Prop :=
  ∃ f, AnalyticAt ℂ f (q x) ∧ f ∘ q =ᶠ[𝓝 x] v

/-- Local coordinates for a scalar function test. The same coordinates
work at every nearby point and for every scalar function. -/
structure AnalyticFunctions (B : TopCat.{0}) where
  test : B → (B → ℂ) → Prop
  chart : ∀ x, ∃ (d : ℕ) (q : B → Vec d), ContinuousAt q x ∧
    ∀ᶠ y in 𝓝 x, ∀ v, test y v ↔ FactorsAt q y v

namespace AnalyticFunctions

variable {B : TopCat.{0}} (H : AnalyticFunctions B) {x : B} {v w : B → ℂ}

theorem congr (hv : H.test x v) (he : v =ᶠ[𝓝 x] w) : H.test x w := by
  obtain ⟨d,q,_,h⟩ := H.chart x
  obtain ⟨f,hf,ht⟩ := (h.self_of_nhds v).mp hv
  exact (h.self_of_nhds w).mpr ⟨f,hf,ht.trans he⟩

theorem eventually (hv : H.test x v) : ∀ᶠ y in 𝓝 x, H.test y v := by
  obtain ⟨d,q,hq,h⟩ := H.chart x
  obtain ⟨f,hf,ht⟩ := (h.self_of_nhds v).mp hv
  filter_upwards [h,hq.eventually hf.eventually_analyticAt,eventually_eventually_nhds.mpr ht] with y hy ha he
  exact (hy v).mpr ⟨f,ha,he⟩

theorem continuousAt (hv : H.test x v) : ContinuousAt v x := by
  obtain ⟨d,q,hq,h⟩ := H.chart x
  obtain ⟨f,hf,ht⟩ := (h.self_of_nhds v).mp hv
  exact (hf.continuousAt.comp hq).congr_of_eventuallyEq ht.symm

theorem const (x : B) (c : ℂ) : H.test x (fun _ => c) := by
  obtain ⟨d,q,_,h⟩ := H.chart x
  exact (h.self_of_nhds _).mpr ⟨fun _ => c,analyticAt_const,EventuallyEq.rfl⟩

theorem inv (hv : H.test x v) (hx : v x ≠ 0) : H.test x v⁻¹ := by
  obtain ⟨d,q,_,h⟩ := H.chart x
  obtain ⟨f,hf,ht⟩ := (h.self_of_nhds v).mp hv
  exact (h.self_of_nhds _).mpr ⟨f⁻¹,hf.inv (ht.self_of_nhds.trans_ne hx),ht.inv⟩

def ring (x : B) : Subring (B → ℂ) where
  carrier := {v | H.test x v}
  zero_mem' := H.const x 0
  one_mem' := H.const x 1
  neg_mem' hv := by
    obtain ⟨d,q,_,h⟩ := H.chart x
    obtain ⟨f,hf,ht⟩ := (h.self_of_nhds _).mp hv
    exact (h.self_of_nhds _).mpr ⟨-f,hf.neg,ht.neg⟩
  add_mem' hv hw := by
    obtain ⟨d,q,_,h⟩ := H.chart x
    obtain ⟨f,hf,ht⟩ := (h.self_of_nhds _).mp hv
    obtain ⟨g,hg,hu⟩ := (h.self_of_nhds _).mp hw
    exact (h.self_of_nhds _).mpr ⟨f+g,hf.add hg,ht.add hu⟩
  mul_mem' hv hw := by
    obtain ⟨d,q,_,h⟩ := H.chart x
    obtain ⟨f,hf,ht⟩ := (h.self_of_nhds _).mp hv
    obtain ⟨g,hg,hu⟩ := (h.self_of_nhds _).mp hw
    exact (h.self_of_nhds _).mpr ⟨f*g,hf.mul hg,ht.mul hu⟩

end AnalyticFunctions
end
end ZilberPink.Coordinates

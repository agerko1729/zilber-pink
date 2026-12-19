import ZilberPink.EmbeddedSystem
import ZilberPink.SmallerOrbitTests

/-!
# Finiteness of maximal atypical points and bounded Hodge height
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace EmbeddedSystem

variable (E : EmbeddedSystem)

private theorem inj_point : Injective (point : E.B.X → Subvariety E.B.X) := by
  intro x y he
  have hm : x ∈ (point y : Set E.B.X) := he ▸ (show x ∈ (point x : Set E.B.X) from rfl)
  exact hm

theorem finite_of_analytic (h : AnalyticZilberPink) : E.maximalPoints.Finite := by
  have hd : DenseRange E.factor.f := by rw [E.identity]; exact surjective_id.denseRange
  have hf := (h.factored.variation E.B E.V le_sup_left E.arithmetic E.factor hd).finite_maximal
  unfold maximalPoints
  rw [E.V.atypicalBySheaf_eq]
  exact hf.preimage (inj_point E).injOn

theorem finite_below (H : ℕ) :
    {x ∈ E.maximalPoints | E.V.intrinsicHeight (point x) ≤ H}.Finite := by
  rw [E.maximalPoints_eq]
  refine ((E.V.finite_special_height E.B.smooth H).preimage (inj_point E).injOn).subset ?_
  exact fun x hx => ⟨E.V.maximalPointDrops_special hx.1,hx.2⟩

theorem finite_iff_bounded : E.maximalPoints.Finite ↔
    ∃ H : ℕ, ∀ x ∈ E.maximalPoints, E.V.intrinsicHeight (point x) ≤ H := by
  constructor
  · intro h
    obtain ⟨H,hH⟩ := (h.image fun x => E.V.intrinsicHeight (point x)).bddAbove
    exact ⟨H,fun x hx => hH ⟨x,hx,rfl⟩⟩
  rintro ⟨H,hH⟩
  exact (E.finite_below H).subset fun x hx => ⟨hx,hH x hx⟩

end EmbeddedSystem
end
end ZilberPink.Coordinates

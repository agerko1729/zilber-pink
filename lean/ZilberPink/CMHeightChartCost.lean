import ZilberPink.CMHeightPoint
import ZilberPink.ZLCost

/-!
# Polynomial arithmetic cost on every standard chart

For singleton components on a model stable over the algebraic
numbers, the chart cost controls a single field degree and the
absolute heights of all normalized coordinates.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Precision
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem StableOverAlgebraics.point_cost_of_chartBounded (hM : M.StableOverAlgebraics) :
    ∃ N : ℕ, ∀ (k : ℕ) (x : X), M.pointsOf (fun _ => x) 0 ∈ M.chartBounded k →
      ∀ j, M.rep x j ≠ 0 → Locus.ArithmeticCost (M.chart j x) ((2+k)^N) ((2+k)^N) := by
  classical
  by_contra! h
  choose k x hx j hj hn using h
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let u := fun a => (2+k a)^a
  have hu : Tendsto u (L : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(eventually_ge_atTop b).filter_mono hL] with a ha
    exact (ha.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)
  have hk : Subpower L k u := by
    intro r
    filter_upwards [(eventually_ge_atTop r).filter_mono hL] with a ha
    exact (Nat.pow_le_pow_left (Nat.le_add_left _ 2) r).trans (Nat.pow_le_pow_right (by omega) ha)
  have he : ∀ᶠ a in (L : Filter ℕ), ∃ i, j a = i := .of_forall fun a => ⟨j a,rfl⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp he
  obtain ⟨b,hb,h⟩ := hM.subpower_cost_of_point_chartBounded (x := x) (j := i) hu hk
    (.of_forall hx) (hi.mono fun a he => he ▸ hj a)
  obtain ⟨a,hi,hb,h⟩ := (hi.and ((hb 1).and h)).exists
  rw [pow_one] at hb
  rw [← hi] at h
  exact hn a (h.mono hb hb)

theorem StableOverAlgebraics.point_cost_of_chartCost (hM : M.StableOverAlgebraics) :
    ∃ N : ℕ, ∀ (x : X), Chow.DefinedOverAlgebraics M.chow {x} →
      ∀ j, M.rep x j ≠ 0 → let b := (2+M.chartCost (M.pointsOf (fun _ => x) 0))^N
        Locus.ArithmeticCost (M.chart j x) b b := by
  obtain ⟨N,hN⟩ := hM.point_cost_of_chartBounded
  refine ⟨N,fun x hx j hj => hN _ x ?_ j hj⟩
  exact (M.chartCost_le_iff (Z := M.pointsOf (fun _ => x) 0) hx _).mp le_rfl

end
end ZilberPink.Coordinates.ProjectiveModel

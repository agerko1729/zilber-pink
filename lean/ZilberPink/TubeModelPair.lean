import ZilberPink.GOCoordinates
import ZilberPink.SPPower
import ZilberPink.SPArithmetic

/-!
# Classical points of a Segre product
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}
    (M : ProjectiveModel X n) (N : ProjectiveModel Y m)

def pairPoint (u : M.Points × N.Points) : (M.segre N).Points := (M.segre N).point ⟨M.value u.1,N.value u.2⟩

theorem continuous_pairPoint : Continuous (M.pairPoint N) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let f := fun v : M.Points × N.Points => M.value v.1
  let g := fun v : M.Points × N.Points => N.value v.2
  let h := fun v => (⟨f v,g v⟩ : M.Product N)
  obtain ⟨i,hi⟩ := Segre.exists_nonzero (M.nonzero (f u))
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (N.nonzero (g u))
  have hi' := (M.continuous_value.comp continuous_fst).continuousAt (x := u)
  have hj' := (N.continuous_value.comp continuous_snd).continuousAt (x := u)
  have hn : ∀ᶠ v in 𝓝 u, (M.segre N).rep (h v) (Segre.index i j) ≠ 0 := by
    filter_upwards [hi'.eventually ((M.isOpen_chartDomain i).mem_nhds hi),
      hj'.eventually ((N.isOpen_chartDomain j).mem_nhds hj)] with v hv hv'
    rw [segre_rep_index]
    exact mul_ne_zero hv hv'
  have hm : ContinuousAt (M.chart i ∘ f) u := (M.continuousAt_chart hi).comp_of_eq (continuous_fst.continuousAt (x := u)) rfl
  have hl : ContinuousAt (N.chart j ∘ g) u := (N.continuousAt_chart hj).comp_of_eq (continuous_snd.continuousAt (x := u)) rfl
  have ha : ContinuousAt ((M.segre N).chart (Segre.index i j) ∘ h) u := by
    simp only [comp_def,segre_chart]
    exact continuousAt_pi.mpr fun k => (continuousAt_pi.mp hm _).mul (continuousAt_pi.mp hl _)
  intro U hU
  obtain ⟨W,hW,he⟩ := (((M.segre N).eventually_point_iff (h u) (· ∈ U)).mp hU).in_chart hn.self_of_nhds
  exact (hn.and (ha.eventually hW)).mono fun _ h' => he _ h'.1 h'.2

def classicalPair : (M.segre N).Points ≃ₜ M.Points × N.Points where
  toFun u := ((M.regular_fst N).onPoints u,(M.regular_snd N).onPoints u)
  invFun := M.pairPoint N
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (M.regular_fst N).onPoints.continuous.prodMk (M.regular_snd N).onPoints.continuous
  continuous_invFun := M.continuous_pairPoint N

end ProjectiveModel
end
end ZilberPink.Coordinates

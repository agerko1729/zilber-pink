import ZilberPink.ComplexTopology
import ZilberPink.ScalarChange

/-!
# The sheaf test on reduced projective coordinate subsets
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel
variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n) (S : Set X)

abbrev complexPart : TopCat.{0} := TopCat.of (M.value ⁻¹' S)

def partCoord (j : Fin n) (x : M.complexPart S) : Vec n := M.chart j (M.value x.val)

variable {S} {j k : Fin n} {x : M.complexPart S} {v : M.complexPart S → ℂ}

private theorem here (hj : M.rep (M.value x.val) j ≠ 0) :
    ∀ᶠ y in 𝓝 x, M.rep (M.value y.val) j ≠ 0 :=
  (continuous_subtype_val.tendsto x).eventually ((M.isOpen_points_chart j).mem_nhds hj)

theorem change_partCoord (hj : M.rep (M.value x.val) j ≠ 0) (hk : M.rep (M.value x.val) k ≠ 0)
    (hv : FactorsAt (M.partCoord S j) x v) : FactorsAt (M.partCoord S k) x v := by
  let g := fun y : Vec n => fun l => y l / y j
  have hd : M.partCoord S k x j ≠ 0 := div_ne_zero hj hk
  have h (l : Fin n) : AnalyticAt ℂ (fun y : Vec n => y l) (M.partCoord S k x) :=
    analyticAt_pi_iff.mp analyticAt_id l
  apply hv.change (g := g) (AnalyticAt.pi fun i => (h i).div (h j) hd)
  filter_upwards [M.here hj,M.here hk] with u hu hw
  funext i
  dsimp only [Function.comp_apply,g,partCoord,chart]
  field_simp

variable (S)

def partFunctions : AnalyticFunctions (M.complexPart S) where
  test x v := ∃ j, M.rep (M.value x.val) j ≠ 0 ∧ FactorsAt (M.partCoord S j) x v
  chart x := by
    obtain ⟨j,hj⟩ : ∃ j, M.rep (M.value x.val) j ≠ 0 := by
      by_contra! hn
      exact M.nonzero _ (funext hn)
    have hc : ContinuousAt (M.chart j ∘ M.value) x.val := M.continuousAt_chart hj
    refine ⟨n,M.partCoord S j,hc.comp continuous_subtype_val.continuousAt,?_⟩
    filter_upwards [M.here hj] with y hy v
    exact ⟨fun ⟨_,hk,hv⟩ => M.change_partCoord hk hy hv,fun hv => ⟨j,hy,hv⟩⟩

theorem partFunctions_iff {y : M.complexPart S} (hj : M.rep (M.value y.val) j ≠ 0)
    (w : M.complexPart S → ℂ) :
    (M.partFunctions S).test y w ↔ FactorsAt (M.partCoord S j) y w :=
  ⟨fun ⟨_,hk,hv⟩ => M.change_partCoord hk hj hv,fun hv => ⟨j,hj,hv⟩⟩

end ProjectiveModel
end
end ZilberPink.Coordinates

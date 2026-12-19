import ZilberPink.SpreadPairs
import ZilberPink.ASDiagonal

/-!
# A Zariski-open neighborhood of local injectivity for an algebraic relation
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
open Topology
variable (M : ProjectiveModel X n) {j : Fin n}

/-- Test a locally closed set of pairs supported in one affine chart. -/
theorem notMem_pairClosure_iff {B : Set (M.Product M)}
    (hs : IsLocallyClosed B) (hB : ∀ t ∈ B, M.rep t.fst j ≠ 0 ∧ M.rep t.snd j ≠ 0)
    (x : X) (hj : M.rep x j ≠ 0) :
    Product.mk x x ∉ closure (B) ↔
      ∃ U ∈ 𝓝 (M.chart j x), ∀ t ∈ B, M.chart j t.fst ∈ U → M.chart j t.snd ∉ U := by
  let K := M.segre M
  let a : M.Product M := ⟨x,x⟩
  let b := M.chart j x
  have hk : K.rep a (Segre.index j j) ≠ 0 := (M.segre_nonzero_iff M).mpr ⟨hj,hj⟩
  have he : K.chart (Segre.index j j) a = Segre.tensor b b := M.segre_chart M _ _ _
  constructor
  · intro h
    obtain ⟨W,hW,hw⟩ := (K.near_of_isOpen isClosed_closure.isOpen_compl h).in_chart hk
    have hc : Continuous (fun u : Vec n × Vec n => Segre.tensor u.1 u.2) :=
      continuous_pi fun i => ((continuous_apply (finProdFinEquiv.symm i).1).comp continuous_fst).mul
        ((continuous_apply (finProdFinEquiv.symm i).2).comp continuous_snd)
    rw [he] at hW
    obtain ⟨U,hU,V,hV,hv⟩ := mem_nhds_prod_iff.mp (hc.tendsto (b,b) hW)
    refine ⟨U ∩ V,inter_mem hU hV,fun t ht hu hv' => ?_⟩
    apply hw t ((M.segre_nonzero_iff M).mpr (hB t ht)) _ (subset_closure ht)
    rw [show K = M.segre M from rfl,segre_chart]
    exact hv (show (M.chart j t.fst,M.chart j t.snd) ∈ U ×ˢ V from ⟨hu.1,hv'.2⟩)
  rintro ⟨U,hU,hu⟩ h
  have hx : K.point a ∈ closure (K.value ⁻¹' B) := by
    rw [K.closure_points_of_locallyClosed hs]
    exact h
  have hv : ∀ᶠ t in 𝓝 (M.point x), M.chart j (M.value t) ∈ U :=
    (M.eventually_point_iff x _).mpr ⟨j,hj,U,hU,fun _ _ h => h⟩
  have h₁ := ((M.regular_fst M).onPoints.continuous.tendsto (K.point a)).eventually hv
  have h₂ := ((M.regular_snd M).onPoints.continuous.tendsto (K.point a)).eventually hv
  obtain ⟨t,ht,hu',hv'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually (h₁.and h₂)).exists
  exact hu _ ht hu' hv'

end ProjectiveModel
end
end ZilberPink.Coordinates

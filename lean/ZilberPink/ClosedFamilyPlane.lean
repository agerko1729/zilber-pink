import ZilberPink.DeckPeriod
import ZilberPink.WeilEnergyFrame
import ZilberPink.RealizedFamilyHorizontal

/-! Local coordinates on the universal cover of a punctured affine line. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PathCover AffineLine PlaneVariation

abbrev plane (P : Finset ℂ) : ModelObj where
  X := Space P
  n := 2
  M := model P
  smooth := smooth P

variable {P : Finset ℂ} {x : punctured P}

abbrev mark (x : punctured P) := AffineLine.of x.val x.property
abbrev Surface (x : punctured P) := (plane P).Universal (mark x)

def coordinate (q : Surface x) := coord ((model P).value q.proj)

theorem continuous_coordinate : Continuous (coordinate (x:=x)) :=
  (continuous_subtype_val.comp (classicalLine P).symm.continuous).comp continuous_proj

theorem coordinate_plot {d : ℕ} (f : Vec d → Space P) (g : Vec d → Surface x)
    (hf : (model P).Plot f) (he : ∀ t, (g t).proj = (model P).point (f t)) :
    AnalyticAt ℂ (coordinate ∘ g) 0 := by
  have h : coordinate ∘ g = coord ∘ f := by funext t; rw [Function.comp_apply,coordinate,he];rfl
  rw [h]
  exact Fuchsian.RealizedFamily.analytic_coord hf

theorem exists_disk (q : Surface x) :
    ∃ (U : Set ℂ) (b : ℂ → Surface x), IsOpen U ∧ coordinate q ∈ U ∧ closure U ⊆ punctured P ∧
      (∀ᶠ y in 𝓝 q, b (coordinate y) = y) ∧
      ∀ z ∈ U, ContinuousAt b z ∧ (b z).proj = (model P).point (line P z) := by
  let f := (model P).point ∘ line P
  have he (t : Surface x) : f (coordinate t) = t.proj := by
    simp only [f,coordinate,Function.comp_apply,line_coord,ProjectiveModel.point_value]
  have ha (z : ℂ) (hz : z ∈ punctured P) : ContinuousAt f z := (line_curve P z hz).continuousAt
  have hx : coordinate q ∈ punctured P := coord_notMem _
  obtain ⟨e,heq,hproj⟩ := (TraceBound.base_covering (smooth P) (mark x)).isLocalHomeomorph q
  have hh (t : Surface x) : t.proj = e t := congrFun hproj t
  have hb : f (coordinate q) ∈ e.target := by rw [he,hh];exact e.map_source heq
  have hc := (P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx).and
    ((ha _ hx).eventually (e.open_target.eventually_mem hb))
  obtain ⟨K,hK,hd,hc⟩ := exists_mem_nhds_isClosed_subset hc
  refine ⟨interior K,e.symm ∘ f,isOpen_interior,mem_interior_iff_mem_nhds.mpr hK,
    fun z hz => (hc (closure_minimal interior_subset hd hz)).1,?_,?_⟩
  · filter_upwards [e.open_source.eventually_mem heq] with t ht
    rw [Function.comp_apply,he,hh,e.left_inv ht]
  intro z hz
  obtain ⟨hz,hf⟩ := hc (interior_subset hz)
  refine ⟨(e.symm.continuousAt hf).comp (ha z hz),?_⟩
  rw [hh,Function.comp_apply,e.right_inv hf]
  rfl

end
end ZilberPink.Coordinates.ClosedFamily

import ZilberPink.SheetReturnsAtlas

/-!
# Relative closedness of the total space of a finite coordinate covering
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Metric
open scoped Topology
noncomputable section

variable {n q d : ℕ} {π : Fin n → Fin q} {b : ℕ}
open Filter

theorem CoordinateCover.mem_of_closure (C : CoordinateCover π b) {v : Vec q}
    (hv : v ∈ closure C.total) (hy : v ∘ π ∈ C.base) : v ∈ C.total := by
  classical
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hv
  let x (i : ℕ) : C.total := ⟨u i,hu i⟩
  let y : C.base := ⟨v ∘ π,hy⟩
  have hc : Continuous (fun t : Vec q => t ∘ π) := continuous_pi fun j => continuous_apply (π j)
  have hm : Tendsto (C.p ∘ x) atTop (𝓝 y) := by
    apply tendsto_subtype_rng.mpr
    exact ((hc.tendsto _).comp ht).congr' (.of_forall fun i => (C.projects (x i)).symm)
  let I := C.p ⁻¹' {y}
  have : Finite I := (C.finite y).to_subtype
  obtain ⟨-,U,hy',ho,-,H,hH⟩ := C.covering y
  let z : U := ⟨y,hy'⟩
  let t : ℕ → U := fun i => if h : C.p (x i) ∈ U then ⟨C.p (x i),h⟩ else z
  have he : ∀ᶠ i in atTop, C.p (x i) ∈ U := hm.eventually (ho.mem_nhds hy')
  have hlim : Tendsto t atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    exact hm.congr' (he.mono fun i hi => by simp [t,hi])
  let f := fun (j : I) (a : U) => (H.symm (a,j)).val.val
  have hcont (j : I) : Continuous (f j) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  have hh : ∀ᶠ i in atTop, ∃ j : I, u i = f j (t i) := by
    filter_upwards [he] with i hi
    let a : C.p ⁻¹' U := ⟨x i,hi⟩
    have h₁ : t i = (H a).1 := by
      rw [show t i = ⟨C.p (x i),hi⟩ from dif_pos hi]
      exact Subtype.ext (hH a).symm
    refine ⟨(H a).2,?_⟩
    rw [h₁]
    exact (congrArg (fun a => a.val.val) (H.symm_apply_apply a)).symm
  obtain ⟨j,hj⟩ := frequently_exists.mp hh.frequently
  rw [tendsto_nhds_unique_of_frequently_eq ht (((hcont j).tendsto z).comp hlim) hj]
  exact (H.symm (z,j)).val.property

end
end ZilberPink.SheetReturns

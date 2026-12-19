import ZilberPink.MixedImagePatch

/-!
# Projecting a holomorphic image to its generic dimension
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ImagePatch
variable (P : ImagePatch n)

theorem projection {t : Vec P.F.d} (ht : t ∈ P.F.U)
    (hr : finrank ℂ (fderiv ℂ P.F.f t).toLinearMap.range = P.rank) :
    ∃ π : Vec n →L[ℂ] Vec P.rank, Filter.map (π ∘ P.F.f) (𝓝 t) = 𝓝 (π (P.F.f t)) := by
  let A := (fderiv ℂ P.F.f t).toLinearMap.range
  have hn : P.rank ≤ n := by simpa [A,hr] using A.finrank_le
  obtain ⟨π,hπ,_⟩ := AnalyticImageMap.exists_projection (fun _ : Unit => P.F) hn
    (P.F.f t) {A} (countable_singleton A) (by rintro _ rfl; exact hr.le)
  have hi : Injective (π.toLinearMap.domRestrict A) :=
    fun u v he => Subtype.ext (hπ A rfl u.2 v.2 he)
  refine ⟨π,((π.analyticAt _).comp (P.F.analytic t ht)).hasStrictFDerivAt.map_nhds_eq_of_surj ?_⟩
  rw [P.F.range_projection π ht,← LinearMap.range_domRestrict]
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hi,hr]
  simp

theorem meagre_project (hk : P.rank < k) (π : Vec n →L[ℂ] Vec k) :
    IsMeagre (π '' P.region) := by
  let F := P.F.project π
  have h := thinImage_of_rank_lt F.isOpen F.analytic (fun t ht => (F.rank_le t ht).trans_lt hk)
  rw [region,← image_comp]
  exact h.meagre

end ImagePatch
end
end ZilberPink.Coordinates

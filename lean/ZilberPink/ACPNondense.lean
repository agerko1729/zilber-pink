import ZilberPink.ACOSeparation
import ZilberPink.ACPRays
import ZilberPink.ACPEmpty
import ZilberPink.ACPSheets

/-!
# A polynomial obstruction to Zariski density

A nonzero polynomial on the projection pulls back to
a proper algebraic condition on the open chart.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {S : Set X}

open MvPolynomial

theorem CoverProjection.poly_projection_meromorphic [IrreducibleSpace X] (F : M.CoverProjection d)
    (h : M.PlotPrincipal S) (hc : IsClosed (M.value ⁻¹' S)) (hd : M.MeromorphicDiskTest S) (hn : S ≠ univ) :
    ∃ q : MvPolynomial (Fin d) ℂ, q ≠ 0 ∧ ∀ y ∈ F.projection S, eval y q = 0 := by
  obtain ⟨x,hx,he⟩ := F.exists_omitted h.analytic hc hn
  obtain ⟨f,hf,hh⟩ := F.projection_equation h x hx
  have hn' : f x ≠ 0 := fun h => he (hh.self_of_nhds.mpr h)
  have hu : ∀ᶠ y in 𝓝 x, y ∉ F.projection S := by
    filter_upwards [hh,hf.continuousAt.eventually_ne hn'] with y hy hn hv
    exact hn (hy.mp hv)
  refine exists_poly_of_radial_finite ?_ (F.projection_equation h) hx he (F.finite_ray_meromorphic hd hx hu)
  rintro _ ⟨u,_,rfl⟩
  exact (F.proj u).property

theorem PlotPrincipal.eq_univ_of_dense_meromorphic [IrreducibleSpace X] (h : M.PlotPrincipal S)
    (hc : IsClosed (M.value ⁻¹' S)) (hd : M.MeromorphicDiskTest S) (he : Dense S) : S = univ := by
  by_contra hn
  obtain ⟨k,⟨F⟩⟩ := M.exists_coverProjection
  obtain ⟨q,hq,hh⟩ := F.poly_projection_meromorphic h hc hd hn
  let p := bind₁ F.equations q
  let C := {x | M.rep x F.j ≠ 0 → eval (M.chart F.j x) p = 0}
  have hc' : IsClosed (F.Uᶜ ∪ C) := F.openU.isClosed_compl.union (M.isClosed_chart_equation F.j p)
  have hw (y : F.region) : eval (M.chart F.j (M.value y.val)) p = eval (F.proj y).val q :=
    (eval₂Hom_bind₁ (RingHom.id ℂ) _ F.equations q).trans
      (congrArg (fun v => eval v q) (funext (F.eval_proj y)).symm)
  have ht : S ⊆ F.Uᶜ ∪ C := by
    intro x hx
    by_cases hu : x ∈ F.U
    · let y : F.region := ⟨M.point x,hu⟩
      exact Or.inr (fun _ => (hw y).trans (hh _ ⟨y,hx,rfl⟩))
    exact Or.inl hu
  have hs := closure_minimal ht hc'
  apply mul_ne_zero F.ne_zero hq
  apply MvPolynomial.funext
  intro v
  rw [map_mul,map_zero]
  by_cases hv : eval v F.p = 0
  · rw [hv,zero_mul]
  obtain ⟨y,hy⟩ := F.onto ⟨v,hv⟩
  rcases hs (he (M.value y.val)) with ht | ht
  · exact (ht y.property).elim
  have hzero := ht (F.coord_ne _ y.property)
  rw [hw,hy] at hzero
  exact mul_eq_zero_of_right _ hzero

theorem CoverProjection.poly_projection [IrreducibleSpace X] (F : M.CoverProjection d)
    (h : M.PlotPrincipal S) (hc : IsClosed (M.value ⁻¹' S)) (hd : M.DiskTest S) (hn : S ≠ univ) :
    ∃ q : MvPolynomial (Fin d) ℂ, q ≠ 0 ∧ ∀ y ∈ F.projection S, eval y q = 0 :=
  F.poly_projection_meromorphic h hc hd.meromorphic hn

theorem PlotPrincipal.eq_univ_of_dense [IrreducibleSpace X] (h : M.PlotPrincipal S)
    (hc : IsClosed (M.value ⁻¹' S)) (hd : M.DiskTest S) (he : Dense S) : S = univ :=
  h.eq_univ_of_dense_meromorphic hc hd.meromorphic he

end ZilberPink.Coordinates.ProjectiveModel

import ZilberPink.LegendreExceptions
import ZilberPink.SPDimension
import ZilberPink.SPProjection
import ZilberPink.ChartPrime

/-!
# Segre coordinates and two-variable polynomial equations on the period square
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

open MvPolynomial

abbrev L := model twice
abbrev Plane := L.Product L
abbrev M := L.segre L
abbrev Poly := MvPolynomial (Fin 2) ℂ

theorem smooth_plane : M.Smooth := L.smooth_segre L (smooth twice) (smooth twice)

abbrev plane : ModelObj := ⟨Plane,4,M,smooth_plane⟩

theorem dim_plane : sdim (whole Plane) = 2 := by
  rw [← L.productVariety_whole L,L.sdim_productVariety,sdim_whole]
  rfl

def coords (x : Plane) : Vec 2 := ![coord x.fst,coord x.snd]

private def u (k : Fin (2*2)) : Poly :=
  ![1,X 0] (finProdFinEquiv.symm k).1 * ![1,X 1] (finProdFinEquiv.symm k).2

theorem polynomial_rep (p : MvPolynomial (Fin (2*2)) ℂ) :
    ∃ q : Poly, ∀ x : Plane, eval (coords x) q = eval (M.rep x) p := by
  refine ⟨bind₁ u p,fun x => ?_⟩
  change aeval (coords x) (bind₁ u p) = aeval (M.rep x) p
  rw [aeval_bind₁]
  have he : (fun i => aeval (coords x) (u i)) = M.rep x := by
    apply Segre.ext
    intro i j
    rw [L.segre_rep_index L]
    simp only [u,Segre.index,Equiv.symm_apply_apply,map_mul]
    fin_cases i <;> fin_cases j <;> simp [L,model,coords]
  rw [he]

def zeros (p : Poly) : Set Plane := {x | eval (coords x) p = 0}

theorem closed_zeros (p : Poly) : IsClosed (zeros p) := by
  let i : Fin 2 → Fin (2*2) := ![Segre.index 1 0,Segre.index 0 1]
  let j : Fin (2*2) := Segre.index 0 0
  have hj (x : Plane) : M.rep x j = 1 := by
    rw [show M.rep x j = L.rep x.fst 0 * L.rep x.snd 0 from L.segre_rep_index L x 0 0]
    simp [L,model]
  have hq (x : Plane) : M.chart j x ∘ i = coords x := by
    ext k
    simp only [Function.comp_apply,ProjectiveModel.chart,hj,div_one]
    fin_cases k <;> simp [i,coords,M,ProjectiveModel.segre_rep_index,model]
  simpa only [hj,ne_eq,one_ne_zero,not_false_eq_true,true_implies,eval_rename,hq,zeros] using
    M.isClosed_chart_equation j (rename i p)

theorem separate {C : Set Plane} (h : IsClosed C) {x : Plane} (hx : x ∉ C) :
    ∃ p : Poly, C ⊆ zeros p ∧ x ∉ zeros p := by
  obtain ⟨_,⟨⟨T,rfl⟩,_⟩,rfl⟩ := (M.closed_iff C).mp h
  change ¬ ∀ p ∈ T, eval (M.rep x) p = 0 at hx
  push Not at hx
  obtain ⟨p,hp,he⟩ := hx
  obtain ⟨q,hq⟩ := polynomial_rep p
  exact ⟨q,fun y hy => (hq y).trans (hy p hp),fun hh => he ((hq x).symm.trans hh)⟩

end PeriodSquare
end
end ZilberPink.Legendre

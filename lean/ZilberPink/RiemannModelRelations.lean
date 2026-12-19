import ZilberPink.RiemannModelProjection
import ZilberPink.RiemannModelMonic

/-!
# An explicit chart and monic relations for the finite curve
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

open Coordinates Characters.Equation
namespace CoordinatesOn
variable {S} {n : ℕ} (F : S.CoordinatesOn n)

variable [ConnectedSpace Ω] [T2Space Ω]

def relations : Set (MvPolynomial (Fin (n+1+1)) ℂ) :=
  insert (MvPolynomial.X 0 - 1) (MvPolynomial.rename Fin.succ '' (F.ideal : Set _))

theorem image (v : Vec (n+1+1)) : v ∈ range (F.model.chart 0) ↔
    (∀ p ∈ F.relations, MvPolynomial.eval v p = 0) ∧ MvPolynomial.eval v (MvPolynomial.X (Fin.succ 0)) ∉ P := by
  rw [MvPolynomial.eval_X]
  constructor
  · rintro ⟨x,rfl⟩
    rw [F.chart]
    refine ⟨?_,(π (F.origin x)).property⟩
    rintro p (rfl|⟨q,hq,rfl⟩)
    · simp
    rw [MvPolynomial.eval_rename]
    exact (F.in_ideal q).mp hq _
  rintro ⟨h,hz⟩
  have he : v 0 = 1 := by
    have ht := h (MvPolynomial.X 0 - 1) (mem_insert _ _)
    simpa only [map_sub,MvPolynomial.eval_X,map_one,sub_eq_zero] using ht
  have ha : Fin.tail v ∈ F.affine := by
    refine ⟨fun p hp => ?_,(System.cut_ne_zero _).mpr hz⟩
    have hh := h (MvPolynomial.rename Fin.succ p) (mem_insert_of_mem _ ⟨p,hp,rfl⟩)
    rwa [MvPolynomial.eval_rename] at hh
  obtain ⟨x,hx⟩ := F.realized ⟨_,ha⟩
  exact ⟨_,(F.chart_points x).trans (by rw [hx,← he]; exact Fin.cons_self_tail v)⟩

theorem chart_controlled (k : Fin (n+1+1)) :
    S.Controlled (fun x => F.model.chart 0 (F.model.value (F.points x)) k) := by
  simp only [F.chart_points]
  cases k using Fin.cases with
  | zero => exact ⟨fun _ => analyticAt_const,Grows.const _ _⟩
  | succ j => exact F.controlled_pos j

theorem chart_monic (k : Fin (n+1+1)) :
    ∃ q : Polynomial (Polynomial ℂ), q.Monic ∧ ∀ x,
      q.eval₂ (Polynomial.evalRingHom (AffineLine.coord (F.toLine x))) (F.model.chart 0 x k) = 0 := by
  obtain ⟨q,h,hq⟩ := S.monic_equation (F.chart_controlled k)
  refine ⟨q,h,fun x => ?_⟩
  have hh := hq (F.origin x)
  rw [F.chart_points] at hh
  rw [F.chart]
  exact hh

end CoordinatesOn

end Sheets

end
end ZilberPink.RiemannCover

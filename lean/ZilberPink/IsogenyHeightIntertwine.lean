import ZilberPink.EllipticFactorProjection
import ZilberPink.LegendreAutLinear
import ZilberPink.CMRepresentatives

/-! # A rational match intertwines the two joint Lie projections -/

namespace ZilberPink.Legendre.Factors.Decomposition

open Coordinates Coupled UpperCharts
noncomputable section

variable {r : ℕ} {I : Type} {a : Fin r → ℤ} {H : Mat r} {u : I → ℂ} (P : Decomposition a H u)
open HodgeSum

theorem lie_intertwines {i j : I} {e : RationalChange 2} (he : Matches e.l (u i) (u j))
    {T : Mat r} (ht : T ∈ P.J) : e.l * (P.q i).l T = (P.q j).l T * e.l := by
  let A := splitting (u i)
  let B := splitting (u j)
  have ha : A.det ≠ 0 := (polarized (P.pos i)).basis
  have hb : B.det ≠ 0 := (polarized (P.pos j)).basis
  let L := projLeft 2 2
  let R := projRight 2 2
  have hL : L.Compatible 1 (Fin.append label label) (block A B) label A := by
    intro z _
    rw [torus_block _ _ _ ha hb]
    exact project_left _ _
  have hR : R.Compatible 1 (Fin.append label label) (block A B) label B := by
    intro z _
    rw [torus_block _ _ _ ha hb]
    exact project_right _ _
  have hd : (block A B).det ≠ 0 := by rw [block_det]; exact mul_ne_zero ha hb
  let K := ((LinearMap.mulLeft ℂ e.l).comp L.l - (LinearMap.mulRight ℂ e.l).comp R.l).ker
  have h : pointGroup 1 (Fin.append label label) (block A B) ⊆ K := by
    intro X hx
    rw [eq_block_of_respects (hL.respects_pointGroup hd hx) (hR.respects_pointGroup hd hx)] at hx
    change e.l * L.l X - R.l X * e.l = 0
    exact sub_eq_zero.mpr (e.intertwines_joint_group ha hb (fun z _ => he.intertwines (P.pos i) (P.pos j) z) hx)
  have hx : P.joint i j T ∈ lie (pointGroup 1 (Fin.append label label) (block A B)) := by
    rw [← P.joint_lie]
    exact ⟨T,ht,rfl⟩
  have hv := lie_subset_submodule h hx
  change e.l * (projLeft 2 2).l (block ((P.q i).l T) ((P.q j).l T)) -
    (projRight 2 2).l (block ((P.q i).l T) ((P.q j).l T)) * e.l = 0 at hv
  rw [(projLeft 2 2).l_eq (project_left _ _),(projRight 2 2).l_eq (project_right _ _)] at hv
  exact sub_eq_zero.mp hv

theorem lie_matches {i j : I} {M : CM.MatZ} (he : Matches (M.map (Int.castRingHom ℂ)) (u i) (u j))
    {T : Mat r} (ht : T ∈ P.J) : M.map (Int.castRingHom ℂ) * (P.q i).l T =
      (P.q j).l T * M.map (Int.castRingHom ℂ) := by
  rcases he.zero_or_iso (P.pos i).ne' (P.pos j).ne' (fun s t => ⟨M s t,by simp⟩) with hz | ⟨e,h⟩
  · rw [hz,zero_mul,mul_zero]
  rw [← h] at he ⊢
  exact P.lie_intertwines he ht

end
end ZilberPink.Legendre.Factors.Decomposition

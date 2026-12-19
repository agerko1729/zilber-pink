import ZilberPink.EllipticFactorPair
import ZilberPink.EllipticFactorDecomposition
import ZilberPink.TRRepresentation
import ZilberPink.TSTensor

/-!
# The joint Lie image on any two elliptic factors
-/

namespace ZilberPink.Legendre.Factors.Decomposition

open Coordinates HodgeSum UpperCharts
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {I : Type} {a : Fin r → ℤ} {H : Mat r} {u : I → ℂ} (P : Decomposition a H u)

def joint (i j : I) : Mat r →ₗ[ℂ] Mat (2+2) :=
  (Transvection.blocks 2 2).comp ((P.q i).l.prod (P.q j).l)

theorem joint_lie (i j : I) :
    (P.J.map (P.joint i j) : Set (Mat (2+2))) =
      lie (pointGroup 1 (Fin.append label label) (block (splitting (u i)) (splitting (u j)))) := by
  have h (k : I) : RegularHom (pointGroup 1 a H) (P.q k).l :=
    (P.q k).regularHom (fun _ hT => (P.compatible k).respects_pointGroup P.basis hT)
  have hp : RegularHom (pointGroup 1 a H) (P.joint i j) := (h i).sumMatrix (h j)
  have hi := (polarized (P.pos i)).basis
  have hj := (polarized (P.pos j)).basis
  have ht (z : ℂ) (hz : z ≠ 0) : P.joint i j (torusOperator 1 a H z) =
      torusOperator 1 (Fin.append label label) (block (splitting (u i)) (splitting (u j))) z := by
    change block ((P.q i).l _) ((P.q j).l _) = _
    rw [(P.compatible i).l_torusOperator hz,(P.compatible j).l_torusOperator hz,torus_block 1 label label hi hj]
  have hb : (block (splitting (u i)) (splitting (u j))).det ≠ 0 := by rw [block_det]; exact mul_ne_zero hi hj
  have he := hp.map_lieSpace P.basis hb ht
  have hd : (fderiv ℂ (P.joint i j) 1).toLinearMap = P.joint i j :=
    congrArg ContinuousLinearMap.toLinearMap (P.joint i j).toContinuousLinearMap.fderiv
  rw [hd] at he
  exact congrArg (fun X : Submodule ℂ (Mat (2+2)) => (X : Set (Mat (2+2)))) he

theorem related_iff (i j : I) (hj : ¬ QuadraticSlope (u j)) :
    Related (u i) (u j) ↔ ∀ v ∈ P.directions, v i = 0 → v j = 0 := by
  rw [related_iff_filtration (P.pos i) (P.pos j) hj,← P.joint_lie]
  constructor
  · rintro h _ ⟨X,hX,rfl⟩ hi
    exact (P.lowers X j).mp (h _ _ ⟨X,hX,rfl⟩ ((P.lowers X i).mpr hi))
  rintro h T U ⟨X,hX,he⟩ ht
  have he' : ((P.q i).l X,(P.q j).l X) = (T,U) := Transvection.injective_blocks he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
  exact (P.lowers X j).mpr (h _ ⟨X,hX,rfl⟩ ((P.lowers X i).mp ht))

end
end ZilberPink.Legendre.Factors.Decomposition

import ZilberPink.AdherenceFrame
import ZilberPink.ChartSpecialization
import ZilberPink.SPModelObj

/-!
# Arithmetic genericity in a projective chart
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable (B : ModelObj) (j : Fin B.n)

def affineParameters := B.M.chart j '' {y | B.M.rep y j ≠ 0}

theorem generic_chart {x : B.X} (hj : B.M.rep x j ≠ 0) (hx : B.M.arithmeticClosure {x} = univ) :
    GenericOverAlgebraics (affineParameters B j) (B.M.chart j x) := by
  refine ⟨⟨x,hj,rfl⟩,?_⟩
  rintro p hp hz _ ⟨y,hy,rfl⟩
  have h := (B.M.mem_arithmeticClosure_iff_chart hj hy).mp (hx.symm ▸ mem_univ y)
  obtain ⟨q,he⟩ := Chow.exists_algebraic_lift hp
  rw [← he,MvPolynomial.eval_map] at hz ⊢
  exact h q hz
end
end ZilberPink.ComplexGerms

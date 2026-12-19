import ZilberPink.ArithmeticLine
import ZilberPink.SPArithmetic
import ZilberPink.SPPower

/-!
# Coefficient parameters

A Segre product of affine lines has a coordinate identically one
and independently assignable coordinates for a finite list of coefficients.
-/

namespace ZilberPink.Coordinates

open ProjectiveModel

structure CoefficientModel (I : Type) where
  D : ModelObj
  stable : D.M.StableOverAlgebraics
  one : Fin D.n
  index : I → Fin D.n
  rep_one : ∀ x, D.M.rep x one = 1
  surj : ∀ a : I → ℂ, ∃ x, ∀ i, D.M.rep x (index i) = a i

namespace CoefficientModel

private noncomputable abbrev line : ModelObj where
  X := AffineLine.Space ∅
  n := 2
  M := AffineLine.model ∅
  smooth := AffineLine.smooth ∅

private noncomputable def emptyList : CoefficientModel (Fin 0) where
  D := line
  stable := AffineLine.stable
  one := 0
  index := Fin.elim0
  rep_one := AffineLine.rep_zero
  surj _ := ⟨AffineLine.of 0 (by simp), fun i => Fin.elim0 i⟩

private noncomputable def cons {m : ℕ} (P : CoefficientModel (Fin m)) :
    CoefficientModel (Fin (m+1)) where
  D := P.D.product line
  stable := P.D.M.stableOverAlgebraics_segre line.M P.stable AffineLine.stable
  one := Segre.index P.one (0 : Fin 2)
  index := Fin.cons (Segre.index P.one (1 : Fin 2))
    (fun i => Segre.index (P.index i) (0 : Fin 2))
  rep_one x := by
    change (P.D.M.segre (AffineLine.model ∅)).rep x (Segre.index P.one 0) = 1
    rw [segre_rep_index, P.rep_one, AffineLine.rep_zero, mul_one]
  surj a := by
    obtain ⟨x, hx⟩ := P.surj (fun i => a i.succ)
    let y : AffineLine.Space ∅ := AffineLine.of (a 0) (by simp)
    let u : P.D.M.Product (AffineLine.model ∅) := ⟨x, y⟩
    refine ⟨u, Fin.cases ?_ (fun i => ?_)⟩
    · change (P.D.M.segre (AffineLine.model ∅)).rep u (Segre.index P.one 1) = a 0
      rw [segre_rep_index, P.rep_one, one_mul]
      rfl
    · change (P.D.M.segre (AffineLine.model ∅)).rep u (Segre.index (P.index i) 0) = a i.succ
      rw [segre_rep_index, AffineLine.rep_zero, mul_one]
      exact hx i

private noncomputable def ofFin : (m : ℕ) → CoefficientModel (Fin m)
  | 0 => emptyList
  | m+1 => (ofFin m).cons

noncomputable def ofFinite (I : Type) [Finite I] : CoefficientModel I := by
  letI := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let P := ofFin (Fintype.card I)
  refine ⟨P.D, P.stable, P.one, P.index ∘ e, P.rep_one, fun a => ?_⟩
  obtain ⟨x, hx⟩ := P.surj (a ∘ e.symm)
  exact ⟨x, fun i => by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hx (e i)⟩

end CoefficientModel
end ZilberPink.Coordinates

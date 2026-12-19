import ZilberPink.SPArithmetic
import ZilberPink.SPJointPowers
import ZilberPink.ArithmeticClosure
import ZilberPink.EquationsDescent

/-!
# Arithmetic equations on powers of a family

An automorphism fixing the algebraic numbers acts simultaneously
on the parameter and all slots. Equivariance of the relation,
together with closedness of an input, gives homogeneous equations
over the algebraic numbers for that input.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set

variable (D B : ModelObj) (hD : D.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics)

include hD hB in
theorem power_stable (i : ℕ) : (D.power B i).M.StableOverAlgebraics := by
  induction i with
  | zero => exact hD
  | succ i ih => exact (D.power B i).M.stableOverAlgebraics_segre B.M ih hB

theorem power_act_succ (i : ℕ) (σ : ArithmeticAut) (x : (D.power B (i+1)).X) :
    (D.power_stable B hD hB (i+1)).act σ x =
      ProjectiveModel.Product.mk ((D.power_stable B hD hB i).act σ x.fst) (hB.act σ x.snd) :=
  (D.power B i).M.act_segre B.M (D.power_stable B hD hB i) hB σ x

theorem pack_act (i : ℕ) (σ : ArithmeticAut) (x : (D.power B i).X) :
    D.pack B i ((D.power_stable B hD hB i).act σ x) =
      (hD.act σ (D.param B i x), (D.pack B i x).2.map (hB.act σ)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [D.power_act_succ B hD hB]
    exact congrArg (fun z => FiberPower.extend z (hB.act σ x.snd)) (ih x.fst)

theorem param_act (i : ℕ) (σ : ArithmeticAut) (x : (D.power B i).X) :
    D.param B i ((D.power_stable B hD hB i).act σ x) = hD.act σ (D.param B i x) :=
  congrArg Prod.fst (D.pack_act B hD hB i σ x)

theorem slot_act (i : ℕ) (σ : ArithmeticAut) (j : Fin i) (x : (D.power B i).X) :
    D.slot B i j ((D.power_stable B hD hB i).act σ x) = hB.act σ (D.slot B i j x) := by
  induction i with
  | zero => exact j.elim0
  | succ i ih =>
    rw [D.power_act_succ B hD hB]
    exact Fin.cases rfl (fun k => ih k x.fst) j

variable (A : D.X → Set B.X) (hinv : ∀ (σ : ArithmeticAut) d, hB.act σ '' A d = A (hD.act σ d))
include hinv

theorem act_mem_input_iff (i : ℕ) (σ : ArithmeticAut) (x : (D.power B i).X) :
    (D.power_stable B hD hB i).act σ x ∈ (D.packed B).input A i ↔ x ∈ (D.packed B).input A i := by
  induction i with
  | zero => simp [input_zero]
  | succ i ih =>
    rw [input_succ, input_succ, D.power_act_succ B hD hB]
    change ((D.power_stable B hD hB i).act σ x.fst ∈ (D.packed B).input A i ∧
      hB.act σ x.snd ∈ A (D.param B i ((D.power_stable B hD hB i).act σ x.fst))) ↔ _
    rw [ih, D.param_act B hD hB, ← hinv, (hB.act σ).injective.mem_set_image]

theorem act_input (i : ℕ) (σ : ArithmeticAut) :
    (D.power_stable B hD hB i).act σ '' (D.packed B).input A i = (D.packed B).input A i := by
  let e := (D.power_stable B hD hB i).act σ
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact e.injective.mem_set_image.trans (D.act_mem_input_iff B hD hB A hinv i σ x).symm

theorem input_definedOverAlgebraics (i : ℕ) (hc : IsClosed ((D.packed B).input A i)) :
    Chow.DefinedOverAlgebraics (D.power B i).M.chow ((D.packed B).input A i) :=
  ((D.power_stable B hD hB i).definedOverAlgebraics_iff_invariant hc).mpr (D.act_input B hD hB A hinv i)

omit hinv in
/-- Descent of the original relation is enough. The individual
fibers need not be defined over the algebraic numbers. -/
theorem equivariant_of_definedOverAlgebraics
    (hA : Chow.DefinedOverAlgebraics (D.M.segre B.M).chow {x | x.snd ∈ A x.fst})
    (σ : ArithmeticAut) (d : D.X) : hB.act σ '' A d = A (hD.act σ d) := by
  let E := D.M.stableOverAlgebraics_segre B.M hD hB
  let S := {x : D.M.Product B.M | x.snd ∈ A x.fst}
  have he : E.act σ '' S = S := E.image_eq_of_definedOverAlgebraics hA σ
  ext v
  obtain ⟨y, rfl⟩ := (hB.act σ).surjective v
  rw [(hB.act σ).injective.mem_set_image]
  let u : D.M.Product B.M := ⟨d,y⟩
  have hi : u ∈ S ↔ E.act σ u ∈ S := by
    conv_rhs => rw [← he]
    exact (E.act σ).injective.mem_set_image.symm
  rw [D.M.act_segre B.M hD hB σ u] at hi
  exact hi

omit hinv in
include hD hB in
theorem inputs_definedOverAlgebraics_of_relation
    (hA : Chow.DefinedOverAlgebraics (D.M.segre B.M).chow {x | x.snd ∈ A x.fst}) (i : ℕ) :
    Chow.DefinedOverAlgebraics (D.power B i).M.chow ((D.packed B).input A i) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty (D.M.Product B.M))
  have hc : D.ClosedFamily B A := (D.M.segre B.M).isClosed_of_described
    (Chow.described_of_definedOverAlgebraics ((D.M.segre B.M).coordinates_pos u) hA)
  exact D.input_definedOverAlgebraics B hD hB A (D.equivariant_of_definedOverAlgebraics B hD hB A hA) i
    (D.closed_inputs B A hc i)

end ZilberPink.Coordinates.ModelObj

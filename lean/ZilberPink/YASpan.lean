import ZilberPink.RepresentationTrace
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Integral span algebra of a matrix representation
-/

namespace ZilberPink.Trace
open Matrix
noncomputable section

variable {W ι : Type*} [Group W] [Fintype ι] [DecidableEq ι] (ρ : W →* Matrix ι ι ℤ)

abbrev order := Algebra.adjoin ℤ (Set.range ρ)

def orderRep : W →* order ρ where
  toFun a := ⟨ρ a, Algebra.subset_adjoin ⟨a,rfl⟩⟩
  map_one' := Subtype.ext (map_one ρ)
  map_mul' g h := Subtype.ext (map_mul ρ g h)

theorem order_span : (order ρ).toSubmodule = Submodule.span ℤ (Set.range ρ) := by
  rw [order, Algebra.adjoin_eq_span]
  change Submodule.span ℤ (Submonoid.closure (MonoidHom.mrange ρ : Set (Matrix ι ι ℤ)) :
    Set (Matrix ι ι ℤ)) = _
  rw [Submonoid.closure_eq]
  rfl

theorem orderRep_spans : Submodule.span ℤ (Set.range (orderRep ρ)) = ⊤ := by
  let j := (order ρ).val.toLinearMap
  have he : j '' Set.range (orderRep ρ) = Set.range ρ := (Set.range_comp j (orderRep ρ)).symm
  refine top_unique fun x _ => ?_
  have hx : x.val ∈ (order ρ).toSubmodule := x.property
  rw [order_span, ← he, ← Submodule.map_span] at hx
  obtain ⟨y,hy,he⟩ := hx
  exact (Subtype.ext he : y = x) ▸ hy

theorem order_finite_free : Module.Finite ℤ (order ρ) ∧ Module.Free ℤ (order ρ) := by
  obtain ⟨n,b⟩ := Submodule.basisOfPid (Matrix.stdBasis ℤ ι ι) (order ρ).toSubmodule
  exact ⟨Module.Finite.of_basis b,Module.Free.of_basis b⟩

def orderTrace : order ρ →ₗ[ℤ] ℤ := (traceLinearMap ι ℤ ℤ).comp (order ρ).val.toLinearMap

def castRep (K : Type*) [Field K] : W →* Matrix ι ι K :=
  (Int.castRingHom K).mapMatrix.toMonoidHom.comp ρ

theorem orderTrace_nondegenerate (K : Type*) [Field K] [CharZero K]
    [(Arithmetic.matrixRep (castRep ρ K)).IsSemisimpleRepresentation]
    (x : order ρ) (h : ∀ y, orderTrace ρ (x*y) = 0) : x = 0 := by
  let f := Int.castRingHom K
  let S := Submodule.span K (Set.range (castRep ρ K))
  have hspan (A : Matrix ι ι ℤ) (hA : A ∈ Submodule.span ℤ (Set.range ρ)) :
      f.mapMatrix A ∈ S := by
    induction hA using Submodule.span_induction with
    | mem A h =>
      obtain ⟨w,rfl⟩ := h
      exact Submodule.subset_span ⟨w,rfl⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add A B _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul r A _ ha => rw [map_zsmul]; exact S.toAddSubgroup.zsmul_mem ha _
  have hx : x.val ∈ (order ρ).toSubmodule := x.property
  rw [order_span] at hx
  have he : f.mapMatrix x.val = 0 := by
    apply Arithmetic.matrix_trace_separates (castRep ρ K) (hspan x.val hx)
    intro g
    have hg : (x.val * ρ g).trace = 0 := h (orderRep ρ g)
    change (f.mapMatrix x.val * f.mapMatrix (ρ g)).trace = 0
    rw [← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, hg, map_zero]
  apply Subtype.ext
  ext i j
  exact Int.cast_eq_zero.mp (show (x.val i j : K) = 0 from congrArg (fun B => B i j) he)

end
end ZilberPink.Trace

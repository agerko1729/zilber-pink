import ZilberPink.IntegerRelationsGraph

/-!
# Triangular integral equations for all arithmetic tangent directions
-/

namespace ZilberPink.ArithmeticDerivation

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

namespace IntegerRelations
open Specialization
variable {n k : ℕ} {x : Vec n} {a : Vec k} {u : ℂ}

variable (C : Chart x k)

theorem exists_roots : ∃ f : Fin n → Polynomial (Ring k),
    ∀ i, (f i).eval₂ (value (x ∘ C.idx)) (x i) = 0 ∧
      (f i).derivative.eval₂ (value (x ∘ C.idx)) (x i) ≠ 0 := by
  choose f hf using fun i => simple_root (TubeModel.independent_chart C) (dependent_cons C i)
  exact ⟨f,hf⟩

theorem triangular (f : Fin n → Polynomial (Ring k))
    (h : ∀ i, (f i).eval₂ (value (x ∘ C.idx)) (x i) = 0 ∧
      (f i).derivative.eval₂ (value (x ∘ C.idx)) (x i) ≠ 0) (v : Vec n) :
    v ∈ relationTangent x ↔ ∀ i, fderiv ℂ (fun z => MvPolynomial.eval z (lift (graph C.idx i (f i)))) x v = 0 := by
  let g := fun i => graph C.idx i (f i)
  have hz (i) : MvPolynomial.eval x (lift (g i)) = 0 := by
    rw [eval_lift,show g i = graph _ _ _ from rfl,graph_value]
    exact (h i).1
  have ha (u) (hu : u ∈ relationTangent x) (i) : fderiv ℂ (fun z => MvPolynomial.eval z (lift (g i))) x u = 0 :=
    (mem_relationTangent _ _).mp hu _ (algebraic_lift _) (hz i)
  refine ⟨ha v,fun he => ?_⟩
  let t := fderiv ℂ C.g 0 (v ∘ C.idx)
  have ht : t ∈ relationTangent x := by rw [←C.tangent_range];exact ⟨_,rfl⟩
  have hu : (v-t) ∘ C.idx = 0 := by
    change v ∘ C.idx - (fderiv ℂ C.g 0 (v ∘ C.idx)) ∘ C.idx = _
    rw [chart_projection,sub_self]
  suffices v = t by rwa [this]
  funext i
  have hd := graph_diff C.idx i (f i) x (v-t) hu
  rw [map_sub,he i,ha t ht i,sub_self] at hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left (h i).2)

theorem finite_integer_equations (x : Vec n) :
    ∃ q : Fin n → Ring n, (∀ i, value x (q i) = 0) ∧
      ∀ v, v ∈ relationTangent x ↔ ∀ i, fderiv ℂ (fun z => MvPolynomial.eval z (lift (q i))) x v = 0 := by
  obtain ⟨k,⟨D⟩⟩ := exists_chart x
  obtain ⟨f,hf⟩ := exists_roots D
  refine ⟨fun i => graph D.idx i (f i),fun i => ?_,triangular D f hf⟩
  rw [graph_value]
  exact (hf i).1
end IntegerRelations
end
end ZilberPink.ArithmeticDerivation

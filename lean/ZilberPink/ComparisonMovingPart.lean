import ZilberPink.ComparisonOrbitGraph
import ZilberPink.HeckeDegreeGraph
import ZilberPink.AALDescent

/-!
# The arithmetic part of a single-valued complex graph

Equations over the algebraic numbers give a possibly partial graph.
They contain every algebraic input-output pair and never specify
a value different from that of the original function.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter MvPolynomial Precision PrimeChart.ArithmeticProjection
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n m : ℕ} {M : ProjectiveModel X n} {f : X → ℂ}

def AlgebraicGraphPart (M : ProjectiveModel X n) (f : X → ℂ) : Set X :=
  M.value '' closure {x : M.Points | M.AlgebraicPoint (M.value x) ∧ IsAlgebraic ℚ (f (M.value x))}

theorem StableOverAlgebraics.partial_equations (hM : M.StableOverAlgebraics) (hf : IsClosed (M.scalarGraph f))
    (hc : Continuous (f ∘ M.value)) (j : Fin n) :
    ∃ E : Finset (MvPolynomial (Fin (n+1)) ℂ), (∀ p ∈ E, Algebraic p) ∧
      ∀ x, M.rep x j ≠ 0 →
        (x ∈ M.AlgebraicGraphPart f → ∀ p ∈ E, eval (Fin.cons (f x) (M.chart j x)) p = 0) ∧
        ∀ y, (∀ p ∈ E, eval (Fin.cons y (M.chart j x)) p = 0) → y = f x := by
  classical
  let F := fun (x : X) => (Fin.cons (f x) (M.chart j x) : Vec (n+1))
  let A := {x | M.rep x j ≠ 0 ∧ M.AlgebraicPoint x ∧ IsAlgebraic ℚ (f x)}
  have hi : Invariant (F '' A) := by
    rintro σ _ ⟨x,hx,rfl⟩
    have hh : ∀ i, IsAlgebraic ℚ (F x i) := Fin.forall_fin_succ.mpr ⟨hx.2.2,hM.chart_algebraic hx.2.1 hx.1⟩
    exact ⟨x,hx,funext fun i => (ArithmeticAut.fix σ (hh i)).symm⟩
  let V := {p : MvPolynomial (Fin (n+1)) ℂ // Algebraic p ∧ ∀ v ∈ F '' A, eval v p = 0}
  obtain ⟨E,hE⟩ := finite_nonzero_tests (fun p : V => p.val)
  refine ⟨E.image Subtype.val,?_,fun x hx => ⟨?_,?_⟩⟩
  · rintro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact q.property.1
  · rintro ⟨z,hz,rfl⟩ p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    have ht : ContinuousAt (F ∘ M.value) z := by
      apply continuousAt_pi.mpr
      intro i
      induction i using Fin.cases
      · exact hc.continuousAt
      rename_i i
      exact (continuous_apply i).continuousAt.comp (M.continuousAt_chart hx)
    by_contra hn
    have hv := (q.val.continuous_eval.continuousAt.comp ht).eventually_ne hn
    obtain ⟨t,⟨ht,hj⟩,ha⟩ := mem_closure_iff_nhds.mp hz _
      (inter_mem hv ((M.isOpen_points_chart j).mem_nhds hx))
    exact ht (q.property.2 _ ⟨M.value t,⟨hj,ha⟩,rfl⟩)
  obtain ⟨G,hG⟩ := scalarEquations_of_isClosed hf j
  intro y hy
  apply (hG x hx y).mpr
  intro p hp
  let q := (finSuccEquiv ℂ n).symm p
  have he (x : X) (y : ℂ) : eval (Fin.cons y (M.chart j x)) q = p.eval₂ (eval₂Hom (RingHom.id ℂ) (M.chart j x)) y := by
    unfold q
    rw [eval_eq_eval_mv_eval',AlgEquiv.apply_symm_apply,Polynomial.eval_map]
    rfl
  rw [← he]
  by_contra hn
  have hv : ∀ v ∈ F '' A, eval v q = 0 := by
    rintro _ ⟨t,ht,rfl⟩
    exact (he _ _).trans ((hG t ht.1 (f t)).mp rfl p hp)
  obtain ⟨r,hr,hh,hv⟩ := hi.separator hv hn
  obtain ⟨s,hs,ht⟩ := hE _ ⟨r,hr,hh⟩ hv
  exact ht (hy s.val (Finset.mem_image_of_mem _ hs))

end
end ZilberPink.Coordinates.ProjectiveModel

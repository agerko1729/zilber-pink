import ZilberPink.Arithmetic

/-!
# Trace separation under a change of coefficient field

The two extension fields need only share a base field.
Entrywise linear functionals carry the span into the span
and commute with taking traces against base-field matrices.
-/

namespace ZilberPink.Arithmetic

open Matrix Set

variable {k E F I J : Type*} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
    [Fintype I]

/-- Nondegeneracy tested only against the original matrices. -/
def TraceSeparates (R : J → Matrix I I E) : Prop :=
  ∀ A ∈ Submodule.span E (range R), (∀ j, (A * R j).trace = 0) → A = 0

omit [Fintype I] in
private theorem map_in_span (R : J → Matrix I I k) {A : Matrix I I E}
    (ha : A ∈ Submodule.span E (range fun j => (R j).map (algebraMap k E))) :
    ∀ f : E →ₗ[k] F, A.map f ∈ Submodule.span F (range fun j => (R j).map (algebraMap k F)) := by
  induction ha using Submodule.span_induction with
  | mem B hb =>
    obtain ⟨j, rfl⟩ := hb
    intro f
    have he : ((R j).map (algebraMap k E)).map f = f 1 • (R j).map (algebraMap k F) := by
      ext a b
      change f (algebraMap k E (R j a b)) = f 1 * algebraMap k F (R j a b)
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.smul_def, mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  | zero =>
    intro f
    rw [Matrix.map_zero f (map_zero f)]
    exact Submodule.zero_mem _
  | add A B _ _ hA hB =>
    intro f
    rw [Matrix.map_add f (map_add f)]
    exact Submodule.add_mem _ (hA f) (hB f)
  | smul a A _ hA =>
    intro f
    exact hA (f.comp (LinearMap.mulLeft k a))

theorem traceSeparates_change_field (R : J → Matrix I I k)
    (hF : TraceSeparates (fun j => (R j).map (algebraMap k F))) :
    TraceSeparates (fun j => (R j).map (algebraMap k E)) := by
  intro A ha hz
  have hh (f : E →ₗ[k] F) : A.map f = 0 := by
    refine hF _ (map_in_span R ha f) fun j => ?_
    have he (u : E) (a : k) : f (u * algebraMap k E a) = f u * algebraMap k F a := by
      rw [mul_comm u, ← Algebra.smul_def, map_smul, Algebra.smul_def, mul_comm]
    have ht := congrArg f (hz j)
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, map_sum, he, map_zero] using ht
  ext a b
  apply (Module.forall_dual_apply_eq_zero_iff k (A a b)).mp
  intro f
  apply (algebraMap k F).injective
  rw [map_zero]
  exact congrFun (congrFun (hh ((Algebra.linearMap k F).comp f)) a) b

end ZilberPink.Arithmetic

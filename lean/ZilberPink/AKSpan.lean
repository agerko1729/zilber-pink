import ZilberPink.AKTangent

/-!
# The rational tangent space spans each scalar extension

Only the finitely many entries of one matrix need to
be expanded in a rational basis. The coefficient field
can have infinite degree or be transcendental.
-/

namespace ZilberPink.Arithmetic

open Set

variable {r : ℕ} {K : Type*} [Field K]

def matrixTangent (S : Set (Square K r)) : Submodule K (Square K r) where
  carrier := {x | Tangent K S x}
  zero_mem' := fun _ _ _ _ => by simp
  add_mem' hx hy := fun d v p hp => by
    simp only [map_add, mul_add, Finset.sum_add_distrib, hx d v p hp, hy d v p hp, add_zero]
  smul_mem' c _ hx := fun d v p hp => by
    simp only [map_smul, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hx d v p hp, mul_zero]

variable [CharZero K] {S : Set (Square ℚ r)}

theorem matrix_mem_of_functionals {U : Submodule K (Square K r)} {A : Square K r}
    (h : ∀ f : K →ₗ[ℚ] ℚ, (A.map f).map (algebraMap ℚ K) ∈ U) : A ∈ U := by
  let L := Submodule.span ℚ (range (entries A))
  haveI : FiniteDimensional ℚ L := Module.Finite.span_of_finite ℚ (finite_range _)
  obtain ⟨g, hg⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  let b := Module.finBasis ℚ L
  let f := fun i => (b.coord i).comp g
  have he (x : L) : x.val = ∑ i, (b i).val * algebraMap ℚ K (f i x.val) := by
    have hi : g x.val = x := LinearMap.congr_fun hg x
    have hx := congrArg L.subtype (b.sum_repr x).symm
    simp only [map_sum, map_smul] at hx
    refine hx.trans (Finset.sum_congr rfl fun i _ => ?_)
    change b.repr x i • (b i).val = (b i).val * algebraMap ℚ K (b.repr (g x.val) i)
    rw [hi, Algebra.smul_def, mul_comm]
  have hh : A = ∑ i, (b i).val • (A.map (f i)).map (algebraMap ℚ K) := by
    ext j k
    have hk : A j k ∈ L := Submodule.subset_span ⟨finProdFinEquiv (j,k), entries_pair A j k⟩
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] using he ⟨A j k, hk⟩
  rw [hh]
  exact U.sum_mem fun i _ => U.smul_mem _ (h _)


theorem matrixTangent_baseChange (S : Set (Square ℚ r)) :
    matrixTangent (castSet K S) = Submodule.span K (castSet K (matrixTangent S : Set (Square ℚ r))) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro A hA
    change Tangent K (castSet K S) A at hA
    exact matrix_mem_of_functionals fun f => Submodule.subset_span ⟨_, hA.map_functional f, rfl⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact (tangent_map_iff B).mpr hB

theorem tangent_iff_span (A : Square K r) :
    Tangent K (castSet K S) A ↔ A ∈ Submodule.span K (castSet K {B | Tangent ℚ S B}) := by
  change A ∈ matrixTangent (castSet K S) ↔ _
  rw [matrixTangent_baseChange]
  rfl

end ZilberPink.Arithmetic

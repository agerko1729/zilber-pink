import ZilberPink.OPGraph
import ZilberPink.OPNormalized

/-!
# Algebraicity of an arrow from that of its graph

After an invertible change of basis, an algebraic presentation
of the graph forces the arrow to carry algebraic coordinates
in its source to algebraic coordinates in its target.
-/

namespace ZilberPink.OrbitDescent

variable {I μ ν ι : Type} {k : ℕ}

theorem AlgebraicColumns.map_mem {W : Submodule ℂ (I → ℂ)} (hW : AlgebraicColumns k W)
    {x : I → ℂ} (hx : x ∈ W) (σ : ArithmeticAut) : σ ∘ x ∈ W := by
  obtain ⟨C, _, hC, he⟩ := hW
  rw [← he] at hx ⊢
  obtain ⟨b, rfl⟩ := hx
  refine ⟨σ ∘ b, ?_⟩
  funext i
  change (∑ j, C i j * σ (b j)) = σ (∑ j, C i j * b j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, σ.fix (hC i j)]

variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem copyAction_injective (hA : A.det ≠ 0) : Function.Injective (copyAction μ A) := by
  have hi : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))
  intro x y h
  funext ⟨j,i⟩
  have he : A.mulVec (fun t => x (j,t)) = A.mulVec (fun t => y (j,t)) :=
    funext fun t => congrFun h (j,t)
  exact congrFun (hi he) i

theorem algebraic_of_graph {W : Submodule ℂ ((μ × ι) → ℂ)}
    (T : W →ₗ[ℂ] ((ν × ι) → ℂ)) (hA : A.det ≠ 0)
    (hg : AlgebraicColumns k ((graphMap T).range.map (copyAction (μ ⊕ ν) A)))
    (x : W) (hx : ∀ i, IsAlgebraic ℚ (copyAction μ A x.val i)) (i : ν × ι) :
    IsAlgebraic ℚ (copyAction ν A (T x) i) := by
  let F := copyAction (μ ⊕ ν) A
  have he : F (graphMap T x) ∈ (graphMap T).range.map F := ⟨_, ⟨x, rfl⟩, rfl⟩
  have hh (σ : ArithmeticAut) : σ (copyAction ν A (T x) i) = copyAction ν A (T x) i := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hg.map_mem he σ
    have hu : copyAction μ A y.val = copyAction μ A x.val := by
      funext ⟨j,a⟩
      exact (congrFun hy (Sum.inl j,a)).trans (σ.fix (hx (j,a)))
    have hxy : y = x := Subtype.ext (copyAction_injective hA hu)
    subst y
    exact (congrFun hy (Sum.inr i.1,i.2)).symm
  apply algebraic_of_finite_orbit
  exact (Set.finite_singleton _).subset (by rintro _ ⟨σ, rfl⟩; exact hh σ)

end ZilberPink.OrbitDescent

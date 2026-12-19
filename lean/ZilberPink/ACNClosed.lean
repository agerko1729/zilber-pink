import ZilberPink.ABLClosed
import ZilberPink.ACNReduction

/-!
# Geometric matrices in the dyadic closure

The test asks for containment in a topological closure
of integral matrices. It requires no polynomial density.
-/

namespace ZilberPink.RationalLocus

open Set PrincipalLevel DyadicOrbit.MatrixRows
noncomputable section

variable {r : ℕ} {G : Set (Coordinates.Mat r)} {Γ : Type} [Group Γ] (τ : Γ →* Square ℤ_[2] r)

theorem mem_of_integral_closure (hG : Coordinates.RationalGroup G) {S : Set (Square ℤ r)}
    (hS : ∀ A ∈ S, cast ℂ A ∈ G) (g : Γ) (hg : τ g ∈ closure (cast ℤ_[2] '' S)) :
    (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ points ℚ_[2] G := by
  let F := algebraMap ℤ_[2] ℚ_[2]
  constructor
  · exact ((Matrix.isUnit_iff_isUnit_det _).mp ((τ.toHomUnits g).isUnit.map F.mapMatrix)).ne_zero
  intro p hp
  let t := fun T : Square ℤ_[2] r => coordinates (T.map F)
  have ht : Continuous t := continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i.2).comp (continuous_apply i.1))
  have hc : IsClosed {T | MvPolynomial.eval₂ (algebraMap ℚ ℚ_[2]) (t T) p = 0} := by
    simp only [← MvPolynomial.eval_map]
    exact isClosed_eq ((MvPolynomial.continuous_eval _).comp ht) continuous_const
  apply closure_minimal _ hc hg
  rintro _ ⟨A,hA,rfl⟩
  have hn : A.det ≠ 0 := by
    intro he
    apply hG.det_ne (hS A hA)
    rw [PrincipalLevel.cast,← RingHom.map_det,he,map_zero]
  have he : (cast ℤ_[2] A).map F = cast ℚ_[2] A :=
    Matrix.ext fun i j => map_intCast F (A i j)
  change MvPolynomial.eval₂ _ (coordinates ((cast ℤ_[2] A).map F)) p = 0
  rw [he]
  exact (cast_mem ℚ_[2] G (hS A hA) hn).2 p hp

end
end ZilberPink.RationalLocus

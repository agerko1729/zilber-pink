import ZilberPink.PropagationTransport
import ZilberPink.InducedMatrix

/-!
# The index on total loops is controlled by the index on parameters
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.LineRestriction

open Energy.Characters Arithmetic DirectImage

variable {A : ModelObj} (R : A.M.LineRestriction) (x : R.curve.C.X)
    (D : FaithfulSpread A (R.curve.f x)) (E : FaithfulSpread R.curve.C x)
    {q : ℕ} (F : Family E.T.M.Points q)

theorem Transport.finite_of_parameters (φ : E.total →* D.total)
    (h : ∀ a, φ (E.toPointedSpread.fiberLoops a) = D.toPointedSpread.fiberLoops (R.curve.regular.loops x a))
    (hi : (D.toPointedSpread.baseLoops.comp φ).range.FiniteIndex) : φ.range.FiniteIndex := by
  let p := D.toPointedSpread.baseLoops
  let H := (p.comp φ).range
  have hk : p.ker ≤ φ.range := by
    rw [← D.exact_loops]
    rintro _ ⟨u,rfl⟩
    obtain ⟨v,rfl⟩ := R.curve.loops_at x u
    exact ⟨_,h v⟩
  letI : H.FiniteIndex := hi
  letI : (H.comap p).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,Subgroup.index_comap]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex (H := H) (K := p.range)).relIndex_ne_zero
  apply Subgroup.finiteIndex_of_le (H := H.comap p)
  rintro g ⟨a,ha⟩
  have he : p (φ a) = p g := ha
  have hh : (φ a)⁻¹ * g ∈ p.ker := by
    change p ((φ a)⁻¹ * g) = 1
    rw [map_mul,map_inv,he,inv_mul_cancel]
  simpa only [mul_inv_cancel_left] using φ.range.mul_mem (show φ a ∈ φ.range from ⟨a,rfl⟩) (hk hh)

end ProjectiveModel.LineRestriction

end
end ZilberPink.Coordinates

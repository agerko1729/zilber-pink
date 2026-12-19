import ZilberPink.DiskHeightForms

/-!
# Heights of tuples in number fields
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

open NumberField
open scoped NumberField
variable [CommRing R] {K : Type} [Field K] [NumberField K]

private theorem sum_infinite (f : InfinitePlace K → ℝ) :
    ∑ v : InfinitePlace K, v.mult * f v = ∑ σ : K →+* ℂ, f (InfinitePlace.mk σ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun σ => f (InfinitePlace.mk σ))]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_congr rfl (fun σ h => congrArg f (Finset.mem_filter.mp h).2),
    Finset.sum_const,nsmul_eq_mul,InfinitePlace.card_filter_mk_eq]

def arithmetic (φ : R →+* K) (t : Form R) : ℝ :=
  ((∑ σ : K →+* ℂ, t.value (fun x => ‖σ (φ x)‖)) +
    (∑ᶠ v : FinitePlace K, t.value (fun x => v (φ x)))) / Module.finrank ℚ K

theorem arithmetic_atom (φ : R →+* K) (x : R) :
    arithmetic φ (.atom x) = LineApprox.absoluteHeight (φ x) := by
  unfold LineApprox.absoluteHeight
  rw [NumberField.logHeight₁_eq,sum_infinite]
  unfold arithmetic
  simp only [Form.value]
  congr 2
  · apply Finset.sum_congr rfl
    intro σ _
    exact (Real.posLog_eq_log_max_one (norm_nonneg _)).symm
  apply finsum_congr
  intro v
  exact (Real.posLog_eq_log_max_one (v.val.nonneg _)).symm

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments

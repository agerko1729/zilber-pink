import ZilberPink.TubeExceptionalMatch
import ZilberPink.ChartSpecialization

/-!
# Algebraic coordinates are constant on the arithmetic envelope
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

theorem Envelope.specializes (t : D.T.X) :
    Specialization.Specializes (D.T.M.chart D.j (D.T.M.value D.b)) (D.T.M.chart D.j t) := by
  apply (D.T.M.mem_arithmeticClosure_iff_chart (D.hj _) (D.hj t)).mp
  rw [D.generic]
  exact mem_univ _

theorem Envelope.constant_coordinate (t : D.T.X) (i : Fin D.T.n)
    (hi : IsAlgebraic ℚ (D.T.M.chart D.j (D.T.M.value D.b) i)) :
    D.T.M.chart D.j t i = D.T.M.chart D.j (D.T.M.value D.b) i := by
  let a : algebraicClosure ℚ ℂ := ⟨_,mem_algebraicClosure_iff.mpr hi⟩
  have hh := D.specializes t (MvPolynomial.X i - MvPolynomial.C a)
  simp only [MvPolynomial.eval₂_sub,MvPolynomial.eval₂_X,MvPolynomial.eval₂_C,sub_eq_zero] at hh
  exact hh rfl

theorem Envelope.dimension_one (i : Fin P.card)
    (hf : Injective (fun t => D.T.M.chart D.j t ∘ D.s))
    (ha : ∀ j, j ≠ i → IsAlgebraic ℚ (D.T.M.chart D.j (D.T.M.value D.b) (D.s j))) :
    (Order.height (whole D.T.X)).toNat ≤ 1 := by
  have hi : Injective (D.v i).f := by
    intro x y h
    apply hf
    funext j
    by_cases he : j = i
    · subst j
      have ht : (D.v i).value (D.T.M.point x) = (D.v i).value (D.T.M.point y) := congrArg coord h
      simpa only [D.site,comp_apply] using ht
    exact (D.constant_coordinate x _ (ha j he)).trans (D.constant_coordinate y _ (ha j he)).symm
  have hd : sdim (whole D.T.X) ≤ 1 := by
    rw [← (D.v i).regular.sdim_imageClosure_eq_of_injOn _ hi.injOn,← sdim_whole ∅]
    exact (sdim_strictMono (smooth ∅).1).monotone (le_whole _)
  exact_mod_cast (show ((Order.height (whole D.T.X)).toNat : ℤ) ≤ 1 from hd)

end TubeModel
end
end ZilberPink.Coordinates

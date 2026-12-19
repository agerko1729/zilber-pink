import ZilberPink.NFPencil
import ZilberPink.WeilTransport

/-!
# The comparison pencil and the Weil form

On real flat vectors the total energy equals the
quadratic form of the Weil matrix. On a coordinate
vector this is its diagonal entry.
-/

namespace ZilberPink.Coordinates.FixedPart.Layers

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {v : Vec r} {e : ℝ} (J : Layers w a)

theorem total_weil (he : 0 < e) (hB : Polarized w a Q B) (hv : star v = v) :
    (J.pencil e he).total Q B v = MetricCompact.quadratic (weilForm w a Q B) v := by
  rw [J.total_eq he hB hv,MetricCompact.quadratic,weilForm,weil_metric_formula hB,Complex.re_sum]
  symm
  change (∑ p ∈ Finset.univ.image a, mass w a Q B v p) = _
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact J.center i
  intro p _ hp
  by_contra h
  obtain ⟨i,hi⟩ := label_of_mass h
  exact hp (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)

theorem total_single (he : 0 < e) (hB : Polarized w a Q B) (i : Fin r) :
    (J.pencil e he).total Q B (Pi.single i 1) = (weilForm w a Q B i i).re := by
  rw [J.total_weil he hB (by simp),MetricCompact.quadratic,Pi.star_single,star_one,
    Matrix.mulVec_single_one,single_one_dotProduct,Matrix.col_apply]

end ZilberPink.Coordinates.FixedPart.Layers

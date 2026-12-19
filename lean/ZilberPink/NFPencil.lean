import ZilberPink.NFBound
import ZilberPink.NCCauchy

/-!
# The polarization estimate for fixed vectors

The tilted cut energies add up to the squared Hodge
norm. Their paired quadratic errors have constant
coefficient four. Cauchy--Schwarz on adjacent layers
and the strict tilt bound leave room for a negative
power of the norm.
-/

namespace ZilberPink.Coordinates.FixedPart

open FiniteMonodromy

variable {r : ℕ}

theorem Layers.exists_good_pencil {w : ℤ} {a : Fin r → ℤ} (J : Layers w a) :
    ∃ e : ℝ, ∃ he : 0 < e, (J.pencil e he).Good := by
  obtain ⟨e, he, ht⟩ := J.exists_tilt
  refine ⟨e,he,?_⟩
  intro Q B hB v hv hn
  constructor
  · rw [J.total_eq he hB hv]
    exact Finset.sum_pos' (fun p _ => mass_nonneg hB v p) (J.exists_mass_pos hB hn)
  rintro g hg ⟨p, hp, hg'⟩
  let X := ∑ q ∈ J.edges, J.coeff e q^2 * mass w a Q B v (q - 1)
  let Y := ∑ q ∈ J.edges, energy w (q - 1) Q (g q)
  have hy : 0 < Y := Finset.sum_pos' (fun q hq => energy_nonneg hB (hg q hq))
    ⟨p, hp, hB.positive _ _ (hg p hp) hg'⟩
  have hx : (1 + 2 * e) * X < 4 * (J.pencil e he).total Q B v := J.strict_bound he ht hB hv hn
  change (1 + 2 * e) * ‖∑ q ∈ J.edges, (J.coeff e q : ℂ) * cross w q Q v (g q)‖ ^ 2 <
    4 * (J.pencil e he).total Q B v * ∑ q ∈ J.edges, J.coeff e q *
      (energy w q Q (star (g (w + 1 - q))) - energy w q Q (g q))
  rw [J.sum_errors e g hg]
  calc
    _ ≤ (1 + 2 * e) * (4 * X * Y) :=
      mul_le_mul_of_nonneg_left (weighted_cross_bound hB J.edges (J.coeff e) v g hg) (by linarith)
    _ = ((1 + 2 * e) * X) * (4 * Y) := by ring
    _ < 4 * (J.pencil e he).total Q B v * (4 * Y) := mul_lt_mul_of_pos_right hx (by linarith)

theorem exists_goodPencil (w : ℤ) (a : Fin r → ℤ) : ∃ D : Pencil w a, D.Good := by
  obtain ⟨J⟩ := exists_layers w a
  obtain ⟨e,he,h⟩ := J.exists_good_pencil
  exact ⟨J.pencil e he,h⟩

end ZilberPink.Coordinates.FixedPart

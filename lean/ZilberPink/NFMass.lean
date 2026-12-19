import ZilberPink.NFWeights
import ZilberPink.NCEnergy

/-!
# Opposite Hodge layers have equal mass on a real vector

The weighted sum of signed projection energies is the
positive Hodge norm squared. It is independent of the tilt.
-/

namespace ZilberPink.Coordinates.FixedPart

open SplitAnalytic FiniteMonodromy

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {v : Vec r}

theorem label_of_nonzero (hv : v ∈ piece a B p) (hn : v ≠ 0) : ∃ i, a i = p := by
  by_contra! hh
  obtain ⟨u, hu, rfl⟩ := hv
  have he : u = 0 := funext fun i => hu i (hh i)
  exact hn (by rw [he, Matrix.mulVec_zero])

noncomputable def mass (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r)
    (v : Vec r) (p : ℤ) : ℝ := energy w p Q (hodgeComponent a B v p)

theorem label_of_mass (hp : mass w a Q B v p ≠ 0) : ∃ i, a i = p :=
  label_of_nonzero (hodgeComponent_mem ..) (fun h => hp (by rw [mass, h, energy_zero]))

theorem mass_nonneg (hB : Polarized w a Q B) (v : Vec r) (p : ℤ) : 0 ≤ mass w a Q B v p :=
  energy_nonneg hB (hodgeComponent_mem ..)

theorem mass_flip (hB : Polarized w a Q B) (hv : star v = v) (p : ℤ) :
    mass w a Q B v (w - p) = mass w a Q B v p := by
  have h := star_hodgeComponent hB v p
  rw [hv] at h
  rw [mass, mass, ← h, energy_star]

namespace Layers

variable (J : Layers w a)

theorem exists_mass_pos (hB : Polarized w a Q B) (hn : v ≠ 0) :
    ∃ p ∈ J.indices, 0 < mass w a Q B v p := by
  by_contra! h
  apply hn
  rw [← sum_hodgeComponent a hB.basis v]
  apply Finset.sum_eq_zero
  rintro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  by_contra he
  exact (h _ (J.center i)).not_gt (hB.positive _ _ (hodgeComponent_mem ..) he)

theorem paired_sum (hB : Polarized w a Q B) (hv : star v = v) (f : ℤ → ℝ) :
    2 * (∑ p ∈ J.indices, f p * mass w a Q B v p) =
      ∑ p ∈ J.indices, (f p + f (w - p)) * mass w a Q B v p := by
  have h := sum_flip J.symm (fun p => f p * mass w a Q B v p)
  simp only [mass_flip hB hv] at h
  simp only [add_mul, Finset.sum_add_distrib, h, two_mul]

theorem total_eq {e : ℝ} (he : 0 < e) (hB : Polarized w a Q B) (hv : star v = v) :
    (J.pencil e he).total Q B v = ∑ p ∈ J.indices, mass w a Q B v p := by
  change (∑ p ∈ J.edges, J.coeff e p * energy w p Q ((projector a B p).mulVec v)) = _
  rw [J.sum_coeff]
  simp only [← energy_component hB]
  change (∑ p ∈ J.indices, J.weight e p * mass w a Q B v p) = _
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [J.paired_sum hB hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hp => by rw [J.weight_flip e hp]

end Layers
end ZilberPink.Coordinates.FixedPart

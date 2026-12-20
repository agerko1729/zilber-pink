import ZilberPink.BoundaryCMInverse

/-!
# Reciprocal distances in an inverted coordinate chart
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

def flip (s : Finset (Fin k)) (x : Vec k) (i : Fin k) := if i ∈ s then (x i)⁻¹ else x i

/-- The chart has affine coordinate $1/j$ on the indicated slots. -/
def chart (s : Finset (Fin k)) (A : Set (Vec k)) := flip s '' {x ∈ A | ∀ i ∈ s, x i ≠ 0}

theorem chart_mono (s : Finset (Fin k)) : Monotone (chart s) :=
  fun _ _ h => image_mono fun _ hx => ⟨h hx.1,hx.2⟩

theorem chart_algebraic (s : Finset (Fin k)) {A : Set (Vec k)} (h : ∀ x ∈ A, ∀ i, IsAlgebraic ℚ (x i)) :
    ∀ y ∈ chart s A, ∀ i, IsAlgebraic ℚ (y i) := by
  rintro _ ⟨x,hx,rfl⟩ i
  unfold flip
  split_ifs
  · exact IsAlgebraic.inv_iff.mpr (h x hx.1 i)
  exact h x hx.1 i

private theorem inverse_change {x c : ℂ} (hx : x ≠ 0) (hc : c ≠ 0) (h : x⁻¹ ≠ c) :
    (x⁻¹-c)⁻¹ = -c⁻¹ + (-c⁻¹*c⁻¹) * (x-c⁻¹)⁻¹ := by
  have hn : x ≠ c⁻¹ := fun he => h (by rw [he,inv_inv])
  have ha : x*c ≠ 1 := by intro he; exact hn (eq_inv_of_mul_eq_one_left he)
  field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr ha.symm]
  ring

variable {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (σ : ℕ → ℂ ≃+* ℂ)
include hm in
theorem Small.flipped {c : ℂ} (hc : IsAlgebraic ℚ c) (h₀ : c ≠ 0) {x : ℕ → ℂ}
    (hx : ∀ n, x n ∈ exceptional) (hi : ∀ n, discIndex (x n) ≤ m n)
    (hz : ∀ n, jInvariant (x n) ≠ 0) (hn : ∀ n, (jInvariant (x n))⁻¹ ≠ c) :
    Small m (fun n => σ n (((jInvariant (x n))⁻¹-c)⁻¹)) := by
  have hg := IsAlgebraic.inv_iff.mpr hc
  have hb := Small.inverse hm σ hg hx hi (fun n he => hn n (by rw [he,inv_inv]))
  have ha := Small.conjugate hm σ hg.neg
  have hd := Small.conjugate hm σ (hg.neg.mul hg)
  have he (n) := inverse_change (hz n) h₀ (hn n)
  simp only [he,map_add,map_mul]
  simpa only [map_mul] using ha.add hm (hd.mul hb)

end
end ZilberPink.Legendre.RealCM.Boundary

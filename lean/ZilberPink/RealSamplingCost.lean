import ZilberPink.RealSamplingLex
import ZilberPink.PointSheetDyadic

/-!
# Subpower arithmetic cost of a lexicographic maximum
-/

namespace ZilberPink.Precision.RealSampling

open Filter Coordinates MvPolynomial PrimeChart Separation Locus
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {S : ℕ → Set (Vec n)}

def Small (L : Ultrafilter ℕ) (u : ℕ → ℕ) (x : ℕ → Vec n) : Prop :=
  ∃ b : ℕ → ℕ, Subpower L b u ∧ ∀ᶠ a in (L : Filter ℕ), ArithmeticCost (x a) (b a) (b a)

theorem small_of_singleton (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)
    (he : ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ PrimeChart.locus (N.prime a), w = x a) : Small L u x := by
  have h := MaximalSystem.SeparatedAt.of_singleton N hu he
  obtain ⟨j,_,b,hb,ht⟩ := N.exists_coarseBox hu h.moderate h.gap (subpower_const hu 1)
  let g := Module.finrank ℚ Gaussian.field
  have hg := (subpower_const hu g).mul hb
  have hh := hb.mul (Subpower.add hu ((subpower_const hu 3).mul hb) (subpower_const hu 2))
  refine ⟨_,hg.max hh,?_⟩
  filter_upwards [he,ht] with a he ht
  obtain ⟨B⟩ := ht
  obtain ⟨t,ht,hc⟩ := B.sheet.exists_dyadic_sample B.fits B.size B.lift
  rw [he _ (B.sheet.mem_locus ht)] at hc
  exact hc.mono ((Nat.mul_le_mul_left g B.cost_le).trans (le_max_left ..))
    ((Nat.mul_le_mul B.cost_le (Nat.add_le_add_right (Nat.mul_le_mul_left 3 B.digits_le) _)).trans (le_max_right ..))

theorem small_of_lexMax (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hx : ∀ᶠ a in (L : Filter ℕ), star (x a) = x a) (h : ContainsRealGerm N S)
    (hm : ∀ᶠ a in (L : Filter ℕ), LexMax (S a) (x a)) : Small L u x :=
  small_of_singleton N hu (singleton_of_lexMax N hu hx h hm)

def Stable (L : Ultrafilter ℕ) (u : ℕ → ℕ) (S : ℕ → Set (Vec n)) : Prop :=
  ∀ x : ℕ → Vec n, (∀ᶠ a in (L : Filter ℕ), x a ∈ S a) → ∀ N : MaximalSystem L u x, ContainsRealGerm N S

theorem Stable.sample (h : Stable L u S) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ᶠ a in (L : Filter ℕ), ∃ y ∈ S a, star y = y ∧ LexMax (S a) y) :
    ∃ x, Small L u x ∧ ∀ᶠ a in (L : Filter ℕ), x a ∈ S a ∧ star (x a) = x a ∧ LexMax (S a) (x a) := by
  classical
  let x := fun a => if h : ∃ y ∈ S a, star y = y ∧ LexMax (S a) y then h.choose else 0
  have hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ S a ∧ star (x a) = x a ∧ LexMax (S a) (x a) :=
    hm.mono fun a ha => by rw [show x a = ha.choose from dif_pos ha]; exact ha.choose_spec
  obtain ⟨N⟩ := exists_maximalSystem hu x
  exact ⟨x,small_of_lexMax N hu (hx.mono fun _ h => h.2.1) (h x (hx.mono fun _ h => h.1) N)
    (hx.mono fun _ h => h.2.2),hx⟩

end
end ZilberPink.Precision.RealSampling

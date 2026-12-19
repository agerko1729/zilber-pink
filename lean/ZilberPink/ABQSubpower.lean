import ZilberPink.ABQUniform
import ZilberPink.ABQDigits

/-!
# Subpower index and marking degree in a fixed variation

A subpower bound on the relative geometric indices
gives one common clearing shift of vanishing normalized
length. The number of markings at any such length is
itself subpower.
-/

namespace ZilberPink.Coordinates.Variation

open Set MatrixWords
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

open Module RationalLocus DyadicOrbit DyadicOrbit.MatrixRows Filter
open scoped Topology

variable {V hs z} (h : V.FullMonodromyLie hs z) (x : X) (d : ℕ)
    {l : Filter ℕ} {u N : ℕ → ℕ} (hu : Tendsto u l atTop)

include h hu in
theorem FullMonodromyLie.subpower_shift (hn : Subpower l N u) :
    ∃ s : ℕ → ℕ, Tendsto (fun i => digits (u i) (s i)) l (𝓝 0) ∧
      ∀ (i : ℕ) {Γ : Type} [Group Γ] (τ : Γ →* Square ℤ_[2] r),
        (∀ g, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ points ℚ_[2] (V.genericGroup x)) →
        let J := τ.toHomUnits.range.relIndex (V.dyadicLoops hs x).toHomUnits.range
        J ≠ 0 → J ≤ N i → (action τ d).index ≤ 2^(s i) ∧ (action τ d).Clears (s i) := by
  let q := finrank ℂ (Jets.groupPolynomials (V.genericGroup x) d)
  obtain ⟨t,ht⟩ := h.uniform_dyadic_index x d
  let s := fun i => subgroupCost q (max (N i) 1) t
  have hpos : ∀ᶠ i in l, max (N i) 1 ≠ 0 := Eventually.of_forall (fun _ => (zero_lt_one.trans_le (le_max_right _ _)).ne')
  have hh := subpower_cost hu (hn.max (subpower_const hu 1)) hpos q t
  refine ⟨s,(digits_tendsto_iff hu).mpr hh,fun i Γ _ τ hτ hne hi => ?_⟩
  have he : (action τ d).index ≤ 2^(s i) :=
    (ht τ hτ hne).trans (Nat.pow_le_pow_right (by decide) (subgroupCost_mono q t (hi.trans (le_max_left _ _))))
  exact ⟨he,(action τ d).clears_of_bound (separates τ d) he⟩

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace Action

open Filter
open scoped Topology

theorem subpower_level {Γ E : ℕ → Type} [∀ i, Group (Γ i)] [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    (A : ∀ i, Action (Γ i) (E i)) (S : ∀ i, (A i).Translates) {l : Filter ℕ} {u s : ℕ → ℕ}
    (hu : Tendsto u l atTop) (hs : Tendsto (fun i => digits (u i) (s i)) l (𝓝 0))
    {q : ℕ} (hq : ∀ᶠ i in l, finrank R (E i) ≤ q) :
    Subpower l (fun i => ((A i).level (s i)).index) u := by
  have h := ((digits_tendsto_iff hu).mp hs).pow (q^2)
  intro j
  filter_upwards [h j,hq] with i hi hqi
  refine (Nat.pow_le_pow_left (((S i).index_level_le _).2.trans ?_) _).trans hi
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqi 2))

end Action

end
end ZilberPink.DyadicOrbit

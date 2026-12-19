import ZilberPink.ABHGrowth
import ZilberPink.AAWEstimate

/-!
# Height bounds restricted to optimal arithmetic members

The exponent may depend on the fixed closed input.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r}

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {A : Set X} {Z : ℕ → Subvariety X}

def OptimalHeightBound (V : Variation M r) (A : Set X) : Prop :=
  ∃ N : ℕ, ∀ Z ∈ optima V.data.e (M.arithmeticInside A), V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N

theorem HasIntrinsicEstimate.optimalHeightBound (h : V.HasIntrinsicEstimate A) : V.OptimalHeightBound A := by
  obtain ⟨N,hN⟩ := (V.hasIntrinsicEstimate_iff_polynomial A).mp h
  exact ⟨N,fun Z hZ => hN Z hZ.1.1 hZ.1.2⟩

theorem optimalHeightBound_of_finite (h : (optima V.data.e (M.arithmeticInside A)).Finite) :
    V.OptimalHeightBound A := by
  obtain ⟨N,hN⟩ := (h.image V.intrinsicHeight).bddAbove
  refine ⟨N,fun Z hZ => (hN (mem_image_of_mem _ hZ)).trans ?_⟩
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)

theorem OptimalHeightBound.subpower (h : V.OptimalHeightBound A) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A))
    (hc : Subpower I (M.chartCost ∘ Z) u) : Subpower I (V.intrinsicHeight ∘ Z) u := by
  obtain ⟨N,hN⟩ := h
  have hb := ((subpower_const hu 2).add hu hc).pow N
  intro k
  exact (hb k).mono fun a h => (Nat.pow_le_pow_left (hN _ (hz a)) k).trans h

theorem OptimalHeightBound.not_affine_growth (h : V.OptimalHeightBound A)
    (hM : M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A)) : ¬ V.HasAffineWithinPower I Z := by
  rintro ⟨u,g,k,hu,hg,hpow,⟨e⟩⟩
  obtain ⟨_,hl⟩ := e.arithmetic_optimal_lowCuts ⟨hg,hu⟩ hM hA (.of_forall hz)
  have hh := h.subpower hu hz hl
  obtain ⟨a,ha,ha'⟩ := (((hl.max hh) (2*k+1)).and hpow).exists
  let b := max (M.chartCost (Z a)) (V.intrinsicHeight (Z a))
  have hb : 1 < b := (V.two_le_intrinsicHeight (Z a)).trans (le_max_right _ _)
  have he : b^(2*k+1) ≤ (b^2)^k := ha.trans ha'
  rw [← pow_mul] at he
  exact he.not_gt (pow_lt_pow_right₀ hb (by omega))

end
end ZilberPink.Coordinates.Variation

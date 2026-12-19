import ZilberPink.ABMDiagonal
import ZilberPink.ABNTransport

/-!
# Generic tensor heights on a lifted sector

The constants depend on the sector and the reference
polarization. They are uniform over subvarieties and all
compatible integral isometric copies of their generic groups.
-/

namespace ZilberPink.Coordinates.Variation

open Tensor Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {k : ℕ} {x : X}
    (S : HolomorphicSector M x K k)

private theorem growth_ge_one {A : ℕ} (hA : 1 ≤ A) (m : ℕ) (z : Vec k) :
    1 ≤ (A : ℝ) * (1 + ‖z‖)^m := by
  have ha : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  exact ha.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))

private theorem compose_growth {C N A b H : ℕ} (hA : 1 ≤ A) (m : ℕ) (z : Vec k)
    (h : (b : ℝ) ≤ C * ((A : ℝ) * (1 + ‖z‖)^m)^N * H ∧ H ≤ C * b) :
    (b : ℝ) ≤ (C * A^N : ℕ) * (1 + ‖z‖)^(m*N) * H ∧ H ≤ (C * A^N) * b := by
  constructor
  · simpa only [Nat.cast_mul,Nat.cast_pow,pow_mul,mul_pow,mul_assoc] using h.1
  exact h.2.trans (Nat.mul_le_mul_right _ (le_mul_of_one_le_right' (one_le_pow₀ hA)))

include hs in
theorem sector_intrinsicHeight :
    ∃ C N : ℕ, ∀ (p : K) (z : Vec k), (∀ i, 1 ≤ (z i).im) →
      ∀ (y : X) (γ : Path (M.point y) (M.point x)), S.lift (p,z) = ⟨M.point y,.mk γ.symm⟩ →
      ∀ (Z : Subvariety X) (v : X), v ∈ (Z : Set X) → V.dimPointLie v = V.data.g Z →
      ∀ e : RationalChange r, e.integral →
      (∀ s t, pairing (V.Q x) (e.l.mulVec s) (e.l.mulVec t) = pairing (V.Q v) s t) →
      pointGroup V.weight V.label (V.transportedFrame γ).val ⊆ e.act '' V.markedGroup v v →
      let b := pointBasisHeight V.weight V.label (e.l * V.H v v)
      (b : ℝ) ≤ C * (1 + ‖z‖)^N * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * b := by
  obtain ⟨A,m,hA,hW⟩ := V.sector_diagonal hs S
  obtain ⟨C,N,h⟩ := V.polynomial_intrinsicHeight_real hs x
  refine ⟨C * A^N,m*N,fun p z hz y γ hγ Z v hv hm e he hp hg => ?_⟩
  exact compose_growth hA m z (h _ _ (V.polarized_transportedFrame γ) (growth_ge_one hA m z)
    (hW p z hz y γ hγ) Z v hv hm e he hp hg)

include hs in
theorem sector_transported_height :
    ∃ C N : ℕ, ∀ (p : K) (z : Vec k), (∀ i, 1 ≤ (z i).im) →
      ∀ (y : X) (γ : Path (M.point y) (M.point x)), S.lift (p,z) = ⟨M.point y,.mk γ.symm⟩ →
      ∀ (Z : Subvariety X) (v : X), y ∈ (Z : Set X) → v ∈ (Z : Set X) → V.dimPointLie v = V.data.g Z →
      ∃ δ : Path (M.point v) (M.point y), Set.range δ ⊆ M.value ⁻¹' (Z : Set X) ∧
        pointGroup V.weight V.label (V.transportedFrame γ).val ⊆
          pointGroup V.weight V.label (V.transportedFrame (δ.trans γ)).val ∧
        let b := pointBasisHeight V.weight V.label (V.transportedFrame (δ.trans γ)).val
        (b : ℝ) ≤ C * (1 + ‖z‖)^N * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * b := by
  obtain ⟨A,m,hA,hW⟩ := V.sector_diagonal hs S
  obtain ⟨C,N,h⟩ := V.polynomial_transported_height hs x
  refine ⟨C * A^N,m*N,fun p z hz y γ hγ Z v hy hv hm => ?_⟩
  obtain ⟨δ,hδ,hg,hh⟩ := h y γ _ (growth_ge_one hA m z) (hW p z hz y γ hγ) Z v hy hv hm
  exact ⟨δ,hδ,hg,compose_growth hA m z hh⟩

end
end ZilberPink.Coordinates.Variation

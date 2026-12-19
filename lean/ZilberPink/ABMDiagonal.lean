import ZilberPink.ABMSector

/-!
# Uniform growth of the diagonal in an integral marking

The constants are common to all coordinates, parameters
and choices of a path representing the lift. The rank
and the number of half-plane coordinates can be zero.
-/

namespace ZilberPink.Coordinates.Variation

open FixedPart
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {k : ℕ} {x : X}

include hs

theorem sector_diagonal (S : HolomorphicSector M x K k) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ (p : K) (z : Vec k), (∀ i, 1 ≤ (z i).im) →
      ∀ (y : X) (γ : Path (M.point y) (M.point x)), S.lift (p,z) = ⟨M.point y,.mk γ.symm⟩ →
      ∀ i, (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤
        (C:ℝ) * (1+‖z‖)^N := by
  obtain ⟨J⟩ := exists_layers V.weight V.label
  obtain ⟨e,he,hD⟩ := J.exists_good_pencil
  have hv (i : Fin r) : star (Pi.single i 1 : Vec r) = Pi.single i 1 := by simp
  have hn (i : Fin r) : (Pi.single i 1 : Vec r) ≠ 0 := by
    intro h
    simpa using congrFun h i
  choose C N h using fun i => V.sector_total hs S hD (hv i) (hn i)
  refine ⟨1 + Finset.univ.sup C,Finset.univ.sup N,Nat.le_add_right ..,fun p z hz y γ hγ i => ?_⟩
  rw [← J.total_single he (V.polarized_transportedFrame γ)]
  refine (h i p z hz y γ hγ).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · apply Nat.cast_le.mpr
    exact (Finset.le_sup (f := C) (Finset.mem_univ i)).trans (Nat.le_add_left ..)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
    (Finset.le_sup (f := N) (Finset.mem_univ i))

end
end ZilberPink.Coordinates.Variation

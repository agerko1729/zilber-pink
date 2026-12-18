import ZilberPink.OrbitConstancy

/-!
# Linear equations on the strictly lowering Lie directions

For nested rational groups containing a fixed Hodge torus,
the difference of their orbit ranks counts linear tests
for membership in the smaller space of lowering directions.
-/

namespace ZilberPink.Coordinates

open Module

variable {r : ℕ} {G H : Set (Mat r)} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}

private theorem equations_of_le {U W : Submodule ℂ (Mat r)} (h : U ≤ W) :
    ∃ (k : ℕ) (q : Mat r →ₗ[ℂ] Vec k), k + finrank ℂ U = finrank ℂ W ∧
      ∀ T ∈ W, q T = 0 ↔ T ∈ U := by
  let D := U.mkQ.comp W.subtype
  let e := (finBasis ℂ D.range).equivFun
  let q := e.toLinearMap.comp (D.rangeRestrict.comp W.subtype.leftInverse)
  have hr : D.range = W.map U.mkQ := by
    rw [show D = U.mkQ.comp W.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
  refine ⟨_, q, ?_, fun T hT => ?_⟩
  · have h' := Filtered.map_add_kernel U.mkQ W
    rwa [Submodule.ker_mkQ, inf_eq_right.mpr h, ← hr] at h'
  · have he : W.subtype.leftInverse T = ⟨T, hT⟩ :=
      LinearMap.leftInverse_apply_of_inj W.ker_subtype ⟨T, hT⟩
    change e (D.rangeRestrict (W.subtype.leftInverse T)) = 0 ↔ _
    rw [he, e.map_eq_zero_iff, Subtype.ext_iff]
    change U.mkQ T = 0 ↔ T ∈ U
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

/-- Membership in the small Lie algebra for a lowering element
of the large Lie algebra, tested by exactly the orbit rank difference. -/
theorem exists_lower_equations (hH : RationalGroup H) (hG : RationalGroup G) (hHG : H ⊆ G)
    (hB : B.det ≠ 0) (hT : hodgeTorus w a B ⊆ H) :
    ∃ (k : ℕ) (q : Mat r →ₗ[ℂ] Vec k),
      (k : ℤ) = Filtered.rank (parabolicSpace a B) (lieSpace hG) -
        Filtered.rank (parabolicSpace a B) (lieSpace hH) ∧
      ∀ T ∈ lieSpace hG, (∀ i j, a j ≤ a i → sandwich B⁻¹ B T i j = 0) →
        (q T = 0 ↔ T ∈ lieSpace hH) := by
  obtain ⟨W⟩ := exists_weights a
  let N := negative w B W
  obtain ⟨k, q, hk, he⟩ := equations_of_le
    (show (lieSpace hH).map N ≤ (lieSpace hG).map N from Submodule.map_mono (lieSpace_mono hH hG hHG))
  refine ⟨k, q, ?_, fun T ht hl => ?_⟩
  · have h₁ := Filtered.map_add_kernel N (lieSpace hH)
    have h₂ := Filtered.map_add_kernel N (lieSpace hG)
    have heq : N.ker = parabolicSpace a B := negative_ker W hB
    rw [heq] at h₁ h₂
    unfold Filtered.rank
    omega
  · have hu := isUnit_iff_ne_zero.mpr hB
    have hn : N T = T := by
      apply sandwich_inj hu
      ext i j
      rw [show N = negative w B W from rfl, negative_entry w B W hu]
      split_ifs with h
      · rfl
      · exact (hl i j (le_of_not_gt h)).symm
    rw [he T ⟨T, ht, hn⟩]
    constructor
    · rintro ⟨T', ht', rfl⟩
      exact negative_mem W hB hH hT ht'
    · exact fun h => ⟨T, h, hn⟩

end ZilberPink.Coordinates

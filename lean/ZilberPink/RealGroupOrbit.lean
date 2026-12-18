import ZilberPink.IntegralFlags
import ZilberPink.RealOrbitGerm

/-!
# Real group actions on polarized flags

The real matrices joined to the identity in a rational group
are closed under products and inverses. In a similitude group,
their translates of a polarized splitting remain polarized.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {a : Fin r → ℤ} {S T A B C : Mat r} {G : Set (Mat r)}

theorem step_mul_congr (T : Mat r) {p : ℤ} (he : step a A p = step a B p) :
    step a (T * A) p = step a (T * B) p :=
  (columnSpace_mul _ _ _).trans ((congrArg (T.mulVec '' ·) he).trans (columnSpace_mul _ _ _).symm)

namespace RationalGroup

variable (hG : RationalGroup G)

include hG

theorem one_mem_realIdentityGroup : (1 : Mat r) ∈ realIdentityGroup G :=
  JoinedIn.refl ⟨hG.one_mem, Matrix.map_one _ (map_zero _) (map_one _)⟩

theorem mul_mem_realIdentityGroup (hS : S ∈ realIdentityGroup G) (hT : T ∈ realIdentityGroup G) :
    S * T ∈ realIdentityGroup G := by
  have h := JoinedIn.mul hS hT
  rw [one_mul] at h
  refine h.mono ?_
  rintro _ ⟨X, hx, Y, hy, rfl⟩
  exact ⟨hG.mul_mem X hx.1 Y hy.1, by rw [Matrix.map_mul, hx.2, hy.2]⟩

theorem inv_mem_realIdentityGroup (hT : T ∈ realIdentityGroup G) : T⁻¹ ∈ realIdentityGroup G := by
  obtain ⟨ht, hr⟩ := JoinedIn.target_mem hT
  have hu := isUnit_iff_ne_zero.mpr (hG.det_ne ht)
  have hi : T⁻¹.map (starRingEnd ℂ) = T⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    conv_lhs => lhs; rw [← hr]
    rw [← Matrix.map_mul, T.mul_nonsing_inv hu, Matrix.map_one _ (map_zero _) (map_one _)]
  have h := (JoinedIn.symm hT).map (show Continuous (fun X : Mat r => T⁻¹ * X) by fun_prop)
  rw [T.nonsing_inv_mul hu, mul_one] at h
  refine h.mono ?_
  rintro _ ⟨X, hx, rfl⟩
  exact ⟨hG.mul_mem _ (hG.inv_mem ht) _ hx.1, by rw [Matrix.map_mul, hi, hx.2]⟩

theorem mem_real_orbit_self (hB : B.det ≠ 0) : B ∈ orbitFrames a (realIdentityGroup G) B :=
  ⟨hB, 1, hG.one_mem_realIdentityGroup, fun _ => by rw [one_mul]⟩

theorem mem_real_orbit_trans (hA : A ∈ orbitFrames a (realIdentityGroup G) B)
    (hB : B ∈ orbitFrames a (realIdentityGroup G) C) : A ∈ orbitFrames a (realIdentityGroup G) C := by
  obtain ⟨ha, S, hs, he⟩ := hA
  obtain ⟨_, T, ht, hf⟩ := hB
  exact ⟨ha, S * T, hG.mul_mem_realIdentityGroup hs ht,
    fun p => by rw [mul_assoc, he, step_mul_congr S (hf p)]⟩

theorem mem_real_orbit_symm (hB : B.det ≠ 0) (hA : A ∈ orbitFrames a (realIdentityGroup G) B) :
    B ∈ orbitFrames a (realIdentityGroup G) A := by
  obtain ⟨_, T, ht, he⟩ := hA
  refine ⟨hB, T⁻¹, hG.inv_mem_realIdentityGroup ht, fun p => ?_⟩
  rw [step_mul_congr T⁻¹ (he p), ← mul_assoc,
    T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr (hG.det_ne (realIdentityGroup_subset ht))), one_mul]

theorem orbitFrames_eq_of_mem_real (hB : B.det ≠ 0) (hC : C ∈ orbitFrames a (realIdentityGroup G) B) :
    orbitFrames a (realIdentityGroup G) C = orbitFrames a (realIdentityGroup G) B :=
  Set.Subset.antisymm (fun _ h => hG.mem_real_orbit_trans h hC)
    (fun _ h => hG.mem_real_orbit_trans h (hG.mem_real_orbit_symm hB hC))

end RationalGroup

variable {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem Polarized.of_real_similitude_group (hB : Polarized w a Q B) (hQ : G ⊆ similitudeGroup Q)
    (hT : T ∈ realIdentityGroup G) : Polarized w a Q (T * B) := by
  apply hB.of_positive_similitude (hQ (realIdentityGroup_subset hT)).1 (JoinedIn.target_mem hT).2
  obtain ⟨c, hc, he⟩ := realIdentityGroup_similitude hQ hT
  refine ⟨c, hc, fun v u => ?_⟩
  rw [pairing_eq_dotProduct, pairing_eq_dotProduct, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, he, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]

theorem real_orbit_subset_polarizedFrames (hB : Polarized w a Q B) (hQ : G ⊆ similitudeGroup Q) :
    orbitFrames a (realIdentityGroup G) B ⊆ polarizedFrames w a Q := by
  rintro _ ⟨hA, T, ht, he⟩
  exact ⟨hA, T * B, hB.of_real_similitude_group hQ ht, he⟩

end ZilberPink.Coordinates

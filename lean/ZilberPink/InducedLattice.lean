import ZilberPink.IntegralRepresentation
import ZilberPink.InducedMatrix

/-!
# Integral inclusion after changing the lattice

A single nonzero integer clears the change of basis.
The distinguished summand admits an integral injection,
which need not identify the two integral lattices.
-/

namespace ZilberPink.Coordinates

open Function Arithmetic DirectImage

variable {G : Type} [Group G] {r : ℕ} {H : Subgroup G} {ρ : H →* Square ℚ r}

theorem RationalChange.exists_integral_multiple (e : RationalChange r) :
    ∃ (d : ℤ) (B : Square ℤ r), d ≠ 0 ∧ B.map (Int.castRingHom ℂ) = (d : ℂ) • e.l := by
  choose q hq using e.l_rat
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun z : Fin r × Fin r => q z.1 z.2)
  choose k hk using hd
  refine ⟨d,fun i j => k (i,j),nonZeroDivisors.ne_zero d.property,?_⟩
  ext i j
  have he : (k (i,j) : ℚ) = (d : ℤ) * q i j := by simpa [zsmul_eq_mul] using hk (i,j)
  change (k (i,j) : ℂ) = ((d : ℤ) : ℂ) * e.l i j
  rw [← hq]
  exact_mod_cast he

theorem CosetFrames.integral_inclusion (F : CosetFrames H) (L : IntegralRepresentation ρ) :
    ∃ T : Matrix (Fin (F.q*r)) (Fin r) ℤ, Injective (T.map (Int.castRingHom ℂ)).mulVec ∧
      ∀ g : H, (F.induce L.σ g.val).map (Int.castRingHom ℂ) * T.map (Int.castRingHom ℂ) =
        T.map (Int.castRingHom ℂ) * (ρ g).map (algebraMap ℚ ℂ) := by
  obtain ⟨d,B,hd,hB⟩ := L.e.exists_integral_multiple
  let T : Matrix (Fin (F.q*r)) (Fin r) ℤ := insertAt F.ref * B
  have he : T.map (Int.castRingHom ℂ) = (d : ℂ) • (insertAt F.ref * L.e.l) := by
    simp only [T,Matrix.map_mul,insertAt_map,hB,Matrix.mul_smul]
  refine ⟨T,?_,?_⟩
  · intro x y h
    rw [he,Matrix.smul_mulVec,Matrix.smul_mulVec] at h
    have hi := smul_right_injective _ (show (d : ℂ) ≠ 0 from Int.cast_ne_zero.mpr hd) h
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at hi
    have hj := congrArg L.e.v.mulVec (insertAt_injective F.ref hi)
    simpa only [Matrix.mulVec_mulVec,L.e.vl,Matrix.one_mulVec] using hj
  intro g
  have hh := congrArg (fun X : Matrix (Fin (F.q*r)) (Fin r) ℤ => X.map (Int.castRingHom ℂ)) (F.induce_ref L.σ g)
  dsimp only at hh
  rw [Matrix.map_mul,Matrix.map_mul,insertAt_map,L.compares] at hh
  rw [he,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,hh,RationalChange.act]
  simp only [Matrix.mul_assoc,L.e.vl,Matrix.mul_one]

end ZilberPink.Coordinates

import ZilberPink.ASSeed
import ZilberPink.ATColumns

/-!
# Integral and coefficient-field coordinates in the square

The same integral retraction encodes the lower left block
over every coefficient field.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) (K : Type*) [Field K]

private def lowerBlock (r : ℕ) : Square K r →ₗ[K] Square K (r+r) where
  toFun := homBlock
  map_add' _ _ := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  map_smul' _ _ := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]

noncomputable def encodeField : Square K r →ₗ[K] (Fin B.s → K) :=
  (B.E.asVector K).comp (lowerBlock K r)

noncomputable def decodeField : (Fin B.s → K) →ₗ[K] Square K r where
  toFun x i j := B.E.asMatrix K x (Fin.natAdd r i) (Fin.castAdd r j)
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

noncomputable def encodeInt (A : Square ℤ r) : Fin B.s → ℤ :=
  B.E.retract.mulVec (pack (homBlock A))

noncomputable def decodeInt (x : Fin B.s → ℤ) : Square ℤ r :=
  fun i j => unpack (B.E.entry.mulVec x) (Fin.natAdd r i) (Fin.castAdd r j)

theorem encodeField_cast (A : Square ℤ r) :
    B.encodeField K (A.map (Int.castRingHom K)) = fun i => (B.encodeInt A i : K) := by
  let f := Int.castRingHom K
  funext i
  change (B.E.retract.map f).mulVec (pack (homBlock (A.map f))) i = f (B.E.retract.mulVec (pack (homBlock A)) i)
  rw [f.map_mulVec, ← homBlock_map]
  rfl

theorem decodeField_cast (x : Fin B.s → ℤ) :
    B.decodeField K (fun i => (x i : K)) = (B.decodeInt x).map (Int.castRingHom K) := by
  ext i j
  exact ((Int.castRingHom K).map_mulVec B.E.entry x _).symm

theorem encodeField_complex (A : Mat r) : B.encodeField ℂ A = B.encode A := rfl

theorem encodeField_one : B.encodeField K 1 = fun i => (B.encodeInt 1 i : K) := by
  rw [← B.encodeField_cast, Matrix.map_one _ (map_zero _) (map_one _)]

theorem encodeInt_one : (fun i => (B.encodeInt 1 i : ℂ)) = B.seed :=
  (B.encodeField_one ℂ).symm

theorem decodeField_complex {A : Mat r} (ha : A ∈ V.loopSpan z) :
    B.decodeField ℂ (B.encodeField ℂ A) = A := by
  ext i j
  change unpack (B.E.A.mulVec (B.encode A)) (Fin.natAdd r i) (Fin.castAdd r j) = A i j
  rw [B.decode_encode ha, unpack_pack, homBlock_rl]

theorem decodeInt_encodeInt {A : Square ℤ r} (ha : A.map (Int.castRingHom ℂ) ∈ V.loopSpan z) :
    B.decodeInt (B.encodeInt A) = A := by
  have h := B.decodeField_complex ha
  rw [B.encodeField_cast, B.decodeField_cast] at h
  exact Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)

end ZilberPink.Coordinates.Variation.SquareSpan

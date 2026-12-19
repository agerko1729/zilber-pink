import ZilberPink.AMChange
import ZilberPink.ATLoop

/-!
# Conjugation on the adjoint embedding

The intertwining equation without inverses is closed, so
it extends to every matrix in the topological closure.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

theorem adjoint_loop (K : Type*) [Field K] (T : Square ℤ D.s)
    (γ : Path (M.point z) (M.point z))
    (ht : T.map (Int.castRingHom ℂ) = (D.moving.variation.transportChange γ).l) (x : Fin D.s → K) :
    let A := T.map (Int.castRingHom K)
    D.E.adjointMap K (A.mulVec x) * A = A * D.E.adjointMap K x := by
  let U := D.moving.variation.transportChange γ
  choose C hC using (D.moving.variation.transportChange_integral γ).2
  let B := Matrix.of C
  have hb : B.map (Int.castRingHom ℂ) = U.v := Matrix.ext hC
  let L := D.E.structureMatrix
  have he : (L * T).map (Int.castRingHom ℂ) = (pair T B * L).map (Int.castRingHom ℂ) := by
    rw [Matrix.map_mul, Matrix.map_mul, pair_map, D.E.structureMatrix_complex, ht, hb]
    have h := D.bracketMatrix_transport γ
    rw [EndHodge.action, Matrix.inv_eq_right_inv U.lv] at h
    exact h
  have hl : L * T = pair T B * L := Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun he i) j)
  have hbt : (B * T).map (Int.castRingHom ℂ) = (1 : Square ℤ D.s).map (Int.castRingHom ℂ) := by
    rw [Matrix.map_mul, ht, hb, U.vl, Matrix.map_one _ (map_zero _) (map_one _)]
  have hi : B * T = 1 := Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun hbt i) j)
  let f := Int.castRingHom K
  change unpack ((L.map f).mulVec ((T.map f).mulVec x)) * T.map f = _
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hl, Matrix.map_mul, pair_map, ← Matrix.mulVec_mulVec,
    unpack_mulVec, mul_assoc, ← Matrix.map_mul, hi, Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  rfl

theorem adjoint_closure {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    (R : D.moving.variation.monodromyGroup z → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    {A : Square K D.s} (ha : A ∈ closure (range fun j => (R j).map (Int.castRingHom K))) (x : Fin D.s → K) :
    D.E.adjointMap K (A.mulVec x) * A = A * D.E.adjointMap K x := by
  have hc : Continuous (fun G : Square K D.s => D.E.adjointMap K (G.mulVec x) * G) :=
    ((D.E.adjointMap K).continuous_of_finiteDimensional.comp (continuous_id.matrix_mulVec continuous_const)).mul
      continuous_id
  refine closure_minimal ?_ (isClosed_eq hc (continuous_id.mul continuous_const)) ha
  rintro _ ⟨j, rfl⟩
  obtain ⟨γ, hγ⟩ := j.property
  exact D.adjoint_loop K (R j) γ ((hR j).trans (congrArg RationalChange.l hγ.symm)) x

end ZilberPink.Coordinates.Variation.MonodromySplit

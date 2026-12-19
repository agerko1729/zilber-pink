import ZilberPink.AVSCoordinates

/-!
# Transport on the square in any coefficient field

The two inputs are the inverse matrix on the first
factor and the forward matrix on the second factor.
This convention needs only polynomial operations.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) (K : Type*) [Field K]

noncomputable def sandwichField (L P : Square K r) : Module.End K (Fin B.s → K) :=
  (B.encodeField K).comp ((LinearMap.mulRight K L).comp ((LinearMap.mulLeft K P).comp (B.decodeField K)))

theorem sandwichField_apply (L P : Square K r) (x : Fin B.s → K) :
    B.sandwichField K L P x = B.encodeField K (P * B.decodeField K x * L) := rfl

theorem sandwichField_cast (L P : Square ℤ r) (x : Fin B.s → ℤ) :
    B.sandwichField K (L.map (Int.castRingHom K)) (P.map (Int.castRingHom K)) (fun i => (x i : K)) =
      fun i => (B.encodeInt (P * B.decodeInt x * L) i : K) := by
  rw [sandwichField_apply, decodeField_cast, ← Matrix.map_mul, ← Matrix.map_mul, encodeField_cast]

noncomputable def sandwichMatrix (L P : Square K r) : Square K B.s :=
  LinearMap.toMatrix' (B.sandwichField K L P)

theorem sandwichMatrix_mulVec (L P : Square K r) (x : Fin B.s → K) :
    (B.sandwichMatrix K L P).mulVec x = B.encodeField K (P * B.decodeField K x * L) :=
  LinearMap.toMatrix'_mulVec _ _

noncomputable def sandwichInt (L P : Square ℤ r) : Square ℤ B.s :=
  fun i j => B.encodeInt (P * B.decodeInt (Pi.single j 1) * L) i

theorem sandwichMatrix_cast (L P : Square ℤ r) :
    B.sandwichMatrix K (L.map (Int.castRingHom K)) (P.map (Int.castRingHom K)) =
      (B.sandwichInt L P).map (Int.castRingHom K) := by
  ext i j
  have h : (fun a => ((Pi.single j 1 : Fin B.s → ℤ) a : K)) = (Pi.single j 1 : Fin B.s → K) := by
    funext a
    by_cases e : a = j
    · subst a
      simp
    simp [e]
  have he := B.sandwichField_cast K L P (Pi.single j 1)
  rw [h] at he
  rw [sandwichMatrix, LinearMap.toMatrix'_apply]
  exact congrFun he i

variable (γ : Path ((M.segre M).point ⟨z,z⟩) ((M.segre M).point ⟨z,z⟩))

theorem sandwichMatrix_complex :
    B.sandwichMatrix ℂ (V.transportChange ((M.regular_fst M).onPath γ)).v
      (V.transportChange ((M.regular_snd M).onPath γ)).l = (B.sub.variation.transportChange γ).l := by
  let α := (M.regular_fst M).onPath γ
  let β := (M.regular_snd M).onPath γ
  let a := V.transportChange α
  let b := V.transportChange β
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  obtain ⟨T, ht, rfl⟩ := B.encode_surj x
  have hb : b.l * T * a.l⁻¹ ∈ V.loopSpan z := by
    rw [Matrix.inv_eq_right_inv a.lv, ← V.transportChange_symm_l α]
    exact V.loopSpan_mul z (V.loopSpan_mul z (V.loop_mem_span z β) ht) (V.loop_mem_span z α.symm)
  have he := B.transport_encode a.det_left_ne_zero b.det_left_ne_zero ht hb γ (V.squarePair_transport γ)
  rw [Matrix.inv_eq_right_inv a.lv] at he
  rw [sandwichMatrix_mulVec, ← encodeField_complex, decodeField_complex B ht]
  exact he.symm

theorem sandwichInt_complex {L P : Square ℤ r}
    (hl : L.map (Int.castRingHom ℂ) = (V.transportChange ((M.regular_fst M).onPath γ)).v)
    (hp : P.map (Int.castRingHom ℂ) = (V.transportChange ((M.regular_snd M).onPath γ)).l) :
    (B.sandwichInt L P).map (Int.castRingHom ℂ) = (B.sub.variation.transportChange γ).l := by
  rw [← sandwichMatrix_cast, hl, hp, sandwichMatrix_complex]

theorem sandwichMatrix_transport {L P : Square ℤ r} {T : Square ℤ B.s}
    (hl : L.map (Int.castRingHom ℂ) = (V.transportChange ((M.regular_fst M).onPath γ)).v)
    (hp : P.map (Int.castRingHom ℂ) = (V.transportChange ((M.regular_snd M).onPath γ)).l)
    (ht : T.map (Int.castRingHom ℂ) = (B.sub.variation.transportChange γ).l) :
    B.sandwichMatrix K (L.map (Int.castRingHom K)) (P.map (Int.castRingHom K)) = T.map (Int.castRingHom K) := by
  have h := (B.sandwichInt_complex γ hl hp).trans ht.symm
  have he : B.sandwichInt L P = T := Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)
  rw [sandwichMatrix_cast, he]

end ZilberPink.Coordinates.Variation.SquareSpan

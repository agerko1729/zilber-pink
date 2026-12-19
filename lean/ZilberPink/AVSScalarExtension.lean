import ZilberPink.AVSProjectMap
import ZilberPink.AVSRealization

/-!
# Scalar extension of the two-sided action

The injection into endomorphism matrices uses integral
columns. It intertwines the two actions after arbitrary
coefficient extensions.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) {K L : Type*} [Field K] [Field L]

theorem decodeField_intertwine_map (f : K →+* L) (T : Square K B.s) (P Q : Square K r)
    (h : ∀ x, B.decodeField K (T.mulVec x) = P * B.decodeField K x * Q) (x : Fin B.s → L) :
    B.decodeField L ((T.map f).mulVec x) = P.map f * B.decodeField L x * Q.map f := by
  let U : (Fin B.s → L) →ₗ[L] Square L r := (B.decodeField L).comp (T.map f).mulVecLin
  let W := (LinearMap.mulRight L (Q.map f)).comp ((LinearMap.mulLeft L (P.map f)).comp (B.decodeField L))
  change U x = W x
  suffices U = W by rw [this]
  apply (Pi.basisFun L (Fin B.s)).ext
  intro j
  rw [Pi.basisFun_apply]
  let v : Fin B.s → K := Pi.single j 1
  have he : f ∘ v = Pi.single j 1 := by
    funext i
    by_cases e : i = j
    · subst i
      simp [v]
    simp [v,e]
  rw [← he]
  change B.decodeField L ((T.map f).mulVec (f ∘ v)) = P.map f * B.decodeField L (f ∘ v) * Q.map f
  have hu : (T.map f).mulVec (f ∘ v) = f ∘ T.mulVec v := funext fun i => (f.map_mulVec T v i).symm
  rw [hu, B.decodeField_map, h, Matrix.map_mul, Matrix.map_mul, B.decodeField_map]

end ZilberPink.Coordinates.Variation.SquareSpan

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    {D : V.MonodromySplit hs z} {B : D.moving.variation.SquareSpan z hs}
    {K Γ : Type*} [Field K] [CharZero K] [Group Γ] {N : Subgroup Γ} [N.Normal]
    {σ : N →* Square K D.s} {A : D.AdjointExtension σ}
    (E : D.BettiSquareExtension B A)
    (R : D.moving.variation.monodromyGroup z → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)

include hR hl

theorem BettiSquareExtension.compare_symm_apply (x : Fin B.s → K) :
    (E.compare.symm x).val = B.decodeField K x := by
  obtain ⟨T,ht,rfl⟩ := B.encodeField_surj K R hR x
  have ha : T ∈ matrixSpan σ := by
    change T ∈ (matrixSpan σ).toSubmodule
    rw [matrixSpan_eq]
    exact Submodule.span_mono hl ht
  rw [B.decodeField_encodeField K R hR ht, ← E.coordinates ⟨T,ha⟩, E.compare.symm_apply_apply]

theorem BettiSquareExtension.decode_intertwine (g : fiberPair N) (x : Fin B.s → K) :
    B.decodeField K ((E.matrix g).mulVec x) =
      A.matrixAction g.val.2 * B.decodeField K x * A.matrixAction g.val.1⁻¹ := by
  have h := E.formula g (E.compare.symm x)
  rwa [E.compare.apply_symm_apply, E.compare_symm_apply R hR hl, E.compare_symm_apply R hR hl] at h

theorem BettiSquareExtension.decode_intertwine_map {L : Type*} [Field L] (f : K →+* L)
    (g : fiberPair N) (x : Fin B.s → L) :
    B.decodeField L (((E.matrix g).map f).mulVec x) =
      (A.matrixAction g.val.2).map f * B.decodeField L x * (A.matrixAction g.val.1⁻¹).map f :=
  B.decodeField_intertwine_map f _ _ _ (E.decode_intertwine R hR hl g) x

end ZilberPink.Coordinates.Variation.MonodromySplit

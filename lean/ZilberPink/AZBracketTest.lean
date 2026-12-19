import ZilberPink.AMBracket

/-!
# Bracket preservation over rings

The integral structure matrix gives finitely many
quadratic tests, commuting with every ring map.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Arithmetic EndHodge

variable {r s : ℕ} (E : IntegralEmbedding (r*r) s) {R S : Type*} [CommRing R] [CommRing S]

def bracketTest (T : Square R s) (i : Fin s) : Square R s :=
  T * (unpack (E.structureMatrix.col i)).map (Int.castRingHom R) -
    unpack ((E.structureMatrix.map (Int.castRingHom R)).mulVec (T.col i)) * T

theorem bracketTest_map (f : R →+* S) (T : Square R s) (i : Fin s) :
    E.bracketTest (T.map f) i = (E.bracketTest T i).map f := by
  unfold bracketTest
  rw [Matrix.map_sub _ f.map_sub, Matrix.map_mul, Matrix.map_mul]
  have he : ((unpack (E.structureMatrix.col i)).map (Int.castRingHom R)).map f =
      (unpack (E.structureMatrix.col i)).map (Int.castRingHom S) := by ext; simp
  rw [he]
  have hu : (unpack ((E.structureMatrix.map (Int.castRingHom R)).mulVec (T.col i))).map f =
      unpack ((E.structureMatrix.map (Int.castRingHom S)).mulVec ((T.map f).col i)) := by
    ext j k
    change f (∑ a, (E.structureMatrix (Segre.index j k) a : R) * T a i) =
      ∑ a, (E.structureMatrix (Segre.index j k) a : S) * f (T a i)
    simp only [map_sum, map_mul, map_intCast]
  rw [hu]

variable {K : Type*} [Field K]

def PreservesBracket (T : Square K s) : Prop :=
  ∀ x y, T.mulVec (E.br K x y) = E.br K (T.mulVec x) (T.mulVec y)

theorem preservesBracket_iff (T : Square K s) :
    E.PreservesBracket T ↔ ∀ i, E.bracketTest T i = 0 := by
  let f := (LinearMap.mulLeft K T).comp (E.adjointMap K)
  let g := (LinearMap.mulRight K T).comp ((E.adjointMap K).comp T.mulVecLin)
  have he (x y) : (f x).mulVec y = (g x).mulVec y ↔
      T.mulVec (E.br K x y) = E.br K (T.mulVec x) (T.mulVec y) := by
    change (T * E.adjointMap K x).mulVec y = (E.adjointMap K (T.mulVec x) * T).mulVec y ↔ _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, E.adjoint_mulVec, E.adjoint_mulVec]
  have hu (i : Fin s) : f (Pi.single i 1) - g (Pi.single i 1) = E.bracketTest T i := by
    change T * unpack ((E.structureMatrix.map (Int.castRingHom K)).mulVec (Pi.single i 1)) -
      E.adjointMap K (T.mulVec (Pi.single i 1)) * T = _
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    rfl
  constructor
  · intro h i
    rw [← hu, sub_eq_zero]
    exact Matrix.ext_iff_mulVec.mpr fun y => (he _ y).mpr (h _ y)
  intro h x y
  apply (he x y).mp
  have hv : f = g := by
    apply (Pi.basisFun K (Fin s)).ext
    intro i
    rw [Pi.basisFun_apply, ← sub_eq_zero, hu, h]
  rw [hv]

end ZilberPink.Coordinates.IntegralEmbedding

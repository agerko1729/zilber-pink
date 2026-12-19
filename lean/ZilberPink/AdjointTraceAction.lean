import ZilberPink.AZBracketTest

/-!
# Intertwining conjugation and a linear action on integral matrix coordinates
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Arithmetic EndHodge
variable {r s : ℕ} (E : IntegralEmbedding (r*r) s) {R S : Type*} [CommRing R] [CommRing S]

def actsTest (A : Square R r) (P : Square R s) (i : Fin s) : Square R r :=
  A * (unpack (E.entry.col i)).map (Int.castRingHom R) -
    unpack ((E.entry.map (Int.castRingHom R)).mulVec (P.col i)) * A

theorem actsTest_map (f : R →+* S) (A : Square R r) (P : Square R s) (i : Fin s) :
    E.actsTest (A.map f) (P.map f) i = (E.actsTest A P i).map f := by
  unfold actsTest
  rw [Matrix.map_sub _ f.map_sub,Matrix.map_mul,Matrix.map_mul]
  have he : ((unpack (E.entry.col i)).map (Int.castRingHom R)).map f =
      (unpack (E.entry.col i)).map (Int.castRingHom S) := by ext; simp
  rw [he]
  have hu : (unpack ((E.entry.map (Int.castRingHom R)).mulVec (P.col i))).map f =
      unpack ((E.entry.map (Int.castRingHom S)).mulVec ((P.map f).col i)) := by
    ext j k
    change f (∑ a, (E.entry (Segre.index j k) a : R) * P a i) =
      ∑ a, (E.entry (Segre.index j k) a : S) * f (P a i)
    simp only [map_sum,map_mul,map_intCast]
  rw [hu]

variable {K L : Type*} [Field K] [Field L]

def Acts (A : Square K r) (P : Square K s) : Prop :=
  ∀ v, A * E.asMatrix K v = E.asMatrix K (P.mulVec v) * A

theorem acts_iff (A : Square K r) (P : Square K s) :
    E.Acts A P ↔ ∀ i, E.actsTest A P i = 0 := by
  let f := (LinearMap.mulLeft K A).comp (E.asMatrix K)
  let g := (LinearMap.mulRight K A).comp ((E.asMatrix K).comp P.mulVecLin)
  have he (i : Fin s) : f (Pi.single i 1) - g (Pi.single i 1) = E.actsTest A P i := by
    change A * unpack ((E.entry.map (Int.castRingHom K)).mulVec (Pi.single i 1)) -
      E.asMatrix K (P.mulVec (Pi.single i 1)) * A = _
    rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one]
    rfl
  constructor
  · intro h i
    rw [← he,sub_eq_zero]
    exact h _
  intro h
  have hv : f = g := by
    apply (Pi.basisFun K (Fin s)).ext
    intro i
    rw [Pi.basisFun_apply,← sub_eq_zero,he,h]
  exact DFunLike.congr_fun hv

theorem acts_one : E.Acts (1 : Square K r) 1 := fun _ => by rw [one_mul,Matrix.one_mulVec,mul_one]

variable {E} {A B : Square K r} {P Q : Square K s}

theorem Acts.mul (hA : E.Acts A P) (hB : E.Acts B Q) : E.Acts (A*B) (P*Q) := by
  intro v
  rw [mul_assoc,hB,← mul_assoc,hA,mul_assoc,Matrix.mulVec_mulVec]

theorem Acts.inverse (h : E.Acts A P) (hab : A*B=1) (hba : B*A=1) (hpq : P*Q=1) :
    E.Acts B Q := by
  intro v
  have he := h (Q.mulVec v)
  rw [Matrix.mulVec_mulVec,hpq,Matrix.one_mulVec] at he
  rw [← mul_one (E.asMatrix K v),← hab,← mul_assoc (E.asMatrix K v),← he,← mul_assoc,
    ← mul_assoc,hba,one_mul]

theorem Acts.map (h : E.Acts A P) (f : K →+* L) : E.Acts (A.map f) (P.map f) := by
  refine (E.acts_iff _ _).mpr fun i => ?_
  rw [E.actsTest_map,(E.acts_iff _ _).mp h,Matrix.map_zero _ f.map_zero]

end ZilberPink.Coordinates.IntegralEmbedding

import ZilberPink.SpinLiftHyperbolic
import ZilberPink.SpinLiftTrace
import ZilberPink.TransportForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# A nontrivial unipotent isometry supplies a rational null ray
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

private theorem nilpotent_image (N : Square 3 ℚ) (h : IsNilpotent N) (hn : N ≠ 0) :
    ∃ v, N.mulVec v ≠ 0 ∧ N.mulVec (N.mulVec v) = 0 := by
  have ha : ∀ (k : ℕ) (v : QVec), (N^k).mulVec v = 0 → N.mulVec v ≠ 0 →
      ∃ u, N.mulVec u ≠ 0 ∧ N.mulVec (N.mulVec u) = 0 := by
    intro k
    induction k with
    | zero =>
      intro v hv he
      rw [pow_zero,one_mulVec] at hv
      exact (he (by rw [hv,mulVec_zero])).elim
    | succ k ih =>
      intro v hv he
      by_cases hh : N.mulVec (N.mulVec v) = 0
      · exact ⟨v,he,hh⟩
      rw [pow_succ,←mulVec_mulVec] at hv
      exact ih (N.mulVec v) hv hh
  obtain ⟨k,hk⟩ := h
  obtain ⟨v,hv⟩ : ∃ v, N.mulVec v ≠ 0 := by
    by_contra! h
    apply hn
    ext i j
    simpa using congrFun (h (Pi.single j 1)) i
  exact ha k v (by rw [hk,zero_mulVec]) hv

theorem isotropic_of_unipotent {Q : Square 3 ℚ} {A : RationalChange 3}
    (hi : ∀ v u, pairing Q (A.l.mulVec v) (A.l.mulVec u) = pairing Q v u)
    (h : IsNilpotent (A.l - 1)) (hn : A.l ≠ 1) : Isotropic Q := by
  let B := A.rationalLeft
  let N := B - 1
  let f := (algebraMap ℚ ℂ).mapMatrix (m:=Fin 3)
  have hf : Injective f := Matrix.map_injective (algebraMap ℚ ℂ).injective
  have hb : f B = A.l := A.map_rationalLeft
  have hd : f N = A.l - 1 := by rw [show N = B-1 from rfl,map_sub,map_one,hb]
  have ht : B.transpose * Q * B = Q := by
    apply hf
    rw [map_mul,map_mul,hb,show f B.transpose = (f B).transpose from rfl,hb]
    exact (pairing_isometry_iff Q Q A.l).mp hi
  have he (v u) : qpair Q (B.mulVec v) (B.mulVec u) = qpair Q v u := by
    rw [qpair,dotProduct_mulVec,vecMul_mulVec,←dotProduct_mulVec,mulVec_mulVec,ht];rfl
  obtain ⟨k,hk⟩ := h
  have hk' : N^k = 0 := hf (by rw [map_pow,hd,hk,map_zero])
  have hz : N ≠ 0 := by intro h;rw [h,map_zero] at hd;exact hn (sub_eq_zero.mp hd.symm)
  obtain ⟨v,hv,hu⟩ := nilpotent_image N ⟨k,hk'⟩ hz
  let u := N.mulVec v
  have ha (w : QVec) : B.mulVec w = N.mulVec w + w := by simp [N,sub_mulVec]
  have hh := he u v
  rw [ha u,ha v,show N.mulVec u = 0 from hu,zero_add,qpair_right_add] at hh
  exact ⟨u,hv,add_eq_right.mp hh⟩

def ProjectiveUnipotent (A : Mat 3) := IsNilpotent (twist A - 1)

theorem projective_of_unipotent {A : Mat 3} (h : IsNilpotent (A-1)) : ProjectiveUnipotent A := by
  have ht : IsNilpotent (1-A) := by rw [←neg_sub];exact h.neg
  have hc := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ht).eq_zero
  have he := Matrix.eval_charpoly (1-A) (1:ℂ)
  have hd : A.det = 1 := by simpa [hc] using he.symm
  rwa [ProjectiveUnipotent,twist,hd,one_smul]

theorem ProjectiveUnipotent.traceSquare {A : Mat 3} (h : ProjectiveUnipotent A) : TraceSquare A := by
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero
  rw [trace_sub,trace_one,Fintype.card_fin,sub_eq_zero] at ht
  refine ⟨2,by norm_num,?_⟩
  rw [ht]
  norm_num

end
end ZilberPink.Fuchsian.SpinSquare

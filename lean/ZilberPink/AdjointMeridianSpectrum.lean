import ZilberPink.FrickeBlockSpectrum
import ZilberPink.ScottMeridian

/-! The spectrum of every substituted dyadic meridian is algebraic after embedding in the complex numbers. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open AffineLine Trace RiemannCover.Inertia

private theorem eigen_pow {A : Mat r} {x : Vec r} {q : ℂ} (h : A.mulVec x = q • x) (n : ℕ) :
    (A^n).mulVec x = q^n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',←mulVec_mulVec,ih,mulVec_smul,h,smul_smul,pow_succ]

theorem algebraic_spectrum_of_power {A : Mat r} {m : ℕ} (hm : 0 < m) (ha : (A^m-1)^r = 0)
    {c : ℂ} (hc : A.charpoly.IsRoot c) : IsAlgebraic ℚ c := by
  have he : Module.End.HasEigenvalue A.mulVecLin c := by
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_mulVecLin]
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  have ht : (A^m-1).mulVec v = (c^m-1) • v := by
    rw [sub_mulVec,one_mulVec,sub_smul,one_smul,eigen_pow (show A.mulVec v = c • v from hv.apply_eq_smul)]
  have h := eigen_pow ht r
  rw [ha,zero_mulVec] at h
  have hh : c^m = 1 := by
    by_contra hn
    exact smul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hn)) hv.2 h.symm
  exact IsAlgebraic.of_pow hm (hh.symm ▸ isAlgebraic_one)

variable {P : Finset ℂ} {x : Space P} (V : Variation (model P) r)
    {b : Place} {u d : (model P).Loops x}

theorem algebraic_spectrum_meridian (f : ℚ_[2] →+* ℂ) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : IsAlgebraic ℚ (planePoint x).val) (g : RiemannCover.galoisGroup (planePoint x))
    (ha : Meridian b (planeLoops x u)) (hd : Meridian (b.conjugate (RiemannCover.extension g).val) (planeLoops x d))
    {c : ℂ} (hc : ((V.dyadicPi x (galoisAction hp hx g (eta _ u))).map f).charpoly.IsRoot c) :
    IsAlgebraic ℚ c := by
  obtain ⟨k,hk,h⟩ := dyadic_meridian_power V hd
  have ht := congrArg f.mapMatrix (meridian_power_and_codim V hp hx g ha hd h).1
  simp only [map_pow,map_one,map_sub,map_zero] at ht
  exact algebraic_spectrum_of_power hk ht hc

end
end ZilberPink.GroupRigidity

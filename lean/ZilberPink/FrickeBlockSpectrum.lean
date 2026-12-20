import ZilberPink.MeridianLimitConjugate
import ZilberPink.InfinitesimalCharacteristic
import ZilberPink.MDSubspace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Algebraic traces on complex subspaces preserved by a peripheral return
-/

namespace ZilberPink.Fuchsian.FrickeBlock

open Matrix Coordinates Infinitesimal ConjugateReturn AffineLine PathCover MeridianLimit
open PlaneVariation RiemannCover.Inertia
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ}

theorem spectral_invariant (c : ℂ) : Invariant (fun A : Mat r => A.charpoly.eval c) := by
  simp only [Matrix.eval_charpoly]
  refine ⟨(continuous_const.sub continuous_id).matrix_det,?_⟩
  rintro L M ⟨T,ht,he⟩
  apply det_invariant.same
  refine ⟨T,ht,?_⟩
  rw [sub_mul,mul_sub,he,Matrix.scalar_commute c (Commute.all c) T]

variable {P : Finset ℂ} {A : ℂ → Mat r} {V : Variation (model P) r}
  (x : punctured P) (C : Realization V A) (σ : ArithmeticAut)
  (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : LogarithmicEnds P A) (hx : IsAlgebraic ℚ x.val)
  {g : FundamentalGroup (punctured P) x} {q : Pole P}

include hx in
theorem algebraic_spectrum (hg : Meridian (Physical.place q) g) {c : ℂ}
    (hc : (conjugateRep x C σ hp ha g).charpoly.IsRoot c) : IsAlgebraic ℚ c := by
  obtain ⟨J,hJ⟩ := V.loopMatrices_integral (classicalLine P) x g
  have he := (spectral_invariant c).conjugate x C σ hp ha hx hg
  have hz : (V.loopMatrices (classicalLine P) x g).charpoly.eval c = 0 := he.symm.trans hc
  rw [← hJ,Matrix.charpoly_map,Polynomial.eval_map] at hz
  have hi : IsIntegral ℤ c := ⟨J.charpoly,J.charpoly_monic,hz⟩
  exact (hi.tower_top (A:=ℚ)).isAlgebraic

theorem algebraic_block {T : Mat r} (E : ComplexEmbedding r s) (h : E.Preserves T)
    (ht : ∀ c, T.charpoly.IsRoot c → IsAlgebraic ℚ c) :
    IsAlgebraic ℚ (E.l T).trace ∧ IsAlgebraic ℚ (E.l T).det := by
  have ha (c) (hc : (E.l T).charpoly.IsRoot c) : IsAlgebraic ℚ c := by
    have he : Module.End.HasEigenvalue (E.l T).mulVecLin c := by
      rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_mulVecLin]
    obtain ⟨v,hv⟩ := he.exists_hasEigenvector
    have hn : E.A.mulVec v ≠ 0 := by
      rw [← E.A.mulVec_zero]
      exact E.leftInverse.injective.ne hv.2
    apply ht c
    refine root_of_vector hn ?_
    rw [mulVec_mulVec,h,← mulVec_mulVec,show (E.l T).mulVec v = c • v from hv.apply_eq_smul,mulVec_smul]
  have hs (L : Multiset ℂ) (hL : ∀ c ∈ L, IsAlgebraic ℚ c) :
      IsAlgebraic ℚ L.sum ∧ IsAlgebraic ℚ L.prod := by
    induction L using Multiset.induction_on with
    | empty => exact ⟨isAlgebraic_zero,isAlgebraic_one⟩
    | cons c L ih =>
      have hi := hL c (by simp)
      have hj := ih (fun t ht => hL t (by simp [ht]))
      rw [Multiset.sum_cons,Multiset.prod_cons]
      exact ⟨hi.add hj.1,hi.mul hj.2⟩
  rw [trace_eq_sum_roots_charpoly,det_eq_prod_roots_charpoly]
  exact hs _ (fun c hc => ha c (Polynomial.isRoot_of_mem_roots hc))

end
end ZilberPink.Fuchsian.FrickeBlock

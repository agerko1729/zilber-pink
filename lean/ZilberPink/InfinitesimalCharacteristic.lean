import ZilberPink.PlaneComparisonProfile
import ZilberPink.GaugePolynomialBasic

/-!
# Rational characteristic polynomials of normalized residues
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open PlaneFlag
variable {P : Finset ℂ} {d : Fin r → ℤ} {N M Q R : PolMat r} {t : ℂ}

variable {q : Polynomial ℂ} {m : ℤ} {f g : ℂ → ℂ}

variable {T S : Mat r}

theorem root_of_vector {v : Vec r} {c : ℂ} (hv : v ≠ 0) (he : T.mulVec v = c • v) : T.charpoly.IsRoot c := by
  rw [← Matrix.charpoly_mulVecLin,← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩

theorem root_rational (h : UnitSpectrum T) {c : ℂ} (hc : T.charpoly.IsRoot c) :
    ∃ a : ℚ, 0 ≤ a ∧ a < 1 ∧ c = a := by
  have he : Module.End.HasEigenvalue T.mulVecLin c := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_mulVecLin]
    exact hc
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  exact h v c hv.2 hv.apply_eq_smul

theorem spectrum_of_charpoly (h : UnitSpectrum T) (he : S.charpoly = T.charpoly) : UnitSpectrum S := by
  intro v c hv hc
  exact root_rational h (he ▸ root_of_vector hv hc)

open Polynomial

theorem rational_characteristic (h : UnitSpectrum T) :
    ∃ q : Polynomial ℚ, q.map (algebraMap ℚ ℂ) = T.charpoly := by
  have hk (s : Multiset ℂ) (hs : ∀ c ∈ s, T.charpoly.IsRoot c) :
      ∃ q : Polynomial ℚ, q.map (algebraMap ℚ ℂ) = (s.map (fun c => X-Polynomial.C c)).prod := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | cons c s ih =>
      obtain ⟨a,_,_,rfl⟩ := root_rational h (hs c (by simp))
      obtain ⟨q,hq⟩ := ih (fun t ht => hs t (by simp [ht]))
      refine ⟨(X-Polynomial.C a)*q,?_⟩
      rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,hq,Multiset.map_cons,Multiset.prod_cons]
      rfl
  obtain ⟨q,hq⟩ := hk T.charpoly.roots fun _ ht => Polynomial.isRoot_of_mem_roots ht
  exact ⟨q,hq.trans ((IsAlgClosed.splits T.charpoly).eq_prod_roots_of_monic T.charpoly_monic).symm⟩

end Infinitesimal
end
end ZilberPink.Fuchsian

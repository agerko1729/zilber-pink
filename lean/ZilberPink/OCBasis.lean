import ZilberPink.ArithmeticAutomorphism
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Cardinality

/-!
# Countable orbits of complex numbers

A transcendental number can occupy any slot of a
transcendence basis over the algebraic numbers.
Such a basis is uncountable.
-/

namespace ZilberPink

open Set Cardinal

local notation "K" => algebraicClosure ℚ ℂ

private theorem move_in_basis {ι : Type} {b : ι → ℂ} (hb : IsTranscendenceBasis K b) (i j : ι) :
    ∃ σ : ArithmeticAut, σ (b i) = b j := by
  classical
  let A := Algebra.adjoin K (range b)
  let a : MvPolynomial ι K ≃+* A := hb.1.aevalEquiv.toRingEquiv
  let e := (MvPolynomial.renameEquiv K (Equiv.swap i j)).toRingEquiv
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis b hb
  let E := a.symm.trans (e.trans a)
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ E
  have hσ (p : MvPolynomial ι K) : σ (MvPolynomial.aeval b p) = MvPolynomial.aeval b (e p) := by
    change IsAlgClosure.equivOfEquiv ℂ ℂ E (algebraMap A ℂ (a p)) = algebraMap A ℂ (a (e p))
    rw [IsAlgClosure.equivOfEquiv_algebraMap]
    simp [E]
  have hfix (x : K) : σ (algebraMap K ℂ x) = algebraMap K ℂ x := by
    simpa [e] using hσ (MvPolynomial.C x)
  refine ⟨AlgEquiv.ofRingEquiv hfix, ?_⟩
  change σ (b i) = b j
  simpa [e] using hσ (MvPolynomial.X i)

theorem algebraic_of_countable_orbit {x : ℂ} (h : (range fun σ : ArithmeticAut => σ x).Countable) :
    IsAlgebraic ℚ x := by
  by_contra ht
  have hi : AlgebraicIndepOn K id {x} :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set ℂ))).mpr
      (show Transcendental ℚ x from ht).algebraicClosure
  obtain ⟨s, hsub, hs⟩ := exists_isTranscendenceBasis_superset hi
  haveI : Countable s := (h.mono (show s ⊆ _ from fun y hy =>
    move_in_basis hs (⟨x, hsub rfl⟩ : s) (⟨y, hy⟩ : s))).to_subtype
  haveI : Countable K := ((Algebraic.countable ℚ ℂ).mono
    (show (K : Set ℂ) ⊆ {x | IsAlgebraic ℚ x} from fun _ h => mem_algebraicClosure_iff.mp h)).to_subtype
  have hh := IsAlgClosed.cardinal_le_max_transcendence_basis' (Subtype.val : s → ℂ) hs
  have he : #ℂ ≤ ℵ₀ := hh.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  rw [mk_complex] at he
  exact not_le_of_gt aleph0_lt_continuum he

end ZilberPink

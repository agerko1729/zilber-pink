import Mathlib.LinearAlgebra.Projectivization.Basic
import ZilberPink.SPArithmetic
import ZilberPink.FiniteProjection

/-!
# Complex projective space in the Zariski topology

Use Mathlib's projectivization of the coordinate vector space.
Closed sets are preimages of algebraic cones. Every nonzero vector
represents a point, so the whole model is projective and stable
under the arithmetic automorphisms.
-/

noncomputable section

namespace ZilberPink.Coordinates.Ambient

open Filter Set
open scoped Topology

/-- The projective space of an n-dimensional coordinate vector space. -/
def Space (n : ℕ) := Projectivization ℂ (Vec n)

variable {n : ℕ}

def ofVector (v : Vec n) (hv : v ≠ 0) : Space n := Projectivization.mk ℂ v hv

def rep (x : Space n) : Vec n := Projectivization.rep x

theorem rep_nonzero (x : Space n) : rep x ≠ 0 := Projectivization.rep_nonzero x

theorem rep_ofVector (v : Vec n) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ rep (ofVector v hv) = c • v := by
  obtain ⟨c, he⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  exact ⟨c, c.ne_zero, he.symm⟩

theorem exists_rep (v : Vec n) (hv : v ≠ 0) :
    ∃ (x : Space n) (c : ℂ), c ≠ 0 ∧ v = c • rep x := by
  obtain ⟨c, hc, he⟩ := rep_ofVector v hv
  exact ⟨ofVector v hv, c⁻¹, inv_ne_zero hc, by rw [he, inv_smul_smul₀ hc]⟩

private def closedSets (n : ℕ) : Set (Set (Space n)) :=
  {A | ∃ C, AlgebraicCone C ∧ A = rep ⁻¹' C}

instance (n : ℕ) : TopologicalSpace (Space n) :=
  TopologicalSpace.ofClosed (closedSets n) ⟨∅, AlgebraicCone.empty, rfl⟩
    (by
      intro A hA
      choose C hC he using fun i : ↥A => hA i.property
      refine ⟨⋂ i, C i, AlgebraicCone.iInter hC, ?_⟩
      rw [sInter_eq_iInter, preimage_iInter]
      exact iInter_congr he)
    (by
      rintro _ ⟨C, hc, rfl⟩ _ ⟨D, hd, rfl⟩
      exact ⟨C ∪ D, hc.union hd, rfl⟩)

def model (n : ℕ) : ProjectiveModel (Space n) n where
  rep := rep
  nonzero := rep_nonzero
  injective x y c _ he := by
    have h := (Projectivization.mk_eq_mk_iff' ℂ _ _ (rep_nonzero x) (rep_nonzero y)).mpr ⟨c, he.symm⟩
    exact (Projectivization.mk_rep x).symm.trans (h.trans (Projectivization.mk_rep y))
  locallyClosed := ⟨univ, ∅, AlgebraicCone.univ, AlgebraicCone.empty, fun v hv =>
    ⟨fun _ => exists_rep v hv, fun _ => ⟨mem_univ _, notMem_empty _⟩⟩⟩
  closed_iff A := by
    rw [← isOpen_compl_iff]
    change Aᶜᶜ ∈ closedSets n ↔ _
    rw [compl_compl]
    rfl

theorem projective (n : ℕ) : (model n).Projective := by
  have he : (model n).repCone = univ := eq_univ_of_forall fun v => by
    by_cases hv : v = 0
    · exact .inl hv
    · exact .inr (exists_rep v hv)
  change AlgebraicCone (model n).repCone
  rw [he]
  exact AlgebraicCone.univ

theorem stable (n : ℕ) : (model n).StableOverAlgebraics := by
  intro σ x
  have hn : σ ∘ rep x ≠ 0 := by
    intro h
    apply rep_nonzero x
    exact funext fun j => σ.injective ((congrFun h j).trans (map_zero σ).symm)
  exact ⟨ofVector _ hn, rep_ofVector _ hn⟩

private theorem polynomial_of_open {U : Set (Space n)} (hU : IsOpen U) (hu : U.Nonempty) :
    ∃ p : MvPolynomial (Fin n) ℂ, p ≠ 0 ∧ ∀ v (hv : v ≠ 0),
      MvPolynomial.eval v p ≠ 0 → ofVector v hv ∈ U := by
  obtain ⟨C, hC, he⟩ := ((model n).closed_iff _).mp hU.isClosed_compl
  obtain ⟨F, hF⟩ := hC.1
  obtain ⟨x, hx⟩ := hu
  have hn : ¬ ∀ p ∈ F, MvPolynomial.eval (rep x) p = 0 :=
    fun hz => he.symm.subset (show rep x ∈ C from hF.symm ▸ hz) hx
  push Not at hn
  obtain ⟨p, hp, hnp⟩ := hn
  refine ⟨p, fun h => hnp (by rw [h, map_zero]), fun v hv hne => ?_⟩
  by_contra hn
  obtain ⟨c, hc, he'⟩ := rep_ofVector v hv
  have hm : rep (ofVector v hv) ∈ C := he.subset hn
  rw [he', hC.nonzero_smul_iff v hc, hF] at hm
  exact hne (hm p hp)

theorem irreducible (hn : 0 < n) : IrreducibleSpace (Space n) := by
  have hv : (1 : Vec n) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hn⟩)
  apply (irreducibleSpace_def _).mpr
  refine ⟨⟨ofVector 1 hv, mem_univ _⟩, ?_⟩
  intro U V hU hV hu hv'
  obtain ⟨p, hp, hpu⟩ := polynomial_of_open hU (hu.mono inter_subset_right)
  obtain ⟨q, hq, hqv⟩ := polynomial_of_open hV (hv'.mono inter_subset_right)
  obtain ⟨v, h, hv⟩ := ((PrimeChart.frequently_eval_ne (mul_ne_zero hp hq) 1).and_eventually
    (continuousAt_id.eventually_ne hv)).exists
  rw [map_mul, mul_ne_zero_iff] at h
  exact ⟨ofVector v hv, mem_univ _, hpu v hv h.1, hqv v hv h.2⟩

end ZilberPink.Coordinates.Ambient

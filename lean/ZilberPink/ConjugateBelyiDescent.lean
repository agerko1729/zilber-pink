import ZilberPink.ConjugateBelyiLoop
import ZilberPink.MultisectionIndex
import ZilberPink.BelyiCriterion

/-!
# Descent from polynomial pullbacks on arithmetic punctured lines
-/

namespace ZilberPink.Fuchsian

open Matrix Coordinates Set Function PathCover AffineLine Infinitesimal ConjugateReturn Tannakian
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P Q : Finset ℂ} {f : Space P → Space Q} (hf : (model P).RegularInCharts (model Q) f)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hq : ∀ t ∈ Q, IsAlgebraic ℚ t)
    {q : Polynomial ℂ} (hd : 0 < q.natDegree) (ha : ∀ n, IsAlgebraic ℚ (q.coeff n))
    (he : ∀ x, q.eval (coord x) = coord (f x))

include hd he in
private theorem dense_pull : DenseRange f := by
  letI := (model Q).t1
  have hu : (range f)ᶜ.Finite := by
    apply ((P.finite_toSet.image q.eval).preimage (coord_injective (F:=Q)).injOn).subset
    intro y hy
    obtain ⟨t,ht⟩ := IsAlgClosed.eval_surjective hd.ne' (coord y)
    refine ⟨t,?_,ht⟩
    by_contra hn
    exact hy ⟨of t hn,coord_injective ((he _).symm.trans ht)⟩
  have h : IsOpen (range f) := isClosed_compl_iff.mp hu.isClosed
  exact h.dense (range_nonempty f)

private theorem exists_algebraic_parameter (P : Finset ℂ) : ∃ x : Space P, IsAlgebraic ℚ (coord x) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty (Space P))
  obtain ⟨w,hw,hx⟩ := Specialization.algebraic_near (coord u) ((isOpen_punctured P).mem_nhds (coord_notMem u))
  exact ⟨of w hw,hx⟩

include ha in
private theorem eval_alg {t : ℂ} (ht : IsAlgebraic ℚ t) : IsAlgebraic ℚ (q.eval t) := by
  let K := algebraicClosure ℚ ℂ
  apply mem_algebraicClosure_iff.mp
  rw [Polynomial.eval_eq_sum_range]
  exact K.sum_mem fun i _ => K.mul_mem (mem_algebraicClosure_iff.mpr (ha i)) (K.toSubalgebra.pow_mem (mem_algebraicClosure_iff.mpr ht) i)

variable {r : ℕ} {V : Variation (model Q) r}

include hp hq hd ha he in
theorem ArithmeticConnection.of_polynomial_pull (h : ArithmeticConnection (V.pullback hf)) : ArithmeticConnection V := by
  obtain ⟨x,hx⟩ := exists_algebraic_parameter P
  let y := planePoint (f x)
  have hy : IsAlgebraic ℚ y.val := by change IsAlgebraic ℚ (coord (f x));rw [← he];exact eval_alg ha hx
  let H := (hf.loops x).range
  have hi : H.FiniteIndex := hf.finiteIndex_of_denseRange (A:=ThreePointOptima.base P) (B:=ThreePointOptima.base Q)
    (dense_pull hd he) ((model P).point x)
  let m := H.index.factorial
  have hm : 0 < m := Nat.factorial_pos _
  obtain ⟨A,C,_,hl,_⟩ := V.exists_regular_realization
  let ρ := fun σ => conjugateRep y C σ hq hl
  have hu (σ) : powerTrace m (ρ σ) = powerTrace m (V.loopMatrices (classicalLine Q) y) := by
    funext g
    obtain ⟨a,rfl⟩ := (planeLoops_bijective (f x)).2 g
    have hak : a^m ∈ H := Subgroup.pow_mem_of_index_ne_zero_of_dvd hi.index_ne_zero a
      (fun _ hu hv => Nat.dvd_factorial hu hv)
    obtain ⟨b,hb⟩ := hak
    rw [powerTrace,powerTrace,← map_pow,← hb,planeLoops_matrix]
    exact BoundaryFamily.trace_on_image hf he C hl hp hq hd ha h x σ b
  have hfg : (Submodule.span ℂ (range fun σ => powerTrace m (ρ σ))).FG := by
    apply Submodule.fg_span
    exact (finite_singleton _).subset (by rintro _ ⟨σ,rfl⟩;exact hu σ)
  obtain ⟨S,_,hs⟩ := exists_generating_loops Q y
  apply (iff_countable_short hq C hl hs hy).mpr
  intro γ _
  refine (finite_values_of_power ρ hm hfg (.fromPath (.mk γ))).countable.mono ?_
  rintro _ ⟨σ,rfl⟩
  refine ⟨σ,?_⟩
  change (conjugateRep y C σ hq hl (.fromPath (.mk γ))).trace = _
  rw [conjugateRep,returnRep_loop]
  exact return_trace (conjugate_analytic hq C hl σ) (initial_map_det y C σ) γ

include hp hq hd ha he in
theorem ArithmeticConnection.iff_polynomial_pull : ArithmeticConnection V ↔ ArithmeticConnection (V.pullback hf) :=
  ⟨fun h => h.polynomial_pull hf hp hq hd ha he,of_polynomial_pull hf hp hq hd ha he⟩

include hp hq in
theorem ArithmeticConnection.iff_restrict (h : Q ⊆ P) :
    ArithmeticConnection V ↔ ArithmeticConnection (V.pullback (inclusion_regular h)) := by
  apply iff_polynomial_pull (inclusion_regular h) hp hq (q:=Polynomial.X) (by simp) _ (fun _ => Polynomial.eval_X)
  intro n
  rw [Polynomial.coeff_X]
  split
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

end
end ZilberPink.Fuchsian

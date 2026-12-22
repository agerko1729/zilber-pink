import ZilberPink.RationalCurves.Projection
import ZilberPink.HeckeRatio.Matches

/-!
# Comparing the separate and total degrees on projections

For an irreducible plane equation with equal separate degrees d,
total degree at most d forces both pure top terms to occur. A
single off-diagonal point then rules out a diagonal component.
-/

namespace ZilberPink.Legendre.ModularValuation.Extreme
open AtInfinity CuspBalance Polynomial Bivariate
noncomputable section

private def pairs (m n : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 n

private theorem inject {m n i j : ℕ} : pairs m n = pairs i j ↔ m = i ∧ n = j := by
  constructor
  · intro h
    have he (k : Fin 2) := DFunLike.congr_fun h k
    exact ⟨by simpa [pairs] using he 0,by simpa [pairs] using he 1⟩
  rintro ⟨rfl,rfl⟩
  rfl

private theorem mono (i j : ℕ) (a : ℂ) :
    equivMvPolynomial ℂ (monomial j (monomial i a)) = MvPolynomial.monomial (pairs i j) a := by
  simp only [←C_mul_X_pow_eq_monomial,map_mul,map_pow,equivMvPolynomial_C_C,
    equivMvPolynomial_C_X,equivMvPolynomial_X,MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial,MvPolynomial.monomial_mul,mul_one,pairs]

theorem coeff (p : Bivar) (m n : ℕ) :
    (equivMvPolynomial ℂ p).coeff (pairs m n) = (p.coeff n).coeff m := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,MvPolynomial.coeff_add,coeff_add,hf,hg]
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add,MvPolynomial.coeff_add,coeff_add,hf,hg]
    | monomial i a =>
      rw [mono,MvPolynomial.coeff_monomial,coeff_monomial]
      by_cases hi : i=m <;> by_cases hj : j=n <;>
        simp [inject,hi,hj,coeff_monomial]

theorem pure (p : Bivar) (hp : p ≠ 0) (he : innerDegree p = p.natDegree)
    (hd : (equivMvPolynomial ℂ p).totalDegree ≤ p.natDegree) :
    (equivMvPolynomial ℂ p).coeff (Finsupp.single 0 p.natDegree) ≠ 0 ∧
      (equivMvPolynomial ℂ p).coeff (Finsupp.single 1 p.natDegree) ≠ 0 := by
  have h (m n : ℕ) (hn : (p.coeff n).coeff m ≠ 0) : m+n ≤ p.natDegree := by
    rw [←coeff] at hn
    have hh := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hh
    simpa [pairs] using hh
  have nn (p : Bivar) (hp : p ≠ 0) : ∃ m, (p.coeff p.natDegree).coeff m ≠ 0 :=
    ⟨p.leadingCoeff.natDegree,leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)⟩
  obtain ⟨m,hm⟩ := nn p hp
  have hm' := h _ _ hm
  have hh : swap p ≠ 0 := fun h => hp (by rw [←swap_swap_apply p,h,map_zero])
  obtain ⟨n,hn⟩ := nn _ hh
  rw [Schneider.swapped_coeff,Schneider.degree_swap,he] at hn
  have hn' := h _ _ hn
  rw [←coeff] at hm hn
  constructor
  · simpa [pairs,show n=0 by omega] using hn
  simpa [pairs,show m=0 by omega] using hm

theorem eval_eq (p : Bivar) (x y : ℂ) :
    MvPolynomial.eval ![x,y] (equivMvPolynomial ℂ p) = (aevalAeval x y) p := by
  have h : (aevalAeval x y).comp (equivMvPolynomial ℂ).symm.toAlgHom =
      MvPolynomial.aeval ![x,y] := by
    ext i
    fin_cases i <;> simp
  have ht := DFunLike.congr_fun h (equivMvPolynomial ℂ p)
  change (aevalAeval x y) ((equivMvPolynomial ℂ).symm (equivMvPolynomial ℂ p)) = _ at ht
  rw [AlgEquiv.symm_apply_apply] at ht
  exact ht.symm

theorem diagonal (p : Bivar) (hp : Irreducible p) {x y : ℂ}
    (he : aevalAeval x y p = 0) (hn : x ≠ y) :
    ∃ v : ℂ, MvPolynomial.eval ![v,v] (equivMvPolynomial ℂ p) ≠ 0 := by
  by_contra! h
  have hh : p.eval X = 0 := by
    apply Polynomial.funext
    intro v
    have ht := h v
    rw [eval_eq] at ht
    rw [eval_zero]
    have hg : (evalRingHom v).comp (evalRingHom X) = (aevalAeval v v).toRingHom := by
      ext <;> simp
    exact (DFunLike.congr_fun hg p).trans ht
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hh
  rcases hp.isUnit_or_isUnit hq with hu|hu
  · have := (hu.map (evalRingHom X)).ne_zero
    simp at this
  have hi := (hu.map (aevalAeval x y)).ne_zero
  rw [hq,map_mul] at he
  have hv := (mul_eq_zero.mp he).resolve_right hi
  simp at hv
  exact hn (sub_eq_zero.mp hv).symm

end
end ZilberPink.Legendre.ModularValuation.Extreme

/-!
# The remaining pairs of modular projections

The triples and quadruples in this criterion are ordinary.
No indicated pair is contained in an affine rational image closure.
Every indicated pair satisfies an irreducible polynomial
equation with two equal degrees of at least two. Its total degree has
to be strictly larger. Neither finiteness test is assumed
elsewhere in the reduction.
-/

namespace ZilberPink.Legendre.ModularValuation
open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount
open Polynomial Legendre.AtInfinity Legendre.CuspBalance
open Polynomial.Bivariate (equivMvPolynomial)
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X} {i j : Fin k}

/-- The highest terms involve both variables. Equality of the
two separate degrees need not mean symmetry in the variables. -/
def HigherProjection (Y : Subvariety (power k).X) (i j : Fin k) : Prop :=
  ¬RationalProjection Y i j ∧ ∃ p : Bivar, Irreducible p ∧ innerDegree p = p.natDegree ∧ 2 ≤ p.natDegree ∧
    p.natDegree < (equivMvPolynomial ℂ p).totalDegree ∧
    ∀ x ∈ (Y : Set (power k).X), PlaneZeros.eval p (invariant x i) (invariant x j) = 0

private theorem test_or_higher
    (hd : sdim Y ≤ 1) (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    (hr : (TriangleCusp.joint k).V.data.a Y = k) (hm : AllMoving Y) (hij : i ≠ j) :
    PairTest Y i j ∨ HigherProjection Y i j := by
  by_cases hk : RationalProjection Y i j
  · exact .inl (test_of_rational_projection hd ha hr hm hij hk)
  rcases test_or_equal_degrees hd i j with h|⟨p,hp,he,hv⟩
  · exact .inl h
  by_cases h₀ : 2 ≤ p.natDegree
  swap
  · exact (hk (linear_projection p hp he (by omega) hv)).elim
  let F := equivMvPolynomial ℂ p
  by_cases ht : p.natDegree < F.totalDegree
  · exact .inr ⟨hk,p,hp,he,h₀,ht,hv⟩
  obtain ⟨x,hx,hf⟩ := free_of_full hr
  have hxy : invariant x i ≠ invariant x j := by
    intro hh
    apply hf.2 i j hij
    apply (matched_iff x i j).mpr
    change relatedJ (invariant x i) (invariant x j)
    rw [hh]
    exact (matched_iff x j j).mp (Related.refl _)
  have hq : ∀ x ∈ (Y : Set (power k).X), aevalAeval (invariant x i) (invariant x j) p = 0 := by
    simpa only [eval_bivar] using hv
  have hδ := Extreme.diagonal _ hp (hq x hx) hxy
  obtain ⟨h₁,h₂⟩ := Extreme.pure p hp.ne_zero he (le_of_not_gt ht)
  have hn : 0 < p.natDegree := by omega
  left;left
  apply finite_match_of_height hd ha hr hm hij
  apply Plane.PurePowers.matched
  refine ⟨F,_,hn,le_of_not_gt ht,h₁,h₂,hδ,?_⟩
  rintro _ _ ⟨x,hx,rfl,rfl⟩
  exact (Extreme.eval_eq ..).trans (hq x hx)

def HigherTriples : Prop :=
  ∀ Y : Subvariety (power 3).X, sdim Y = 1 → (TriangleCusp.joint 3).V.data.a Y = 3 →
    Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X) → AllMoving Y →
    (∀ i j, i ≠ j → HigherProjection Y i j) → (ordinaryTriples Y).Finite

def HigherPairs : Prop :=
  ∀ Y : Subvariety (power 4).X, sdim Y = 1 → (TriangleCusp.joint 4).V.data.a Y = 4 →
    Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X) → AllMoving Y →
    HigherProjection Y 0 1 → HigherProjection Y 2 3 → (ordinaryPairs Y).Finite

/-- The conjunction is equivalent to modular curve finiteness. The two tests remain open here. -/
theorem curveFiniteness_iff_nonrational :
    CurveFiniteness ↔ HigherTriples ∧ HigherPairs := by
  rw [curveFiniteness_iff_ordinary]
  constructor
  · rintro ⟨ht,hp⟩
    exact ⟨fun Y hd hr ha hm _ => ht Y hd hr ha hm,fun Y hd hr ha hm _ _ => hp Y hd hr ha hm⟩
  rintro ⟨ht,hp⟩
  constructor
  · intro Y hd hr ha hm
    by_cases he : ∃ i j, i ≠ j ∧ PairTest Y i j
    · obtain ⟨i,j,hij,h⟩ := he
      exact (ordinary_triples_iff hd ha hr hm).mp (finite_triple_of_one_test hd.le ha hr hm hij h)
    exact ht Y hd hr ha hm fun i j hij => (test_or_higher hd.le ha hr hm hij).resolve_left fun h => he ⟨i,j,hij,h⟩
  intro Y hd hr ha hm
  by_cases he : PairTest Y 0 1 ∨ PairTest Y 2 3
  · exact (ordinary_pairs_iff hd.le ha hr hm).mp (finite_pairs_of_test hd.le ha hr hm he)
  exact hp Y hd hr ha hm ((test_or_higher (i:=0) (j:=1) hd.le ha hr hm (by decide)).resolve_left (fun h => he (.inl h)))
    ((test_or_higher (i:=2) (j:=3) hd.le ha hr hm (by decide)).resolve_left (fun h => he (.inr h)))

end
end ZilberPink.Legendre.ModularValuation

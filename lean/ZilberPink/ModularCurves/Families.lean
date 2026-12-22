import ZilberPink.ModularCurves.Projections
import ZilberPink.ModularCurves.Functions

/-!
# Images of rational maps on the affine line

The holes are the union of the zeros of the denominators. The
image closure can contain additional points.
-/

namespace ZilberPink.IncidenceCount

open Set HeightGap
noncomputable section
variable {X I : Type} {u : X → I → ℂ} {A : Set X}

theorem ComplexRatio.constant {f : ComplexRatio} (h : f.degree = 0) :
    ∃ c, ∀ t x, f.value t x → x = c := by
  have hp : f.num.natDegree = 0 := Nat.eq_zero_of_le_zero ((le_max_left _ _).trans_eq h)
  have hq : f.den.natDegree = 0 := Nat.eq_zero_of_le_zero ((le_max_right _ _).trans_eq h)
  refine ⟨f.num.coeff 0 / f.den.coeff 0,fun t x hx => ?_⟩
  rw [hx.2,Polynomial.eq_C_of_natDegree_eq_zero hp,Polynomial.eq_C_of_natDegree_eq_zero hq]
  simp

def ComplexRatio.polynomial (p : Polynomial ℂ) : ComplexRatio := ⟨p,1,isCoprime_one_right⟩

theorem ComplexRatio.degree_polynomial (p : Polynomial ℂ) : (polynomial p).degree = p.natDegree := by
  simp [degree,polynomial]

theorem ComplexRatio.value_polynomial (p : Polynomial ℂ) (t x : ℂ) :
    (polynomial p).value t x ↔ x = p.eval t := by
  simp [value,polynomial]

end
end ZilberPink.IncidenceCount

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj IncidenceCount
noncomputable section

variable {k : ℕ}
namespace RationalImage

def fraction (P Q : Fin k → Polynomial ℂ) (t : ℂ) : Vec k :=
  fun i => (P i).eval t / (Q i).eval t

theorem regular_fraction (H : Finset ℂ) (P Q : Fin k → Polynomial ℂ)
    (hd : ∀ t ∉ H, ∀ i, (Q i).eval t ≠ 0) :
    (model H).RegularInCharts (target k).M (fun t => into (fraction P Q (coord t))) := by
  let p (g : Polynomial ℂ) : PrimeChart.Pol 2 := g.eval₂ MvPolynomial.C (MvPolynomial.X 1)
  intro x
  refine ⟨univ,0,(0:Fin (k+1)),Fin.cons 1 (fun i => p (P i)),Fin.cons 1 (fun i => p (Q i)),
    isOpen_univ,mem_univ _,fun y _ => ⟨one_ne_zero,AffinePrincipal.nonzero _ _,fun j => ?_⟩⟩
  have he : (target k).M.chart (0:Fin (k+1)) (into (fraction P Q (coord y))) =
      Fin.cons 1 (fun i => (P i).eval (coord y) / (Q i).eval (coord y)) :=
    AffinePrincipal.chart_into _ _
  rw [he,chart_zero]
  refine Fin.cases (by simp) (fun i => ?_) j
  have hc : (MvPolynomial.eval ![1,coord y]).comp MvPolynomial.C = RingHom.id ℂ := by ext;simp
  simp only [Fin.cons_succ,p,Polynomial.hom_eval₂,hc,MvPolynomial.eval_X]
  exact ⟨hd _ (coord_notMem y) i,rfl⟩

theorem finite_level {H : Finset ℂ} {v : ℂ → Vec k}
    (hv : (model H).RegularInCharts (target k).M (fun t => into (v (coord t))))
    {i j : Fin k} {N : ℕ} (hn : 0 < N)
    (hf : ∃ t ∉ H, ¬CM.Correspondence N (v t i) (v t j)) :
    {t | t ∉ H ∧ CM.Correspondence N (v t i) (v t j)}.Finite := by
  let B := {x : Space H | CM.Correspondence N (v (coord x) i) (v (coord x) j)}
  have hb : IsClosed B := by
    simpa only [preimage_setOf_eq,tupleJ_into] using (closed_correspondence i j N hn).preimage hv.continuous
  have hh : B.Finite := by
    refine (model H).finite_proper_curve (sdim_whole H).le hb (subset_univ _) ?_
    obtain ⟨t,ht,he⟩ := hf
    exact fun h => he (h (mem_univ (AffineLine.of t ht)))
  apply (hh.image coord).subset
  rintro t ⟨ht,he⟩
  exact ⟨AffineLine.of t ht,he,rfl⟩

variable (f : Fin k → ComplexRatio)

def holes : Finset ℂ := Finset.univ.biUnion fun i => (f i).den.roots.toFinset

theorem valid (hd : ∀ i, (f i).den ≠ 0) (t : ℂ) :
    t ∉ holes f ↔ ∀ i, (f i).den.eval t ≠ 0 := by
  simp [holes,Polynomial.mem_roots (hd _),Polynomial.IsRoot.def]

def param (t : Space (holes f)) :=
  into (fun i => (f i).num.eval (coord t) / (f i).den.eval (coord t))

theorem regular (hd : ∀ i, (f i).den ≠ 0) :
    (model (holes f)).RegularInCharts (target k).M (param f) :=
  regular_fraction (holes f) (fun i => (f i).num) (fun i => (f i).den)
    (fun t h => (valid f hd t).mp h)

def curve (hd : ∀ i, (f i).den ≠ 0) : Subvariety (target k).X :=
  (regular f hd).imageClosure (whole (Space (holes f)))

theorem contains (hd : ∀ i, (f i).den ≠ 0) (u : Vec k) (h : ∃ t, ∀ i, (f i).value t (u i)) :
    into u ∈ (curve f hd : Set (target k).X) := by
  obtain ⟨t,ht⟩ := h
  let x : Space (holes f) := AffineLine.of t ((valid f hd t).mpr (fun i => (ht i).1))
  exact subset_closure ⟨x,mem_univ _,congrArg into (funext fun i => (ht i).2.symm)⟩

end RationalImage
end
end ZilberPink.Legendre.ModularValuation

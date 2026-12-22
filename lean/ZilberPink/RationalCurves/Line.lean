import ZilberPink.RationalCurves.Finiteness

/-!
# Elliptic sums on a punctured line

Every modular invariant of a system of upper charts is a rational
function of the affine coordinate. The punctures, as well as the
coefficients of these functions, can be arbitrary complex numbers.
-/

namespace ZilberPink.Legendre.ModularDescent

open Set Coordinates AffineLine Fuchsian Factors IncidenceCount
noncomputable section

private theorem reduce (p q : Polynomial ℂ) (hq : q ≠ 0) :
    ∃ f : ComplexRatio, ∀ t : ℂ, q.eval t ≠ 0 → f.value t (p.eval t / q.eval t) := by
  let d := GCDMonoid.gcd p q
  have hp : d * (p/d) = p := EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hq) (gcd_dvd_left ..)
  have hr : d * (q/d) = q := EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hq) (gcd_dvd_right ..)
  refine ⟨⟨p/d,q/d,isCoprime_div_gcd_div_gcd hq⟩,fun t ht => ?_⟩
  have hh : d.eval t * (q/d).eval t = q.eval t := by rw [←Polynomial.eval_mul,hr]
  have he : d.eval t * (p/d).eval t = p.eval t := by rw [←Polynomial.eval_mul,hp]
  obtain ⟨hd,hv⟩ := mul_ne_zero_iff.mp (hh.symm ▸ ht)
  exact ⟨hv,by rw [←hh,←he,mul_div_mul_left _ _ hd]⟩

variable {P : Finset ℂ} {k r : ℕ}

/-- Reduction cancels common factors without introducing holes
at parameters of the original punctured line. -/
theorem chart_ratio (U : UpperCharts (model P)) :
    ∃ f : ComplexRatio, ∀ x : Space P, f.value (coord x) (U.jValue x) := by
  by_cases hc : ∃ c, ∀ x, U.jValue x = c
  · obtain ⟨c,h⟩ := hc
    exact ⟨ComplexRatio.polynomial (Polynomial.C c),fun x => by simp [ComplexRatio.value_polynomial,h]⟩
  obtain ⟨n,p,h⟩ := rational U hc
  let q := polePolynomial P ^ n
  have he (t : ℂ) : q.eval t = poles P t ^ n := by simp [q,eval_polePolynomial]
  have hh (x : Space P) : q.eval (coord x) ≠ 0 := by
    rw [he]
    exact pow_ne_zero _ ((poles_ne_zero _ _).mpr (coord_notMem x))
  have hq : q ≠ 0 := by
    intro hq
    exact hh (Classical.choice (inferInstance : Nonempty (Space P))) (by rw [hq,Polynomial.eval_zero])
  obtain ⟨f,hf⟩ := reduce p q hq
  refine ⟨f,fun x => ?_⟩
  have hv := h (coord x) (coord_notMem x)
  simp only [modularFunction,Function.comp_apply,PlaneVariation.line_coord,←he] at hv
  rw [hv]
  exact hf _ (hh x)

theorem line_modular (U : Fin k → UpperCharts (model P)) {V : Variation (model P) r}
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard) :
    Variation.PullbackZilberPink (A:=LineProduct.base P) V := by
  choose f hf using fun i => chart_ratio (U i)
  exact ModularValuation.RationalImage.rational_modular (S:=LineProduct.base P)
    f U hr (fun x => ⟨coord x,fun i => hf i x⟩)

theorem elliptic_line {W : Fin k → Variation (model P) 2} (h : ∀ i, (W i).IsElliptic) :
    Variation.PullbackZilberPink (A:=LineProduct.base P) (ellipticSum h).V := by
  obtain ⟨U,hU⟩ := ellipticSum_presentation h (smooth P)
  exact line_modular U hU

open WeightedVariation in
theorem line_projectors {w : ℤ} (L : List (WeightedVariation (model P) w))
    (U : Fin k → UpperCharts (model P))
    (hr : ∀ x, (sum L).V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (Y : Subvariety (Space P)) :
    PairProjector.Bound (B:=LineProduct.base P) L Y (PointExcess.drops False (sum L).V Y 1) :=
  PairProjector.of_finite (B:=LineProduct.base P) (arith:=False) (L:=L)
    ((Variation.pullbackZilberPink_iff (A:=LineProduct.base P) (sum L).V).mp
      (line_modular (V:=(sum L).V) U hr)) Y

end
end ZilberPink.Legendre.ModularDescent

namespace ZilberPink.Coordinates.Variation

open Set
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- In dimension at most one, finiteness on all closed inputs
amounts to finiteness of the points of orbit loss at least two. -/
theorem finiteOptima_iff_loss_two (hd : sdim (whole B.X) ≤ 1) :
    V.FiniteOptima ↔ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole B.X)}.Finite := by
  let z := Classical.arbitrary B.X
  rw [← V.imageConclusion_curve_iff_smooth B.smooth hd z isClosed_univ,
    V.imageConclusion_curve_iff_finite_optima B.smooth hd z isClosed_univ]
  have hu : inside (univ : Set B.X) = univ := by ext; simp [inside]
  rw [←hu]
  exact ⟨fun h => h _ isClosed_univ,V.finiteOptima_of_whole_curve B.smooth hd⟩

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.BKU
open AffineLine DomainQuotient Legendre.Factors Set
noncomputable section

/-- The period image and singularity test use the same quotient. -/
theorem of_pullbackZilberPink {S : ModelObj} {r : ℕ} {V : Variation S.M r}
    (h : Variation.PullbackZilberPink (A:=S) V)
    (z : S.X) (Γ : Subgroup (RationalChange r)) (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.ArithmeticLevel S.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg S.smooth)) :
    (maximalMembers (atypical V hg)).Finite ∧ ZilberPink.locus (atypical V hg) ≠ univ := by
  rw [atypical_eq V hg S.smooth hl.domain hp, V.atypicalBySheaf_eq,
    V.atypicalByDimension_eq S.smooth hg hl.domain]
  obtain ⟨hu, hn⟩ := (V.domainConclusion_of_finiteOptima S.smooth hg
    (V.domainGeometry S.smooth hg hl.domain) (V.pullbackZilberPink_iff.mp h)).2
  exact ⟨hu.1, hn⟩

variable {P : Finset ℂ} {k : ℕ} {W : Fin k → Variation (model P) 2} (h : ∀ i, (W i).IsElliptic)

/-- Both atypicality clauses for any sum of elliptic variations on
a complex punctured line. The variation may have fixed factors. -/
theorem elliptic_line (z : Space P) (Γ : Subgroup (RationalChange (ellipticSum h).r))
    (hg : (ellipticSum h).V.monodromyGroup z ≤ Γ)
    (hl : (ellipticSum h).V.ArithmeticLevel (smooth P) z Γ)
    (hp : IsProperMap ((ellipticSum h).V.hodgePeriodMap hg (smooth P))) :
    (maximalMembers (atypical (ellipticSum h).V hg)).Finite ∧
      ZilberPink.locus (atypical (ellipticSum h).V hg) ≠ univ :=
  of_pullbackZilberPink (S:=LineProduct.base P) (Legendre.ModularDescent.elliptic_line h) z Γ hg hl hp

/-- Without properness or an arithmetic ground field, the
numerically exceptional points are already finite. -/
theorem finite_elliptic_line_exceptions :
    {x | (ellipticSum h).V.pointOrbitRank x + 2 ≤ (ellipticSum h).V.data.a (whole (Space P))}.Finite := by
  let V := (ellipticSum h).V
  have hf := (V.pullbackZilberPink_iff (A:=LineProduct.base P)).mp
    (Legendre.ModularDescent.elliptic_line h)
  exact (V.finiteOptima_iff_loss_two (B:=LineProduct.base P) (sdim_whole P).le).mp hf

end
end ZilberPink.Coordinates.BKU

/-!
# The proper-map conjecture for one variation on a smooth curve

Finiteness of maximal atypical members at one arithmetic level
forces the whole atypical locus to be closed and proper. In base
dimension at most one it therefore contains only finitely many
points of orbit loss at least two. The converse includes singular
period values at the same level.
-/

namespace ZilberPink.Coordinates.BKU

open Set DomainQuotient

theorem maximal_iff_finiteOptima_curve {B : ModelObj} {r : ℕ} (V : Variation B.M r)
    {z : B.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.ArithmeticLevel B.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
    (hd : sdim (whole B.X) ≤ 1) :
    (maximalMembers (atypical V hg)).Finite ↔ V.FiniteOptima := by
  refine ⟨fun h => ?_,fun h => (of_pullbackZilberPink (S:=B) (V.pullbackZilberPink_iff.mpr h) z Γ hg hl hp).1⟩
  letI := B.M.noetherian
  rw [atypical_eq V hg B.smooth hl.domain hp] at h
  have hf := finite_inside_curve B.smooth.1 hd (finiteLocus_of_finite_max B.smooth.1 _ h).2.2
    (V.atypicalBySheaf_ne_univ (B:=B) hg hl.domain)
  apply (V.finiteOptima_iff_loss_two (B:=B) hd).mpr
  have hi : Function.Injective (ZilberPink.point : B.X → Subvariety B.X) :=
    fun _ _ he => singleton_injective (congrArg (fun Z : Subvariety B.X => (Z : Set B.X)) he)
  refine (hf.preimage hi.injOn).subset fun x hx => ?_
  have ht : ZilberPink.point x ∈ V.atypicalBySheaf B.smooth hg hl.domain := by
    rw [V.atypicalBySheaf_eq,V.atypicalByDimension_eq B.smooth hg hl.domain,
      Variation.chosenCombined,V.chosenImageNumerical_eq]
    exact Or.inl ((V.imageNumerical_curve_iff_smooth B.smooth hd z).mpr ⟨x,rfl,hx⟩)
  exact subset_iUnion₂_of_subset (ZilberPink.point x) ht (fun _ hy => hy)

end ZilberPink.Coordinates.BKU

import ZilberPink.ComparisonMovingClosed
import ZilberPink.ComparisonOrbitIndex

/-!
# Hecke and algebraic-value conditions at a generic point

A single generic point works in every factor and at every
positive determinant. No descent of the modular invariants
to the algebraic numbers is required.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates MvPolynomial CM UpperCharts Factors Set
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {I : Type} (U : I → UpperCharts M)

private theorem test (k : ℕ) (hk : 0 < k) :
    ∃ p : MvPolynomial (Fin 2) ℂ, ∀ z : Vec 2, Correspondence k (z 0) (z 1) ↔ eval z p = 0 := by
  obtain ⟨P,hP⟩ := exists_correspondence_equation hk
  let e := fun R : Polynomial ℂ => ∑ j ∈ Finset.range (R.natDegree+1), C (R.coeff j)*X (0 : Fin 2)^j
  have he (R : Polynomial ℂ) (z : Vec 2) : eval z (e R) = R.eval (z 0) := by
    simp only [e,map_sum,map_mul,map_pow,eval_C,eval_X,Polynomial.eval_eq_sum_range]
  refine ⟨∑ i ∈ Finset.range (P.natDegree+1), e (P.coeff i) * X 1 ^ i,fun z => ?_⟩
  simp only [hP,map_sum,map_mul,map_pow,eval_X,he,AtInfinity.value,Polynomial.eval₂_eq_sum_range]
  rfl

theorem thin_of_correspondence {k : ℕ} (hk : 0 < k) {S : Set (Vec 2)}
    (h : ∀ z ∈ S, Correspondence k (z 0) (z 1)) (a : Vec 2) : S ∉ nhds a := by
  classical
  obtain ⟨p,hp⟩ := test k hk
  have hn : p ≠ 0 := by
    intro he
    obtain ⟨w,hw⟩ := (Set.finite_range (fun A : Rep k => Delta.J (frac A.mat Complex.I) + 768)).exists_notMem
    have hh := (hp ![Delta.J Complex.I + 768,w]).mpr (by rw [he,map_zero])
    obtain ⟨z,hz,hx,A,hA,hy⟩ := hh
    have hm := (mem_heckeValues hk hz).mpr ⟨A,hA,rfl⟩
    have ht := map_heckeValues hk hz (show 0 < Complex.I.im by simp) (σ:=RingEquiv.refl ℂ) (add_right_cancel hx)
    have hq : Delta.J (frac A z) ∈ heckeValues k Complex.I := by
      rw [← ht]
      exact Multiset.mem_map.mpr ⟨_,hm,rfl⟩
    obtain ⟨B,_,hb⟩ := Multiset.mem_map.mp hq
    exact hw ⟨B,(congrArg (fun v => v+768) hb).trans hy⟩
  intro ha
  obtain ⟨x,hx,hy⟩ := ((PrimeChart.frequently_eval_ne hn a).and_eventually ha).exists
  exact hx ((hp _).mp (h x hy))

def Corresponds (A B : UpperCharts M) (k : ℕ) : Set X :=
  {x | Correspondence k (A.jValue x) (B.jValue x)}

structure ValuePattern (Z : Subvariety X) (x : X) : Prop where
  mem : x ∈ (Z : Set X)
  generic : (Z : Set X) ⊆ M.arithmeticClosure {x}
  constant : ∀ i, IsAlgebraic ℚ ((U i).jValue x) → ∀ y ∈ (Z : Set X), (U i).jValue y = (U i).jValue x
  paired : ∀ i j k, 0 < k → x ∈ Corresponds (U i) (U j) k → (Z : Set X) ⊆ Corresponds (U i) (U j) k

variable [IrreducibleSpace X]

theorem continuous_jValue (A : UpperCharts M) (hs : M.Smooth) : Continuous (A.jValue ∘ M.value) :=
  continuous_iff_continuousAt.mpr fun x => (A.analytic_jValue hs (M.value x)).continuousAt

theorem pair_graphs (A B : UpperCharts M) (hs : M.Smooth) :
    let F := fun x => ![A.jValue x,B.jValue x]
    (∀ i : Fin 2, IsClosed (M.scalarGraph (fun x => F x i))) ∧ Continuous (F ∘ M.value) := by
  refine ⟨fun i => ?_,continuous_pi fun i => ?_⟩
  · fin_cases i
    · exact A.isClosed_jValue_graph hs
    exact B.isClosed_jValue_graph hs
  fin_cases i
  · exact continuous_jValue A hs
  exact continuous_jValue B hs

theorem isClosed_corresponds (A B : UpperCharts M) (hs : M.Smooth) {k : ℕ} (hk : 0 < k) :
    IsClosed (Corresponds A B k) := by
  obtain ⟨p,hp⟩ := test k hk
  obtain ⟨hF,hc⟩ := pair_graphs A B hs
  have h := ProjectiveModel.isClosed_polynomial_of_graphs hF hc p
  exact (Set.ext (fun x => (hp ![A.jValue x,B.jValue x]).symm) :
    {x | eval ![A.jValue x,B.jValue x] p = 0} = Corresponds A B k) ▸ h

theorem exists_valuePattern [Countable I] (hs : M.Smooth) (Z : Subvariety X) :
    ∃ x, ValuePattern U Z x := by
  let K := {z : ℂ // IsAlgebraic ℚ z}
  have hc : {z : ℂ | IsAlgebraic ℚ z}.Countable := by
    apply (countable_iUnion fun i => (HeightBox.scalars_finite i).countable).mono
    exact fun z hz => mem_iUnion.mpr ((HeightBox.exists_scalars_iff z).mpr hz)
  letI : Countable K := hc.to_subtype
  let D := fun a : I × K => (U a.1).jValue ⁻¹' {a.2.val}
  let E := fun a : I × I × {k : ℕ // 0 < k} => Corresponds (U a.1) (U a.2.1) a.2.2.val
  obtain ⟨x,hx,ha,h⟩ := M.exists_arithmetic_generic_avoiding Z (range D ∪ range E)
    ((countable_range D).union (countable_range E)) (by
      rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
      · exact (U a.1).isClosed_jValue_fiber hs _
      exact isClosed_corresponds _ _ hs a.2.2.property)
  refine ⟨x,hx,ha,fun i hi => ?_,fun i j k hk => ?_⟩
  · exact h (D (i,⟨_,hi⟩)) (Or.inl (mem_range_self _)) rfl
  exact h (E (i,j,⟨k,hk⟩)) (Or.inr (mem_range_self _))

end
end ZilberPink.Legendre.IsogenyHeight

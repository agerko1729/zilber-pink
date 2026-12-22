import ZilberPink.RationalCurves.Height

/-!
# Finiteness for rationally parametrized modular invariants

The coefficients are complex and constant coordinates and repetitions
are allowed. In the height argument only independent pairs of moving
coordinates need to be considered.
-/

namespace ZilberPink.IncidenceCount
open Set Legendre HeightGap
noncomputable section

theorem ComplexRatio.matched_values {X I : Type} {u : X → I → ℂ} {A : Set X}
    (f : I → ComplexRatio) (h : ∀ x ∈ A, ∃ t, ∀ i, (f i).value t (u x i))
    {i j : I} (hi : Moving u A i) (hj : Moving u A j) (hn : Independent u A i j) :
    MatchedHeight (Values u A i j) := by
  have pos (i) (hi : Moving u A i) : 0 < (f i).degree := by
    by_contra! hh
    obtain ⟨c,he⟩ := ComplexRatio.constant (Nat.eq_zero_of_le_zero hh)
    refine hi ⟨c,fun x hx => ?_⟩
    obtain ⟨t,ht⟩ := h x hx
    exact he t _ (ht i)
  have hu (x : X) (hx : x ∈ A) : (f i).pair (f j) (u x i) (u x j) := by
    obtain ⟨t,ht⟩ := h x hx
    exact ⟨t,ht i,ht j⟩
  have hv : (f i).separate (f j) := by
    intro N hN
    obtain ⟨x,hx,hv⟩ := hn N hN
    exact ⟨u x i,u x j,hu x hx,hv⟩
  apply (ComplexRatio.matched (pos _ hi) (pos _ hj) hv).mono
  rintro _ _ ⟨x,hx,rfl,rfl⟩
  exact hu x hx

theorem MatchedHeight.Tests.of_parametrization {X I : Type} {u : X → I → ℂ} {A : Set X}
    (f : I → ComplexRatio) (h : ∀ x ∈ A, ∃ t, ∀ i, (f i).value t (u x i)) :
    MatchedHeight.Tests u A := by
  apply Covers.off_one ∅ (by simp)
  exact fun _ _ hi hj hn _ _ => ComplexRatio.matched_values f h hi hj hn

end
end ZilberPink.IncidenceCount

namespace ZilberPink.Legendre.ModularValuation.RationalImage

open Set Polynomial Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj IncidenceCount
noncomputable section

variable {k : ℕ} (f : Fin k → ComplexRatio)

theorem rational_curve (hd : ∀ i, (f i).den ≠ 0) : MatchCurve (curve f hd) := by
  let S : ModelObj := ⟨Space (holes f),2,model (holes f),AffineLine.smooth (holes f)⟩
  apply MatchCurve.image (S:=S) (regular f hd)
    (((regular f hd).sdim_imageClosure_le _).trans_eq (AffineLine.sdim_whole (holes f)))
  apply MatchedHeight.Tests.of_parametrization f
  intro x _
  refine ⟨coord x,fun i => ⟨(valid f hd _).mp (coord_notMem x) i,?_⟩⟩
  exact congrFun (tupleJ_into _) i

variable {S : ModelObj} {r : ℕ} {V : Variation S.M r}

theorem rational_on_closed (U : Fin k → UpperCharts S.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    {A : Set S.X} (hA : IsClosed A) (hc : ∀ x ∈ A, ∃ t, ∀ i, (f i).value t ((U i).jValue x)) :
    (optima V.data.e (inside A)).Finite := by
  by_cases ha : A.Nonempty
  swap
  · apply finite_empty.subset
    intro Y hY
    exact (ha (Y.isIrreducible.nonempty.mono hY.1)).elim
  obtain ⟨x,hx⟩ := ha
  obtain ⟨t,ht⟩ := hc x hx
  have hd (i) : (f i).den ≠ 0 := fun h => (ht i).1 (by rw [h,Polynomial.eval_zero])
  refine finite_modular_input (C:=curve f hd) U hr hA (fun x hx => contains f hd _ (hc x hx))
    (fun x _ => (V.domain_isGreatest (whole S.X)).2 ⟨x,mem_univ _,rfl⟩) ?_
  exact fun _ hy _ => (rational_curve f hd).finite_over hy

theorem rational_modular
    (U : Fin k → UpperCharts S.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, ∃ t, ∀ i, (f i).value t ((U i).jValue x)) :
    Variation.PullbackZilberPink (A:=S) V := by
  have hd (i) : (f i).den ≠ 0 := by
    obtain ⟨t,ht⟩ := hc (Classical.choice (inferInstance : Nonempty S.X))
    exact fun h => (ht i).1 (by rw [h,Polynomial.eval_zero])
  exact (rational_curve f hd).modular U hr (fun x => contains f hd _ (hc x))

theorem rational_system
    (U : Fin k → UpperCharts S.M)
    (hc : ∀ x, ∃ t, ∀ i, (f i).value t ((U i).jValue x)) :
    Variation.PullbackZilberPink (A:=S) (Factors.system U).V := rational_modular f U (system_rank U) hc

open DomainQuotient in
theorem rational_proper (D : StalkVariation S.M r)
    (z : S.X) (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hl : D.atlas.ArithmeticLevel S.smooth z Γ) (hp : IsProperMap (D.atlas.hodgePeriodMap hg S.smooth))
    (U : Fin k → UpperCharts S.M)
    (hr : ∀ x, D.atlas.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, ∃ t, ∀ i, (f i).value t ((U i).jValue x)) :
    (maximalMembers (BKU.atypical D.atlas hg)).Finite ∧ ZilberPink.locus (BKU.atypical D.atlas hg) ≠ Set.univ := by
  obtain ⟨hu,hp'⟩ := BKU.of_finiteOptima S D z Γ hg hl hp (D.atlas.pullbackZilberPink_iff.mp (rational_modular f U hr hc))
  exact ⟨hu.1,hp'⟩

open WeightedVariation in
theorem rational_projectors {w : ℤ} (L : List (WeightedVariation S.M w)) (U : Fin k → UpperCharts S.M)
    (hr : ∀ x, (sum L).V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, ∃ t, ∀ i, (f i).value t ((U i).jValue x)) (Y : Subvariety S.X) :
    PairProjector.Bound (B:=S) L Y (PointExcess.drops False (sum L).V Y 1) :=
  PairProjector.of_finite ((sum L).V.pullbackZilberPink_iff.mp (rational_modular f U hr hc)) Y

end
end ZilberPink.Legendre.ModularValuation.RationalImage

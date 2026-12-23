import ZilberPink.RationalCurves.Unirational
import ZilberPink.BKUJointStationary

/-!
# Rank-two moving summands on a punctured line

Horizontality forces adjacent labels in every moving factor of
rank two. Purity gives the same shift to weight one for all of
them. The grading, hence the pointwise orbit rank of the full
moving sum, is unchanged. Summands of period dimension zero
can have arbitrary rank.
-/

namespace ZilberPink.Coordinates.Variation

open GradingLie
variable {X : Type} [TopologicalSpace X] {d r : ℕ} {M : ProjectiveModel X d}

theorem tateShift_rank (V : Variation M r) (n : ℤ) (x : X) :
    (V.tateShift n).pointOrbitRank x = V.pointOrbitRank x := by
  have he : fiber (V.tateShift n) x = fiber V x := by
    unfold fiber grade
    have h : (fun i => ((2 * (V.tateShift n).label i - (V.tateShift n).weight : ℤ) : ℂ)) =
        (fun i => ((2 * V.label i - V.weight : ℤ) : ℂ)) := by
      funext i
      change ((2 * (V.label i - n) - (V.weight - 2*n) : ℤ) : ℂ) = _
      congr 1
      omega
    rw [h]
    rfl
  exact mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0)
    ((rank_fiber _ x).symm.trans ((congrArg GradingLie.rank he).trans (rank_fiber _ x)))

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Legendre.ModularDescent

open Coordinates WeightedVariation AffineLine Factors
noncomputable section

variable {X : Type} [TopologicalSpace X] {d : ℕ} {M : ProjectiveModel X d}
    {w : ℤ} {A B : WeightedVariation M w}

/-- The zero-rank sum works also in even weight. -/
private def ModularBlocks (A : WeightedVariation M w) : Prop :=
  (A.r = 0 ∨ w - 2*(w/2) = 1) ∧ ∃ (k : ℕ) (U : Fin k → UpperCharts M), ∀ x,
    Nonempty (Decomposition (TateShift.label A.V.label (w/2)) (A.V.H x x) (fun i => (U i).value x x))

private theorem modularBlocks_two [IrreducibleSpace X] (hm : M.Smooth) (hr : A.r ≤ 2)
    (hp : 0 < A.V.data.p (whole X)) : ModularBlocks A := by
  obtain ⟨r,V,hw⟩ := A
  change r ≤ 2 at hr
  change 0 < V.data.p _ at hp
  obtain ⟨i,j,hij⟩ := V.adjacent_of_positive_period hp
  have hne : i ≠ j := by rintro rfl;omega
  have he : r = 2 := by omega
  subst r
  obtain ⟨n,h⟩ := V.elliptic_shift hp
  have hn : V.weight - 2*n = 1 := h.1
  have he : n = w/2 := by omega
  subst n
  obtain ⟨U,hU⟩ := h.exists_decomposition hm
  exact ⟨.inr (by omega),1,fun _ => U,fun x =>
    ⟨(Classical.choice (hU x)).reindex (fun _ : Fin 1 => ()) (fun _ => ⟨0,rfl⟩) (fun _ => rfl)⟩⟩

private theorem ModularBlocks.plus (h : ModularBlocks A) (g : ModularBlocks B) :
    ModularBlocks (A.plus B) := by
  obtain ⟨ha,k,U,hU⟩ := h
  obtain ⟨hb,l,V,hV⟩ := g
  let e := (finSumFinEquiv (m:=k) (n:=l)).symm
  refine ⟨show A.r + B.r = 0 ∨ _ from by omega,k+l,fun i => Sum.elim U V (e i),fun x => ?_⟩
  have he : TateShift.label (A.plus B).V.label (w/2) =
      Fin.append (TateShift.label A.V.label (w/2)) (TateShift.label B.V.label (w/2)) := by
    change (fun i => Fin.append A.V.label B.V.label i - w/2) = _
    funext i
    induction i using Fin.addCases <;> simp [TateShift.label]
  rw [he]
  let P := (Classical.choice (hU x)).plus (Classical.choice (hV x))
  refine ⟨P.reindex e e.surjective (fun i => ?_)⟩
  dsimp only
  cases e i <;> rfl

private theorem ModularBlocks.freeze (h : ModularBlocks A) (x : X) :
    ModularBlocks (A.freeze x) := by
  obtain ⟨ha,k,U,hU⟩ := h
  exact ⟨ha,k,fun i => (U i).pullback (M.regular_const M x),fun _ => hU x⟩

private theorem modularBlocks_sum (L : List (WeightedVariation M w))
    (h : ∀ A ∈ L, ModularBlocks A) : ModularBlocks (sum L) := by
  induction L with
  | nil => exact ⟨.inl rfl,0,Fin.elim0,fun _ => ⟨Decomposition.empty _⟩⟩
  | cons A L ih => exact (h A List.mem_cons_self).plus (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

private theorem ModularBlocks.charts (h : ModularBlocks A) :
    ∃ (k : ℕ) (U : Fin k → UpperCharts M), ∀ x,
      A.V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard := by
  obtain ⟨ha,k,U,hU⟩ := h
  refine ⟨k,U,fun x => ?_⟩
  let P := Classical.choice (hU x)
  rcases ha with ha|ha
  · rw [←P.orbit_rank]
    haveI : IsEmpty (Fin A.r) := by rw [ha];infer_instance
    unfold Variation.pointOrbitRank
    congr 1 <;> exact Subsingleton.elim _ _
  rw [←A.V.tateShift_rank (w/2)]
  apply P.pointOrbitRank (V:=A.V.tateShift (w/2))
  change A.V.weight - 2*(w/2) = 1
  rwa [A.weight]

/-- No irreducibility of monodromy or choice of a Tate twist is required. -/
theorem rank_two_charts [IrreducibleSpace X] (hm : M.Smooth) (L : List (WeightedVariation M w))
    (h : ∀ T ∈ L, T.r ≤ 2 ∧ 0 < T.V.data.p (whole X)) :
    ∃ (k : ℕ) (U : Fin k → UpperCharts M), ∀ x,
      (sum L).V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard :=
  (modularBlocks_sum L fun T hT => modularBlocks_two hm (h T hT).1 (h T hT).2).charts

/-- Test lists drawn from the moving summands, adjoining one frozen
fiber of their joint variation. -/
theorem finite_with_stationary {S : ModelObj} (L : List (WeightedVariation S.M w))
    (test : ∀ K : List (WeightedVariation S.M w), (∀ T ∈ K, T ∈ L ∧ 0 < T.V.data.p (whole S.X)) →
      ∀ x, ((sum K).V.frozenPair x).FiniteOptima) :
    Variation.PullbackZilberPink (A:=S) (sum L).V := by
  classical
  let Y := whole S.X
  let K := L.filter fun T => decide (0 < T.V.data.p Y)
  let H := JointCentralizer.stationary (B:=S) Y L
  have hc : (sum H).V.data.p Y = 0 := JointCentralizer.stationary_period (B:=S) Y L
  have hf : ((sum K).plus (sum H)).V.FiniteOptima := by
    apply FrozenOne.finiteOptima (B:=S) (sum K) (sum H) hc
    apply test K
    intro T hT
    simpa [K,Y] using hT
  rw [←sum_append] at hf
  have hv : (sum (K++H)).V.LocalHodgeRepresentation (sum L).V := by
    apply representation_sum
    intro T hT
    apply Variation.LocalHodgeQuotient.representation
    apply quotient_of_mem
    rw [List.mem_append]
    by_cases hp : 0 < T.V.data.p Y
    · left; simp [K,hT,hp]
    have he : T.V.data.p Y = 0 := le_antisymm (le_of_not_gt hp) (Int.natCast_nonneg _)
    exact .inr ((JointCentralizer.mem_stationary (B:=S) Y L T).mpr ⟨hT,he⟩)
  exact (Variation.pullbackZilberPink_iff (A:=S) _).mpr (hv.finiteOptima S.smooth hf)

variable {P : Finset ℂ}

/-- On the punctured complex line, period-zero summands of any rank
may be included. The theorem controls optima after regular pullback. -/
theorem rank_two_line (L : List (WeightedVariation (model P) w))
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole (Space P)) → T.r ≤ 2) :
    Variation.PullbackZilberPink (A:=LineProduct.base P) (sum L).V := by
  let S := LineProduct.base P
  apply finite_with_stationary (S:=S) L
  intro K hK x
  have hk : ModularBlocks (sum K) := modularBlocks_sum K fun T hT =>
    modularBlocks_two (smooth P) (h T (hK T hT).1 (hK T hT).2) (hK T hT).2
  obtain ⟨k,U,hr⟩ := ((hk.freeze x).plus hk).charts
  exact (Variation.pullbackZilberPink_iff (A:=S) _).mp (line_modular U hr)

/-- Uniform in the points of positive numerical excess on each fixed
irreducible input. The pair of summands may depend on the point. -/
theorem rank_two_line_projectors (L : List (WeightedVariation (model P) w))
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole (Space P)) → T.r ≤ 2)
    (Y : Subvariety (Space P)) :
    PairProjector.Bound (B:=LineProduct.base P) L Y (PointExcess.drops False (sum L).V Y 1) :=
  PairProjector.of_finite (B:=LineProduct.base P) (arith:=False) (L:=L)
    ((Variation.pullbackZilberPink_iff (A:=LineProduct.base P) (sum L).V).mp (rank_two_line L h)) Y

/-- The represented list need not have the same weight. For example,
it can consist of weight-zero summands in the endomorphism variations. -/
theorem represented_line_projectors (L : List (WeightedVariation (model P) w))
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole (Space P)) → T.r ≤ 2)
    {S : ModelObj} {v : ℤ} {f : S.X → Space P} (hf : S.M.RegularInCharts (model P) f)
    (K : List (WeightedVariation S.M v))
    (hk : ∀ T ∈ K, ((sum L).V.pullback hf).LocalHodgeRepresentation T.V) (Y : Subvariety S.X) :
    PairProjector.Bound (B:=S) K Y (PointExcess.drops False (sum K).V Y 1) := by
  have hv := (Variation.pullbackZilberPink_iff (A:=LineProduct.base P) (sum L).V).mp (rank_two_line L h)
  exact PairProjector.of_finite ((representation_sum K hk).finiteOptima S.smooth
    (hv.regular_pullback hf (smooth P))) Y

/-- Fixed summands are unrestricted. -/
theorem rank_two_on_lines {S : ModelObj} (L : List (WeightedVariation S.M w))
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole S.X) → T.r ≤ 2) :
    Variation.FiniteOnLines (S := S) (sum L).V := by
  intro P f hf
  change (WeightedVariation.pullback hf (sum L)).V.FiniteOptima
  rw [pullback_sum]
  apply (Variation.pullbackZilberPink_iff (A:=LineProduct.base P) _).mp
  apply rank_two_line
  intro T hT hpos
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hT
  change 0 < (W.V.pullback hf).data.p (whole (Space P)) at hpos
  rw [W.V.pullback_period hf S.smooth] at hpos
  exact h W hW (hpos.trans_le (W.V.period_mono (le_whole _)))

/-- The base admits a dominant regular map from an affine principal
open. Its dimension is unrestricted. The joint period dimension
is at most one. -/
theorem rank_two_unirational {S : ModelObj} {n : ℕ} {p : PrimeChart.Pol n} {hp : p ≠ 0}
    {φ : (AffinePrincipal.obj p hp).X → S.X}
    (hφ : (AffinePrincipal.obj p hp).M.RegularInCharts S.M φ) (hs : DenseRange φ)
    (L : List (WeightedVariation S.M w))
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole S.X) → T.r ≤ 2)
    (hd : (sum L).V.data.p (whole S.X) ≤ 1) :
    Variation.PullbackZilberPink (A:=S) (sum L).V :=
  (sum L).V.finite_of_period_lines hφ hs hd (fun P f hf _ => rank_two_on_lines L h P f hf)

variable {S : ModelObj} {k : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
  {φ : (AffinePrincipal.obj p hp).X → S.X}

theorem elliptic_unirational (hφ : (AffinePrincipal.obj p hp).M.RegularInCharts S.M φ)
    (hs : DenseRange φ) {W : Fin k → Variation S.M 2} (h : ∀ i, (W i).IsElliptic)
    (hd : (ellipticSum h).V.data.p (whole S.X) ≤ 1) :
    Variation.PullbackZilberPink (A:=S) (ellipticSum h).V := by
  apply rank_two_unirational hφ hs (List.ofFn (fun i => (h i).weighted)) _ hd
  intro T hT _
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hT
  exact le_refl 2

end
end ZilberPink.Legendre.ModularDescent

namespace ZilberPink.Coordinates.BKU

open DomainQuotient WeightedVariation Set
noncomputable section

variable {S : ModelObj}

/-- On a base dominated by an affine principal open, fixed summands
of arbitrary rank are allowed. The joint period dimension is at most
one, even if the base has higher dimension. -/
theorem rank_two_period_curve {d : ℕ} {q : PrimeChart.Pol d} {hq : q ≠ 0}
    {φ : (AffinePrincipal.obj q hq).X → S.X}
    (hφ : (AffinePrincipal.obj q hq).M.RegularInCharts S.M φ) (hs : DenseRange φ)
    {w : ℤ} (L : List (WeightedVariation S.M w))
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole S.X) → T.r ≤ 2)
    (hd : (sum L).V.data.p (whole S.X) ≤ 1)
    (z : S.X) (Γ : Subgroup (RationalChange (sum L).r)) (hg : (sum L).V.monodromyGroup z ≤ Γ)
    (hl : (sum L).V.ArithmeticLevel S.smooth z Γ) (hp : IsProperMap ((sum L).V.hodgePeriodMap hg S.smooth)) :
    (maximalMembers (atypical (sum L).V hg)).Finite ∧ ZilberPink.locus (atypical (sum L).V hg) ≠ univ :=
  of_pullbackZilberPink (Legendre.ModularDescent.rank_two_unirational hφ hs L h hd) z Γ hg hl hp

end
end ZilberPink.Coordinates.BKU

import ZilberPink.CompactCounts.Conjugates
import ZilberPink.CompactCounts.Counting
import ZilberPink.CompactCounts.Elliptic
import ZilberPink.TernaryHeight.Bounds

/-!
# Bounded logarithmic Weil height and optimal points

A bounded-height conjugate packet meets a fixed compact set in a positive
fraction of the absolute degree. The compact subpower estimate there forces
a degree bound if the conjugates retain optimality and have polynomially
bounded least Lie denominators.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates Precision RationalAdvance HorizontalDimension
noncomputable section

variable {B : ModelObj} {r : ℕ}

/-- In a fixed height range a linear bound in the absolute degree
suffices for the cost of the singleton equations. -/
private theorem chart_budget (H : ℝ) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ (x : B.X) (j : Fin B.n), B.M.rep x j ≠ 0 →
      coordinateHeights (B.M.chart j x) H →
      let d := c * (1 + projectiveDegree B x)
      Locus.ArithmeticCost (B.M.chart j x) d d ∧ point x ∈ B.M.chartBounded d := by
  obtain ⟨h, hh⟩ := exists_nat_ge (H / Real.log 2)
  have hH := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp hh
  let b := Module.finrank ℚ Gaussian.field
  refine ⟨b + h + 2, by omega, fun x j hj hx => ?_⟩
  have hv : coordinateHeights (B.M.chart j x) ((h : ℝ)*Real.log 2) :=
    fun i => ⟨(hx i).1, (hx i).2.mono hH⟩
  have ha := hv.arithmeticCost
  rw [← projectiveDegree_eq_chart x hj] at ha
  have hb : b * projectiveDegree B x + h + 1 ≤ (b + h + 2) * (1 + projectiveDegree B x) := by nlinarith
  exact ⟨ha.mono (by unfold b at hb ⊢; omega) (by omega), B.M.chartBounded_mono hb (B.M.point_chartBounded_of_cost hj ha)⟩

/-- Transport of optimality and polynomial control in the absolute degree
suffice for finiteness within any fixed range of affine chart heights. -/
theorem finite_chart_optimal (V : Variation B.M r) (Y : Subvariety B.X)
    (S : Finset ℂ)
    (ho : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) → ∀ {j : Fin B.n} {x y : B.X},
      B.M.rep x j ≠ 0 → B.M.rep y j ≠ 0 → B.M.chart j y = σ ∘ B.M.chart j x →
      point x ∈ optima V.data.e (inside (Y : Set B.X)) → point y ∈ optima V.data.e (inside (Y : Set B.X)))
    (H : ℝ) (A k : ℕ) (hc : ∀ x j, B.M.rep x j ≠ 0 → coordinateHeights (B.M.chart j x) H →
      point x ∈ optima V.data.e (inside (Y : Set B.X)) →
      lieDenominator V (point x) ≤ A * (1 + projectiveDegree B x)^k) :
    {x | point x ∈ optima V.data.e (inside (Y : Set B.X)) ∧
      ∃ j, B.M.rep x j ≠ 0 ∧ coordinateHeights (B.M.chart j x) H}.Finite := by
  obtain ⟨b, _, hb⟩ := chart_budget (B := B) H
  let P (x : B.X) := point x ∈ optima V.data.e (inside (Y : Set B.X)) ∧
    ∃ j, B.M.rep x j ≠ 0 ∧ coordinateHeights (B.M.chart j x) H
  let e := Cuts.cost ((r*r)*(r*r)) + 1
  have h₀ : B.M.LocalCount P (fun y => lieDenominator V (point y)) e := by
    intro m i
    obtain ⟨U, hU, C, h⟩ := local_optimal_count V Y m i
    exact ⟨U, hU, C, fun R hR E he => h R hR E (fun y hy =>
      ⟨(he y hy).1, (he y hy).2.1.1, (he y hy).2.2⟩)⟩
  have h₁ : B.M.LocalCount P (projectiveDegree B) e := by
    apply h₀.polynomial A k
    rintro x ⟨ho, j, hj, hh⟩
    exact_mod_cast hc x j hj hh ho
  obtain ⟨K, hK, δ, hδ, hpack⟩ := compact_packet_complex B S H
  obtain ⟨C, hC, hcount⟩ := h₁.subpower K hK (1/2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge ((C/δ)^2)
  have hi : Function.Injective (point : B.X → Subvariety B.X) := by
    intro x y he
    exact he.le (mem_singleton x)
  refine ((B.M.chartBounded_finite (b*(1+N))).preimage hi.injOn).subset ?_
  rintro x ⟨hx, j, hj, hh⟩
  have hpos : 0 < projectiveDegree B x := by
    rw [projectiveDegree_eq_chart x hj, coordinateDegree]
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (range (B.M.chart j x))) :=
      IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hh i).1.isIntegral)
    exact Module.finrank_pos
  let d : ℝ := projectiveDegree B x
  have hd : 1 ≤ d := Nat.one_le_cast.mpr hpos
  obtain ⟨E, hE, he⟩ := hpack x j hj hh
  obtain ⟨hf, hu⟩ := hcount d hd
  have hsub : (E : Set B.X) ⊆ {y | B.M.point y ∈ K ∧ P y ∧ (projectiveDegree B y : ℝ) ≤ d} := by
    intro y hy
    obtain ⟨hyK, hyj, σ, hσ, hxy⟩ := he y hy
    have hv : coordinateHeights (B.M.chart j y) H := hxy.symm ▸ hh.conjugate σ
    refine ⟨hyK, ⟨ho σ hσ hj hyj hxy hx, j, hyj, hv⟩, ?_⟩
    exact Nat.cast_le.mpr (projectiveDegree_of_conjugate_chart hj hyj hxy).le
  have hcard := ncard_le_ncard hsub hf
  rw [ncard_coe_finset] at hcard
  have hsq : δ * d ≤ C * Real.sqrt d := by
    rw [Real.sqrt_eq_rpow]
    exact hE.trans ((Nat.cast_le.mpr hcard).trans hu)
  have hroot : Real.sqrt d ≤ C / δ := by
    rw [le_div_iff₀ hδ]
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hd))
    rwa [mul_comm (Real.sqrt d) δ, mul_assoc, Real.mul_self_sqrt (zero_le_one.trans hd)]
  have hdeg : projectiveDegree B x ≤ N := Nat.cast_le.mp
    (((Real.sq_sqrt (zero_le_one.trans hd)).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2)).trans hN)
  exact B.M.chartBounded_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_left hdeg _)) (hb x j hj hh).2

/-- Finiteness at bounded logarithmic projective height follows from
transport of optimality and polynomial control of the Lie denominator. -/
theorem finite_optimal_bounded_height (V : Variation B.M r) (Y : Subvariety B.X)
    (hB : B.M.StableOverAlgebraics) (S : Finset ℂ)
    (ho : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) → ∀ {j : Fin B.n} {x y : B.X},
      B.M.rep x j ≠ 0 → B.M.rep y j ≠ 0 → B.M.chart j y = σ ∘ B.M.chart j x →
      point x ∈ optima V.data.e (inside (Y : Set B.X)) → point y ∈ optima V.data.e (inside (Y : Set B.X)))
    (A k : ℕ) (hc : ∀ x, Chow.DefinedOverAlgebraics B.M.chow {x} →
      lieDenominator V (point x) ≤ A * (2 + B.M.chartCost (point x))^k) (H : ℝ) :
    {x | point x ∈ optima V.data.e (inside (Y : Set B.X)) ∧ ProjectiveHeightAtMost B x H}.Finite := by
  obtain ⟨b, _, hb⟩ := chart_budget (B := B) H
  have hf := finite_chart_optimal V Y S ho H (A * (2+b)^k) k (by
    intro x j hj hx _
    have hu := (hb x j hj hx).2
    have hdef := hB.defined_of_chartBounded hu
    have hcost := (B.M.chartCost_le_iff hdef _).mpr hu
    rw [mul_assoc, ← mul_pow]
    refine (hc x hdef).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    nlinarith only [hcost, Nat.zero_le (projectiveDegree B x)])
  refine hf.subset ?_
  rintro x ⟨hx, hh⟩
  obtain ⟨j, hj⟩ := Segre.exists_nonzero (B.M.nonzero x)
  exact ⟨hx,j,hj,hh.coordinates j⟩

open Legendre.Factors

theorem elliptic_chart_optimal
    {s : ℕ} {W : Fin s → Variation B.M 2} (h : ∀ i, (W i).IsElliptic)
    (Y : Subvariety B.X) (H : ℝ) :
    {x | point x ∈ optima (ellipticSum h).V.data.e (inside (Y : Set B.X)) ∧
      ∃ j, B.M.rep x j ≠ 0 ∧ coordinateHeights (B.M.chart j x) H}.Finite := by
  obtain ⟨S, hS⟩ := EllipticField.elliptic_optimal_chart h Y.isClosed
  obtain ⟨p, hp⟩ := elliptic_denominator_cost h
  obtain ⟨b, hb, hc⟩ := chart_budget (B := B) H
  refine finite_chart_optimal (ellipticSum h).V Y S ?_ H (b^p) p ?_
  · intro σ hσ j x y hx hy he
    exact (hS σ hσ hx hy he).2.mpr
  intro x j hj hx _
  rw [← mul_pow]
  exact hp _ (by nlinarith) x j hj (B.M.algebraicPoint_of_chart hj (fun i => (hx i).1)) (hc x j hj hx).1

/-- In a fixed sum of elliptic variations, algebraic points optimal inside
a fixed irreducible input are finite at each logarithmic projective Weil
height cutoff. There is no degree cutoff. -/
theorem finite_elliptic_optimal_bounded_height
    {s : ℕ} {W : Fin s → Variation B.M 2} (h : ∀ i, (W i).IsElliptic)
    (Y : Subvariety B.X) (H : ℝ) :
    {x | point x ∈ optima (ellipticSum h).V.data.e (inside (Y : Set B.X)) ∧
      ProjectiveHeightAtMost B x H}.Finite := by
  refine (elliptic_chart_optimal h Y H).subset ?_
  rintro x ⟨hx,hh⟩
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (B.M.nonzero x)
  exact ⟨hx,j,hj,hh.coordinates j⟩

end
end ZilberPink.ConjugateCount

/-!
## Bounded-height optimal points with a ternary moving part

On a principal open the frozen ranks allow comparison over a finite
set of parameters. Algebraic frozen slots have polynomial denominator
bounds by the height comparison on powers. Finitely many slots suffice
even when the original variation has a fixed part.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates ModelObj WeightedVariation AffinePrincipal RationalAdvance
open TernaryHeight Fuchsian.SpinSquare.Dimension
open private fixes_field from ZilberPink.TernaryDescent.Fields
open private optima_image from ZilberPink.FilteredLie.Actions
noncomputable section

private theorem frozen_height {B : ModelObj} (hB : B.M.StableOverAlgebraics)
    {w : ℤ} {W : WeightedVariation B.M w} (h : B.HeightPowers W) {u : B.X}
    (hu : B.M.AlgebraicPoint u) : (W.V.frozenPair u).HasHeightComparison := by
  have hf : B.ArithmeticPullbacks W hB B (W.freeze u) :=
    ArithmeticPullbacks.of_pullback _ hB (fun σ _ => (hB.act_of_algebraicPoint σ hu).symm)
  have he : B.ArithmeticPullbacks W hB B (sum [W.freeze u, W]) :=
    ArithmeticPullbacks.sum (by
      intro U hU
      rcases List.mem_cons.mp hU with rfl | ht
      · exact hf
      rw [List.mem_singleton.mp ht]
      exact ArithmeticPullbacks.id hB W)
  change B.ArithmeticPullbacks W hB B ((W.freeze u).plus (sum [W])) at he
  rw [sum_singleton] at he
  exact he.heightComparison hB h

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {z : (obj p hp).X}

private theorem finite_frozen (hq : PrimeChart.ArithmeticProjection.Algebraic p)
    (hV : SpinProduct.FullTernary (A := obj p hp) V) (u : (obj p hp).X)
    (hh : (V.frozenPair u).HasHeightComparison) (Y : Subvariety (obj p hp).X) (H : ℝ) :
    {x | point x ∈ optima (V.frozenPair u).data.e (inside (Y : Set (obj p hp).X)) ∧
      ProjectiveHeightAtMost (obj p hp) x H}.Finite := by
  classical
  let B := obj p hp
  let hB := stable p hq hp
  let W := V.frozenPair u
  obtain ⟨R, hR⟩ := B.parameters_action
  obtain ⟨T, hT⟩ := B.parameters_closed Y.isClosed
  obtain ⟨L, hL⟩ := Descent.frozen_ranks hV
  let S := R ∪ T ∪ L ∪ Finset.univ.image (Descent.coord u)
  obtain ⟨k, hk⟩ := (heightComparison_iff (B := B) W hB).mp hh
  refine finite_optimal_bounded_height (B := B) W Y hB S ?_ 1 k ?_ H
  · intro σ hσ j x y hx hy he ho
    obtain ⟨s, hs⟩ := hR σ (fun c hc => hσ c (by simp [S, hc]))
    have ht := hT σ (fun c hc => hσ c (by simp [S, hc])) s hs
    have hu : σ ∘ Descent.coord u = Descent.coord u :=
      funext fun i => hσ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    let K := IntermediateField.adjoin ℚ (↑L : Set ℂ)
    have hfix : ∀ c ∈ K, σ c = c := fixes_field σ (fun c hc =>
      hσ c (Finset.mem_union_left _ (Finset.mem_union_right _ hc)))
    have hr (v : B.X) : W.pointOrbitRank (s v) = W.pointOrbitRank v :=
      (hL K (IntermediateField.subset_adjoin ℚ _) σ hfix v (s v) u u (hs.affine v) hu).symm
    have hm : subvarietyAction s '' optima W.data.e (inside (Y : Set B.X)) =
        optima W.data.e (inside (Y : Set B.X)) := by
      rw [optima_image s _ (fun Z => congrArg₂ (· - ·) (W.domain_action_eq s hr Z)
        (sdim_subvarietyAction s Z)), ht]
    have hp' : subvarietyAction s (point x) = point y :=
      SetLike.coe_injective ((image_singleton : s '' {x} = {s x}).trans (congrArg singleton (hs.eq_of_chart hx hy he)))
    exact hm.subset ⟨point x, ho, hp'⟩
  intro x hx
  simpa only [one_mul] using hk (point x) hx

/-- The original variation may have fixed factors. The assumptions on
ternary ideals and on the monodromy concern only its moving part. -/
theorem finite_ternary_optimal_bounded_height (hq : PrimeChart.ArithmeticProjection.Algebraic p)
    (D : V.MonodromySplit (obj p hp).smooth z) (h : TernaryIdeals (A := obj p hp) D)
    (hg : NullIdeals (A := obj p hp) D ∨ D.moving.variation.UnipotentGenerators z ∨
      NeatLevel (D.moving.variation.monodromyGroup z))
    (Y : Subvariety (obj p hp).X) (H : ℝ) :
    {x | point x ∈ optima V.data.e (inside (Y : Set (obj p hp).X)) ∧
      ProjectiveHeightAtMost (obj p hp) x H}.Finite := by
  let B := obj p hp
  let hB := stable p hq hp
  have hh : B.HeightPowers D.moving.weighted :=
    hg.elim (moving_split_height_powers (A := B) hB D h) (moving_height_powers hq D h)
  obtain ⟨C, hC, hc⟩ := D.frozen_increments_on (A := B) {x | B.M.AlgebraicPoint x}
  have hf (u) (hu : u ∈ C) := finite_frozen hq (SpinProduct.full_moving h) u
    (frozen_height hB hh (hC hu)) Y H
  refine (C.finite_toSet.biUnion hf).subset ?_
  rintro x ⟨hx, hH⟩
  obtain ⟨j, hj⟩ := Segre.exists_nonzero (B.M.nonzero x)
  obtain ⟨u, hu, he⟩ := hc x (B.M.algebraicPoint_of_chart hj (fun i => (hH.coordinates j i).1))
  refine mem_iUnion₂.mpr ⟨u, hu, ⟨hx.1, ?_⟩, hH⟩
  intro Z hZ hlt
  have h₁ := hx.2 Z hZ hlt
  have h₂ := he (point x) Z rfl hlt.le
  simp only [Variation.source_defect_sdim] at h₁ ⊢
  omega

end
end ZilberPink.ConjugateCount

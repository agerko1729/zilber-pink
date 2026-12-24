import ZilberPink.GlobalCounts.Theorem
import ZilberPink.GlobalCounts.Galois
import ZilberPink.CompactCounts.Invariants
import ZilberPink.AndreOort.Conjugates

/-! # Global counting and conjugates of algebraic coordinates -/

namespace ZilberPink.ConjugateCount
open Set Coordinates Precision RationalAdvance HorizontalDimension RankSections
noncomputable section

/-- An algebraic observable suffices. Conjugates fixing finitely many complex
parameters must lift to the set, but the observable need not be injective. -/
theorem finite_of_degree_bound {X : Type} {n : ℕ} {P : Set X} {D : X → ℕ}
    (hP : SubpowerCount P D) (u : X → Vec n) (S : Finset ℂ)
    (hu : ∀ x ∈ P, ∀ i, IsAlgebraic ℚ (u x i))
    (hs : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) → ∀ x ∈ P, ∃ y ∈ P, u y = σ ∘ u x)
    (A k : ℕ) (hD : ∀ x ∈ P, D x ≤ A * coordinateDegree (u x)^k) : P.Finite := by
  obtain ⟨δ,hδ,he⟩ := bounded_tuples S
  obtain ⟨N,hN⟩ := hP.bound_packets A k δ⁻¹
  obtain ⟨_,_,hc⟩ := hP 1 zero_lt_one
  let L (d : ℕ) := {x ∈ P | D x ≤ A * (1+d)^k}
  have hf (d : ℕ) : (L d).Finite := by
    refine (hc (max 1 (A*(1+d)^k:ℕ)) (le_max_left ..)).1.subset ?_
    exact fun _ hx => ⟨hx.1,(Nat.cast_le.mpr hx.2).trans (le_max_right ..)⟩
  apply (hf N).subset
  intro x hx
  obtain ⟨H,hh⟩ := exists_coordinateHeights (hu x hx)
  let d := coordinateDegree (u x)
  obtain ⟨E,hE,ht⟩ := he hh
  have hsub : (E : Set (Vec n)) ⊆ u '' L d := by
    intro z hz
    obtain ⟨_,σ,hσ,rfl⟩ := ht z hz
    obtain ⟨y,hy,hy'⟩ := hs σ hσ x hx
    refine ⟨y,⟨hy,(hD y hy).trans ?_⟩,hy'⟩
    rw [hy',coordinateDegree_conjugate]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left d 1) k)
  have hcard := (ncard_le_ncard hsub ((hf d).image _)).trans (ncard_image_le (hf d))
  rw [ncard_coe_finset,Set.ncard_eq_toFinset_card _ (hf d)] at hcard
  have hd : (d : ℝ) ≤ δ⁻¹ * (hf d).toFinset.card := by
    rw [inv_mul_eq_div,le_div_iff₀ hδ,mul_comm]
    exact hE.trans (Nat.cast_le.mpr hcard)
  have hn := hN d (hf d).toFinset hd (fun _ h => (hf d).mem_toFinset.mp h)
  exact ⟨hx,(hD x hx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hn.trans (Nat.le_add_left N 1)) k))⟩

variable {B : ModelObj} {r : ℕ}

private theorem polynomial_chart_cost (a : ℝ) (k : ℕ) :
    ∃ c : ℕ, ∀ (x : B.X) (j : Fin B.n), B.M.rep x j ≠ 0 →
      coordinateHeights (B.M.chart j x) (a * (projectiveDegree B x:ℝ)^k) →
      let b := c * projectiveDegree B x^(k+1)
      2 ≤ b ∧ Locus.ArithmeticCost (B.M.chart j x) b b ∧ point x ∈ B.M.chartBounded b := by
  obtain ⟨h,hh⟩ := exists_nat_ge (a / Real.log 2)
  have ha := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hh
  let g := Module.finrank ℚ Gaussian.field
  refine ⟨g+h+2,fun x j hj hx => ?_⟩
  let d := projectiveDegree B x
  have hpos : 0 < d := by rw [show d = _ from projectiveDegree_eq_chart x hj]; exact hx.degree_pos
  have hmul : a*(d:ℝ)^k ≤ (h*d^k:ℕ) * Real.log 2 := by
    rw [Nat.cast_mul,Nat.cast_pow,mul_right_comm]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hv : coordinateHeights (B.M.chart j x) ((h*d^k:ℕ)*Real.log 2) :=
    fun i => ⟨(hx i).1,(hx i).2.mono hmul⟩
  have hc := hv.arithmeticCost
  rw [← projectiveDegree_eq_chart x hj] at hc
  have h₁ : g*d ≤ g*d^(k+1) := Nat.mul_le_mul_left g (Nat.le_self_pow (Nat.succ_ne_zero k) d)
  have h₂ : h*d^k ≤ h*d^(k+1) := Nat.mul_le_mul_left h (Nat.pow_le_pow_right hpos (Nat.le_succ k))
  have h₃ : 1 ≤ d^(k+1) := one_le_pow₀ hpos
  have hb : g*d + h*d^k + 2 ≤ (g+h+2)*d^(k+1) := by rw [add_mul,add_mul]; omega
  have h₄ : 2 ≤ (g+h+2)*d^(k+1) := by omega
  have h₅ : g*d ≤ (g+h+2)*d^(k+1) := by omega
  have h₆ : h*d^k ≤ (g+h+2)*d^(k+1) := by omega
  have h₇ : g*d+h*d^k+1 ≤ (g+h+2)*d^(k+1) := by omega
  exact ⟨h₄,hc.mono h₅ h₆, B.M.chartBounded_mono h₇ (B.M.point_chartBounded_of_cost hj hc)⟩

/-- Optimal points of polynomial projective height are finite if optimality is
preserved by conjugation and chart cost controls the full Lie denominator. -/
theorem finite_optimal_polynomial_height (V : Variation B.M r) (Y : Subvariety B.X)
    (S : Finset ℂ)
    (ho : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) → ∀ {j : Fin B.n} {x y : B.X},
      B.M.rep x j ≠ 0 → B.M.rep y j ≠ 0 → B.M.chart j y = σ ∘ B.M.chart j x →
      x ∈ optimalPoints V Y → y ∈ optimalPoints V Y)
    (p : ℕ) (hp : ∀ b : ℕ, 2 ≤ b → ∀ (x : B.X) (j : Fin B.n), B.M.rep x j ≠ 0 →
      B.M.AlgebraicPoint x → Locus.ArithmeticCost (B.M.chart j x) b b → point x ∈ B.M.chartBounded b →
      lieDenominator V (point x) ≤ b^p) (a : ℝ) (k : ℕ) :
    {x ∈ optimalPoints V Y | ProjectiveHeightAtMost B x (a * (projectiveDegree B x:ℝ)^k)}.Finite := by
  classical
  obtain ⟨T,hT⟩ := B.parameters_action
  obtain ⟨c,hc⟩ := polynomial_chart_cost (B := B) a k
  let P (j : Fin B.n) := {x ∈ optimalPoints V Y | B.M.rep x j ≠ 0 ∧
    ProjectiveHeightAtMost B x (a * (projectiveDegree B x:ℝ)^k)}
  have hf (j : Fin B.n) : (P j).Finite := by
    have hn : P j ⊆ optimalPoints V Y := fun _ h => h.1
    refine finite_of_degree_bound ((subpower_points V Y).mono hn) (B.M.chart j) (S ∪ T)
      (fun x hx i => (hx.2.2.coordinates j i).1) ?_ (c^p) ((k+1)*p) ?_
    · intro σ hσ x hx
      obtain ⟨s,hs⟩ := hT σ (fun i hi => hσ i (Finset.mem_union_right _ hi))
      obtain ⟨u,hu,he⟩ := hs.rep x
      have hv : B.M.rep (s x) j ≠ 0 := by rw [he]; exact mul_ne_zero hu ((map_ne_zero σ).mpr hx.2.1)
      have hz := (hs.chart j x).symm
      refine ⟨s x,⟨ho σ (fun i hi => hσ i (Finset.mem_union_left _ hi)) hx.2.1 hv hz hx.1,hv,?_⟩,hz⟩
      rw [projectiveDegree_of_conjugate_chart hx.2.1 hv hz]
      exact hx.2.2.conjugate_chart hx.2.1 hv hz
    rintro x ⟨_,hj,hh⟩
    obtain ⟨hb,hcost,he⟩ := hc x j hj (hh.coordinates j)
    rw [← projectiveDegree_eq_chart x hj,pow_mul,← mul_pow]
    exact hp _ hb x j hj (B.M.algebraicPoint_of_chart hj (fun i => (hh.coordinates j i).1)) hcost he
  refine (finite_iUnion hf).subset ?_
  rintro x ⟨hx,hh⟩
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (B.M.nonzero x)
  exact mem_iUnion.mpr ⟨j,hx,hj,hh⟩

open private ProjectiveModel.RegularInCharts.finite_on_components from ZilberPink.CompactCounts.Invariants

/-- Neither the base nor the input has to descend to a number field. -/
theorem finite_elliptic_optimal_polynomial_height {s : ℕ} {W : Fin s → Variation B.M 2}
    (h : ∀ i, (W i).IsElliptic) {D : Set B.X} (hD : IsClosed D) (a : ℝ) (k : ℕ) :
    {x | point x ∈ optima (Legendre.Factors.ellipticSum h).V.data.e (inside D) ∧
      ProjectiveHeightAtMost B x (a * (projectiveDegree B x:ℝ)^k)}.Finite := by
  obtain ⟨p,hp⟩ := elliptic_denominator_cost h
  let V := (Legendre.Factors.ellipticSum h).V
  let E := {x | ProjectiveHeightAtMost B x (a * (projectiveDegree B x:ℝ)^k)}
  have hf (Y : Subvariety B.X) : {x ∈ E | x ∈ optimalPoints V Y}.Finite := by
    obtain ⟨S,hS⟩ := EllipticField.elliptic_optimal_chart h Y.isClosed
    have hu := finite_optimal_polynomial_height V Y S
      (fun σ hσ _ _ _ hx hy he => (hS σ hσ hx hy he).2.mpr) p
      (fun b hb x j hj hx he _ => hp b hb x j hj hx he) a k
    exact hu.subset fun _ h => ⟨h.2,h.1⟩
  exact (ProjectiveModel.RegularInCharts.finite_on_components (e := V.data.e) (E := E)
    hD (fun Y _ => hf Y)).subset fun _ ht => ⟨ht.2,ht.1⟩

end
end ZilberPink.ConjugateCount

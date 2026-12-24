import ZilberPink.CompactCounts.Embeddings
import ZilberPink.Elliptic.Consequences
import ZilberPink.EllipticFieldCharts
import ZilberPink.EllipticModularSystems
import ZilberPink.PointBounds.Elliptic
import ZilberPink.TernaryDescent.Fields

/-!
# Conjugation of optimal points for a sum of elliptic variations

Finitely many complex coefficients determine the base, the closed input
and the graphs of the modular invariants. Fixing those coefficients
preserves the elliptic classes that compute the pointwise orbit rank.
Taking the greatest pointwise rank on each subvariety then preserves
the defect used to test optimality.
-/

namespace ZilberPink.Coordinates

open Set Function Legendre.Factors
noncomputable section

variable {B : ModelObj}

theorem ModelObj.FieldAction.eq_of_chart {σ : ℂ ≃+* ℂ} {s : B.X ≃ₜ B.X}
    (hs : B.FieldAction σ s) {j : Fin B.n} {x y : B.X}
    (hx : B.M.rep x j ≠ 0) (hy : B.M.rep y j ≠ 0)
    (he : B.M.chart j y = σ ∘ B.M.chart j x) : s x = y := by
  obtain ⟨c, hc, hr⟩ := hs.rep x
  refine B.M.eq_of_chart_eq ?_ hy ((hs.chart j x).symm.trans he.symm)
  rw [hr]
  exact mul_ne_zero hc (by simpa using hx)

namespace EllipticField

open private parameters_mem from ZilberPink.TernaryDescent.Fields
open private optima_image from ZilberPink.FilteredLie.Actions

private theorem graph_parameters {f : B.X → ℂ} (hf : IsClosed (B.M.scalarGraph f)) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) →
      ∀ s, B.FieldAction σ s → ∀ x, f (s x) = σ (f x) := by
  let L := AffineLine.model ∅
  let u (x : B.X) (w : ℂ) : B.M.Product L := ⟨x, AffineLine.of w (by simp)⟩
  obtain ⟨S, hS⟩ := parameters_mem (B.M.segre L) hf
  refine ⟨S, fun σ hσ s hs x => ?_⟩
  obtain ⟨c, hc, he⟩ := hs.rep x
  have hp : (B.M.segre L).rep (u (s x) (σ (f x))) =
      c • (σ ∘ (B.M.segre L).rep (u x (f x))) := by
    refine Segre.ext fun i j => ?_
    simp only [Pi.smul_apply, smul_eq_mul, comp_apply, ProjectiveModel.segre_rep_index, u, he,
      map_mul]
    change (c * σ (B.M.rep x i)) * ![1, σ (f x)] j = c * (σ (B.M.rep x i) * σ (![1, f x] j))
    fin_cases j <;> simp [mul_assoc]
  exact (hS σ hσ _ _ _ hc hp).mpr rfl

variable {k : ℕ} {W : Fin k → Variation B.M 2} (h : ∀ i, (W i).IsElliptic) {D : Set B.X}

/-- The same finite set of coefficients works at every point, including
when the closed input has transcendental coefficients. -/
theorem elliptic_optimal_action (hD : IsClosed D) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) →
      ∃ s : B.X ≃ₜ B.X, B.FieldAction σ s ∧ ∀ x,
        (ellipticSum h).V.pointOrbitRank (s x) = (ellipticSum h).V.pointOrbitRank x ∧
        (point (s x) ∈ optima (ellipticSum h).V.data.e (inside D) ↔
          point x ∈ optima (ellipticSum h).V.data.e (inside D)) := by
  classical
  obtain ⟨U, hU⟩ := ellipticSum_presentation h B.smooth
  choose S hS using fun i => graph_parameters ((U i).isClosed_jValue_graph B.smooth)
  obtain ⟨R, hR⟩ := B.parameters_action
  obtain ⟨T, hT⟩ := B.parameters_closed hD
  refine ⟨R ∪ T ∪ Finset.univ.biUnion S, fun σ hσ => ?_⟩
  have hRT : ∀ c ∈ R ∪ T, σ c = c := fun c hc => hσ c (Finset.mem_union_left _ hc)
  obtain ⟨s, hs⟩ := hR σ (fun c hc => hRT c (Finset.mem_union_left _ hc))
  have hd := hT σ (fun c hc => hRT c (Finset.mem_union_right _ hc)) s hs
  let V := (ellipticSum h).V
  have hr (x : B.X) : V.pointOrbitRank (s x) = V.pointOrbitRank x := by
    have hh (i) : (U i).jValue (s x) = σ ((U i).jValue x) :=
      hS i σ (fun c hc => hσ c (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩))) s hs x
    rw [hU (s x), hU x, classes_conjugate σ (fun i => (U i).pos x x ((U i).covers x))
      (fun i => (U i).pos (s x) (s x) ((U i).covers (s x))) hh]
  have hm : subvarietyAction s '' optima V.data.e (inside D) = optima V.data.e (inside D) := by
    rw [optima_image s D (fun Y => congrArg₂ (· - ·) (V.domain_action_eq s hr Y)
      (sdim_subvarietyAction s Y)), hd]
  refine ⟨s, hs, fun x => ⟨hr x, ?_⟩⟩
  have hp : subvarietyAction s (point x) = point (s x) :=
    SetLike.coe_injective (show s '' {x} = {s x} from image_singleton)
  rw [← hp]
  nth_rw 1 [← hm]
  exact (subvarietyAction s).injective.mem_set_image

/-- Conjugacy can be checked in any common nonvanishing projective chart. -/
theorem elliptic_optimal_chart (hD : IsClosed D) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) →
      ∀ {j : Fin B.n} {x y : B.X}, B.M.rep x j ≠ 0 → B.M.rep y j ≠ 0 →
        B.M.chart j y = σ ∘ B.M.chart j x →
        (ellipticSum h).V.pointOrbitRank y = (ellipticSum h).V.pointOrbitRank x ∧
        (point y ∈ optima (ellipticSum h).V.data.e (inside D) ↔
          point x ∈ optima (ellipticSum h).V.data.e (inside D)) := by
  obtain ⟨S, hS⟩ := elliptic_optimal_action h hD
  refine ⟨S, fun σ hσ j x y hx hy he => ?_⟩
  obtain ⟨s, hs, hr⟩ := hS σ hσ
  rw [← hs.eq_of_chart hx hy he]
  exact hr x

/-- On a model stable over the algebraic numbers the action agrees
with the canonical action of automorphisms over that field. -/
theorem elliptic_optimal_act (hB : B.M.StableOverAlgebraics) (hD : IsClosed D) :
    ∃ S : Finset ℂ, ∀ σ : ArithmeticAut, (∀ c ∈ S, σ c = c) → ∀ x,
      (ellipticSum h).V.pointOrbitRank (hB.act σ x) = (ellipticSum h).V.pointOrbitRank x ∧
      (point (hB.act σ x) ∈ optima (ellipticSum h).V.data.e (inside D) ↔
        point x ∈ optima (ellipticSum h).V.data.e (inside D)) := by
  obtain ⟨S, hS⟩ := elliptic_optimal_action h hD
  refine ⟨S, fun σ hσ x => ?_⟩
  obtain ⟨s, hs, hr⟩ := hS σ.toRingEquiv hσ
  obtain ⟨c, hc, he⟩ := hs.rep x
  rw [hB.act_eq_of_rep σ x (s x) hc he]
  exact hr x

end EllipticField
end
end ZilberPink.Coordinates

/-!
## Elliptic denominator bounds on a complex base

Algebraic chart coordinates suffice, even when the base and the modular
invariants have transcendental coefficients. Algebraic invariant values
have bounded cost. A match with a transcendental invariant has bounded
index by bounded-degree equations for the arithmetic orbit of the pair.
-/

namespace ZilberPink.ConjugateCount
open Set Coordinates Precision RationalAdvance Legendre CM IsogenyHeight Factors
noncomputable section

variable {B : ModelObj} {s : ℕ}

private theorem invariant_cost (U : Fin s → UpperCharts B.M) :
    ∃ k : ℕ, ∀ (b : ℕ), 2 ≤ b → ∀ (x : B.X) (j : Fin B.n), B.M.rep x j ≠ 0 →
      Locus.ArithmeticCost (B.M.chart j x) b b → ∀ i, IsAlgebraic ℚ ((U i).jValue x) →
      Cost ((U i).jValue x) (b^k) := by
  choose c hc using fun ij : Fin s × Fin B.n =>
    (ProjectiveModel.scalarEquations_of_isClosed ((U ij.1).isClosed_jValue_graph B.smooth)).algebraic_value_cost ij.2
  obtain ⟨K, hK⟩ := Finite.exists_le c
  refine ⟨K+2, fun b hb x j hj hx i hi => ?_⟩
  have h : c (i,j) * (1+b) ≤ b^(K+2) := by
    rw [pow_add]
    exact Nat.mul_le_mul (((hK _).trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hb K)) (by nlinarith)
  exact (hc (i,j) hj hx hi).mono ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans h) h

private theorem point_control (U : Fin s → UpperCharts B.M) :
    ∃ k : ℕ, 0 < k ∧ ∀ (b : ℕ), 2 ≤ b → ∀ (x : B.X) (j : Fin B.n), B.M.rep x j ≠ 0 →
      B.M.AlgebraicPoint x → Locus.ArithmeticCost (B.M.chart j x) b b →
      Control (fun i => (U i).value x x) (b^k) := by
  obtain ⟨a, ha⟩ := invariant_cost U
  obtain ⟨C, _, hC⟩ := discriminant_of_invariant_cost
  obtain ⟨d, hd⟩ := CM.absorb_constant C ((a+1)*4)
  obtain ⟨k, hk⟩ := determinantBound.match_of_invariants
  choose c hc using fun ij : Fin s × Fin s => trans_match_at_algebraic
    ((U ij.1).isClosed_jValue_graph B.smooth) ((U ij.2).isClosed_jValue_graph B.smooth)
  obtain ⟨t, ht⟩ := Finite.exists_le c
  let e := (a+1)*k+d+t+1
  refine ⟨e, by unfold e; omega, fun b hb x j hj hx hcost => ?_⟩
  have hb' : 2 ≤ b^(a+1) := hb.trans (Nat.le_self_pow (Nat.succ_ne_zero a) _)
  have hv i (hi : IsAlgebraic ℚ ((U i).jValue x)) : Cost ((U i).jValue x) (b^(a+1)) :=
    Cost.mono (ha b hb x j hj hcost i hi) (Nat.pow_le_pow_right (by omega) (Nat.le_succ a))
  have hp i := (U i).pos x x ((U i).covers x)
  refine ⟨fun i hi => ?_,fun i l hi hr => ?_⟩
  · obtain ⟨m,_,hm⟩ := exists_primitivePoints (hp i) hi
    have hl : m ≤ b^d := by
      apply hd hb
      simpa only [Nat.cast_pow,pow_mul] using
        hC hm (by omega : 1 ≤ b^(a+1)) (hv i (quadratic_j_algebraic (hp i) hi))
    exact ⟨m, hl.trans (Nat.pow_le_pow_right (by omega) (by unfold e; omega)), primitivePoints_subset _ hm⟩
  by_cases h : IsAlgebraic ℚ ((U i).jValue x) ∧ IsAlgebraic ℚ ((U l).jValue x)
  · have hu := hk hb' (hp i) (hp l) hi (hv i h.1) (hv l h.2) hr
    rw [← pow_mul] at hu
    exact hu.mono (Nat.pow_le_pow_right (by omega) (by unfold e; omega))
  have hu := hc (i,l) x hx (not_and_or.mp h) (hp i) (hp l) rfl rfl hr
  exact hu.mono (((ht _).trans (by unfold e; omega : t ≤ e)).trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb e)))

/-- Polynomial comparison at every point with bounded arithmetic cost
in some chart. The model itself need not descend. -/
theorem elliptic_denominator_cost {W : Fin s → Variation B.M 2} (h : ∀ i, (W i).IsElliptic) :
    ∃ p : ℕ, ∀ (b : ℕ), 2 ≤ b → ∀ (x : B.X) (j : Fin B.n), B.M.rep x j ≠ 0 →
      B.M.AlgebraicPoint x → Locus.ArithmeticCost (B.M.chart j x) b b →
      lieDenominator (ellipticSum h).V (point x) ≤ b^p := by
  let V := (ellipticSum h).V
  let r := (ellipticSum h).r
  obtain ⟨Q,U,hU⟩ := sum_marked_blocks h B.smooth
  obtain ⟨k,hk,hc⟩ := point_control U
  obtain ⟨N,hN⟩ := bases_of_control (M := B.M) r
  obtain ⟨d,hd⟩ := height_of_bases V Q N
  obtain ⟨A,hA⟩ := lieDenominator_le_intrinsicHeight V
  refine ⟨A+k*d*(9*(r*r)),fun b hb x j hj hx ht => ?_⟩
  have hu : 2 ≤ b^k := hb.trans (Nat.le_self_pow hk.ne' _)
  have hm : V.dimPointLie x = V.data.g (point x) := by
    obtain ⟨z,hz,he⟩ := (V.group_isGreatest (point x)).1
    exact (show z = x from hz) ▸ he
  have hg := hd (mem_singleton x) hm hu
    (hN (ellipticSum h).weight (hU x) hu (hc b hb x j hj hx ht))
  rw [pow_add, pow_mul, pow_mul b k d]
  exact (hA (point x)).trans (Nat.mul_le_mul
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb A)) (Nat.pow_le_pow_left hg _))

end
end ZilberPink.ConjugateCount

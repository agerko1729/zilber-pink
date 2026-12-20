import ZilberPink.LogDegreeOrder
import ZilberPink.LogDegreeGap

/-!
# Uniform degrees for a split logarithmic connection

A gap of more than the number of finite poles forces the
corresponding terms of the connection and all residues to
vanish. On each resulting invariant coordinate space the
sum of the splitting degrees is the sum of the residue traces.
-/

namespace ZilberPink.Coordinates.LogDegree

open Filter Fuchsian
open scoped Topology
noncomputable section

variable {r : ℕ}

structure Presentation (P : Finset ℂ) (A : ℂ → Mat r) (d : Fin r → ℤ) where
  R : ℂ → Mat r
  L : Mat r
  simple : ∀ i j, Simple P (fun t => A t i j) (fun t => R t i j)
  strip : ∀ p ∈ P, Strip (R p)
  infinite : Strip L
  b : ℂ → Mat r
  analytic : ∀ i j, AnalyticAt ℂ (fun t => b t i j) 0
  initial : b 0 = Matrix.diagonal (fun i => (d i:ℂ)) - L
  leading : ∀ i j, Leading (fun t => A t i j) (1 + d j - d i) (fun t => b t i j)

namespace Presentation
variable {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} (D : Presentation P A d)

theorem diagonal (j : Fin r) : (d j:ℂ) = D.L j j + ∑ p ∈ P, D.R p j j := by
  have hj := D.leading j j
  rw [add_sub_cancel_right] at hj
  have he := (D.simple j j).residue_sum hj (D.analytic j j)
  change D.b 0 j j = _ at he
  rw [D.initial,Matrix.sub_apply,Matrix.diagonal_apply_eq] at he
  exact sub_eq_iff_eq_add'.mp he

theorem vanish {i j : Fin r} (hne : i ≠ j) (h : d i + P.card ≤ d j) :
    (∀ t ∉ P, A t i j = 0) ∧ (∀ p ∈ P, D.R p i j = 0) ∧ D.L i j = 0 := by
  obtain ⟨hA,hR,he⟩ := (D.simple i j).vanish (D.leading i j) (D.analytic i j) (by omega)
  change D.b 0 i j = 0 at he
  rw [D.initial,Matrix.sub_apply,Matrix.diagonal_apply_ne _ hne,zero_sub,neg_eq_zero] at he
  exact ⟨hA,hR,he⟩

include D in
theorem gap {S : Finset (Fin r)} (h : Gap d P.card S) :
    |∑ j ∈ S, d j| ≤ (r:ℤ) * (P.card+1) := by
  have hv (i) (hi : i ∉ S) (j) (hj : j ∈ S) := D.vanish (show i ≠ j from fun he => hi (he.symm ▸ hj))
    (h i hi j hj)
  have hL := D.infinite.partial_trace S (fun i hi j hj => (hv i hi j hj).2.2)
  have hR (p) (hp : p ∈ P) := (D.strip p hp).partial_trace S (fun i hi j hj => (hv i hi j hj).2.1 p hp)
  have he : ((∑ j ∈ S, d j : ℤ):ℂ) = (∑ j ∈ S, D.L j j) + (∑ p ∈ P, ∑ j ∈ S, D.R p j j) := by
    simp only [Int.cast_sum,D.diagonal,Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  have ht : |((∑ j ∈ S, d j : ℤ):ℝ)| ≤ (r:ℝ) * (P.card+1) := by
    rw [← Complex.intCast_re,he,Complex.add_re]
    refine (abs_add_le ..).trans ?_
    have hr : |(∑ p ∈ P, ∑ j ∈ S, D.R p j j).re| ≤ (P.card:ℝ)*r := by
      rw [Complex.re_sum]
      exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum hR).trans_eq (by simp))
    linarith
  exact_mod_cast ht

include D in
theorem bound (j : Fin r) : |d j| ≤ (r:ℤ)*(3*P.card+2) := by
  have hh := bound_of_gaps (a := d) (m := P.card) (C := (r:ℤ)*(P.card+1)) (by positivity)
    (by positivity) (fun S hs => D.gap hs) j
  exact hh.trans_eq (by ring)

include D in
theorem numerator : ∃ B : Matrix (Fin r) (Fin r) (Polynomial ℂ),
    (∀ i j, (B i j).natDegree ≤ P.card + 2*r*(3*P.card+2)) ∧
    ∀ t ∉ P, B.map (Polynomial.evalRingHom t) = poles P t • A t := by
  choose B he hn using fun i j => (D.simple i j).numerator (D.leading i j) (D.analytic i j)
  refine ⟨B,fun i j => ?_,fun t ht => Matrix.ext fun i j => he i j t ht⟩
  by_cases hz : B i j = 0
  · simp [hz]
  have h := hn i j hz
  have hi := (abs_le.mp (D.bound i)).2
  have hj := (abs_le.mp (D.bound j)).1
  have hh : ((B i j).natDegree:ℤ) ≤ (P.card:ℤ) + 2*r*(3*P.card+2) := by linarith
  exact_mod_cast hh

end Presentation
end
end ZilberPink.Coordinates.LogDegree

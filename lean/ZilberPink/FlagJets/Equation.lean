import ZilberPink.FlagJets.Rational
import ZilberPink.PlaneBracketBounded

/-!
# Normalized flag coordinates of a bounded rational equation

The degree bound includes the common denominator. Its roots, the
coefficients and the invertible initial value are all free to vary.
-/

namespace ZilberPink.Coordinates.FlagJets
open Matrix Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {Y I : Type} {L : I → Y → ℂ → ℂ} {r d : ℕ}

private def Entries (L : I → Y → ℂ → ℂ) (T : Y → ℂ → Mat r) : Prop :=
  ∀ i j, Regular L (fun y t => T y t i j)

variable {T U : Y → ℂ → Mat r}

private theorem Entries.mul (h : Entries L T) (k : Entries L U) :
    Entries L (fun y t => T y t * U y t) :=
  fun i j => Regular.sum fun l => (h i l).mul (k l j)

private theorem Entries.inv (h : Entries L T) (hd : ∀ y, (T y 0).det ≠ 0) :
    Entries L (fun y t => (T y t)⁻¹) := by
  let X : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) ℚ) := fun i j => MvPolynomial.X (i, j)
  let e := fun y t => (MvPolynomial.aeval (R := ℚ) (fun i : Fin r × Fin r => T y t i.1 i.2)).toRingHom
  have he y t : (e y t).mapMatrix X = T y t := by ext i j; exact MvPolynomial.aeval_X _ _
  have hp (p : MvPolynomial (Fin r × Fin r) ℚ) : Regular L (fun y t => e y t p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa [e] using Regular.const (L := L) c
    | add p q ih ik => simpa only [map_add] using ih.add ik
    | mul_X p i ih => simpa [e] using ih.mul (h i.1 i.2)
  have hf y t : e y t X.det = (T y t).det := by rw [RingHom.map_det, he]
  have hg y t : (e y t).mapMatrix X.adjugate = (T y t).adjugate := by rw [RingHom.map_adjugate, he]
  have hh : Regular L (fun y t => (T y t).det) := by simpa only [hf] using hp X.det
  intro i j
  have hj : Regular L (fun y t => (T y t).adjugate i j) := by
    simp_rw [← hg]
    exact hp _
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using (hh.inv hd).mul hj

private theorem Entries.slice (h : Entries L T) (h₀ : ∀ y, T y 0 = 1) (a : Fin r → ℤ) :
    Entries L (fun y t => LowerGauge.sliceCoordinates a 1 (T y t)) := by
  simp only [LowerGauge.sliceCoordinates, inv_one, one_mul]
  apply Entries.inv _ (by simp [h₀])
  intro i j
  let G : Y → ℂ → Mat r := fun y t k l => if a i < a l then T y t k l else (1 : Mat r) k l
  have hb y : G y 0 = 1 := by ext; simp [G, h₀]
  have hg : Entries L G := by
    intro k l
    by_cases ha : a i < a l
    · simpa [G, ha] using h k l
    by_cases he : k = l
    · simpa [G, ha, he] using Regular.const (L := L) 1
    · simpa [G, ha, he] using Regular.const (L := L) 0
  exact hg.inv (by simp [hb]) i j

open PlaneFlag

/-- A left matrix equation with bounded polynomial numerators and
a common polynomial denominator regular at zero. -/
structure Equation (r d : ℕ) where
  q : Polynomial ℂ
  p : PolMat r
  q_degree : q.natDegree ≤ d
  p_degree : DegreeLE p d
  ordinary : q.eval 0 ≠ 0
  F : ℂ → Mat r
  basis : (F 0).det ≠ 0
  analytic : AnalyticAt ℂ F 0
  ode : ∀ᶠ t in 𝓝 0, HasDerivAt F ((q.eval t)⁻¹ • (evaluate p t * F t)) t

namespace Equation
variable (A : Equation r d)

def chart (a : Fin r → ℤ) (t : ℂ) := LowerGauge.sliceCoordinates a 1 ((A.F t)⁻¹ * A.F 0)

private abbrev Pair (r : ℕ) := Fin r × Fin r
private abbrev Index (r d : ℕ) := Unit ⊕ Pair r ⊕ Pair r ⊕ (Option (Pair r) × Fin (d+1))

private def pol (i : Option (Pair r)) : Polynomial ℂ := i.elim A.q (fun j => A.p j.1 j.2)
private def state : Index r d → Equation r d → ℂ → ℂ
  | .inl _ => fun _ t => t
  | .inr (.inl i) => fun u t => u.F t i.1 i.2
  | .inr (.inr (.inl i)) => fun u _ => u.F 0 i.1 i.2
  | .inr (.inr (.inr k)) => fun u _ => (u.pol k.1).coeff k.2

private theorem regular_pol (i : Option (Pair r)) :
    Regular state (fun u : Equation r d => fun t => (u.pol i).eval t) := by
  have h (u : Equation r d) : (u.pol i).natDegree < d+1 := by
    cases i with
    | none => exact Nat.lt_succ_of_le u.q_degree
    | some k => exact Nat.lt_succ_of_le (u.p_degree k.1 k.2)
  simp_rw [Polynomial.eval_eq_sum_range' (h _), ← Fin.sum_univ_eq_sum_range]
  exact Regular.sum fun k => (Regular.coord (L := state (r := r) (d := d)) (.inr (.inr (.inr (i, k))))).mul
    ((Regular.coord (L := state (r := r) (d := d)) (.inl ())).power k.val)

private theorem regular_matrix : Entries state (F : Equation r d → ℂ → Mat r) :=
  fun i j => Regular.coord (L := state (r := r) (d := d)) (.inr (.inl (i, j)))

private theorem state_analytic (i : Index r d) (u : Equation r d) : AnalyticAt ℂ (state i u) 0 := by
  rcases i with _ | i | i | i
  · exact analyticAt_id
  · exact (LogDegree.entry i.1 i.2).analyticAt _ |>.comp u.analytic
  · exact analyticAt_const
  · exact analyticAt_const

private theorem state_diff (i : Index r d) : Regular state (fun u => deriv (state i u)) := by
  rcases i with _ | i | i | i
  · exact (Regular.const 1).congr fun _ => .of_forall fun _ => by simp [state]
  · let V : Equation r d → ℂ → Mat r := fun u t => evaluate u.p t
    have h : Entries state V := fun i j => regular_pol (some (i, j))
    have hd := (regular_pol (r := r) (d := d) none).inv ordinary
    refine (hd.mul (h.mul regular_matrix i.1 i.2)).congr fun u => ?_
    filter_upwards [u.ode] with t ht
    exact ((LogDegree.entry i.1 i.2).hasFDerivAt.comp_hasDerivAt t ht).deriv.symm
  · exact (Regular.const 0).congr fun _ => .of_forall fun _ => by simp [state]
  · exact (Regular.const 0).congr fun _ => .of_forall fun _ => by simp [state]

private theorem regular_chart (a : Fin r → ℤ) : Entries state (fun u : Equation r d => u.chart a) := by
  have hc : Entries state (fun (u : Equation r d) _ => u.F 0) :=
    fun i j => Regular.coord (L := state (r := r) (d := d)) (.inr (.inr (.inl (i, j))))
  exact ((regular_matrix.inv basis).mul hc).slice
    (fun u => nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr u.basis)) a

theorem analytic_entry (a : Fin r → ℤ) (i j : Fin r) :
    AnalyticAt ℂ (fun t => A.chart a t i j) 0 :=
  (regular_chart a i j).analytic state_analytic A

theorem uniform_order (a : Fin r → ℤ) (d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A B : Equation r d) (σ : ℂ →+* ℂ) i j,
      (∀ k < N, σ (iteratedDeriv k (fun t => A.chart a t i j) 0) =
        iteratedDeriv k (fun t => B.chart a t i j) 0) →
      ∀ k, σ (iteratedDeriv k (fun t => A.chart a t i j) 0) =
        iteratedDeriv k (fun t => B.chart a t i j) 0 := by
  classical
  choose N _ h using fun i : Pair r =>
    (regular_chart (d := d) a i.1 i.2).uniform_order state_analytic state_diff
  refine ⟨Finset.univ.sup N + 1, Nat.zero_lt_succ _, fun A B σ i j hj => ?_⟩
  exact h (i, j) A B σ fun k hk =>
    hj k (Nat.lt_succ_of_le (hk.le.trans (Finset.le_sup (f := N) (Finset.mem_univ _))))

/-- Only the coefficients and the initial value have to belong to the field. -/
theorem jet_mem (a : Fin r → ℤ) (K : IntermediateField ℚ ℂ)
    (hq : ∀ n, A.q.coeff n ∈ K) (hp : ∀ i j n, (A.p i j).coeff n ∈ K)
    (hf : ∀ i j, A.F 0 i j ∈ K) (i j : Fin r) (k : ℕ) :
    iteratedDeriv k (fun t => A.chart a t i j) 0 ∈ K := by
  apply (regular_chart a i j).iterate_mem state_analytic state_diff K A _ k
  rintro (_ | i | i | ⟨_ | i, n⟩)
  · exact K.zero_mem
  · exact hf _ _
  · exact hf _ _
  · exact hq _
  · exact hp _ _ _

end Equation
end
end ZilberPink.Coordinates.FlagJets

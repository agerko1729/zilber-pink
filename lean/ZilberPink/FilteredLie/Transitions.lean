import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.LinearCombination
import ZilberPink.FilteredLie.Gauges

/-!
# Removal of poles of a horizontal isomorphism
-/

/-!
## Removing poles from a horizontal transition

For a jointly reduced tuple with denominator q, a first-order system
with denominator h forces every prime of q to divide h. Indeed a
suitable partial derivative lowers the order at that prime by one,
while at least one numerator has order zero there.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.PoleOrder

open MvPolynomial
noncomputable section

variable {K σ ι : Type*} [Field K]
local notation "R" => MvPolynomial σ K

/-- A common denominator and all its numerators have no common nonunit divisor. -/
def Primitive (q : R) (c : ι → R) : Prop :=
  ∀ p, p ∣ q → (∀ i, p ∣ c i) → IsUnit p

private theorem degree_pos {p : R} (hp : p ≠ 0) (hn : ¬ IsUnit p) : 0 < p.totalDegree := by
  by_contra! hz
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
  have hc : coeff 0 p ≠ 0 := fun h => hp (by rw [he, h, map_zero])
  apply hn
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hc).map C

/-- Cancel common factors simultaneously. The new denominator divides the old one. -/
theorem exists_primitive {q : R} (hq : q ≠ 0) (c : ι → R) :
    ∃ b : R, b ≠ 0 ∧ b ∣ q ∧ ∃ a : ι → R, (∀ i, b * c i = q * a i) ∧ Primitive b a := by
  classical
  generalize hd : q.totalDegree = n
  induction n using Nat.strong_induction_on generalizing q c with
  | h n ih =>
    by_cases hp : Primitive q c
    · exact ⟨q, hq, dvd_rfl, c, fun _ => rfl, hp⟩
    unfold Primitive at hp
    push Not at hp
    obtain ⟨p, ⟨u, rfl⟩, hc, hn⟩ := hp
    choose v hv using hc
    have hu := right_ne_zero_of_mul hq
    have hp' := left_ne_zero_of_mul hq
    rw [totalDegree_mul_of_isDomain hp' hu] at hd
    have ht := degree_pos hp' hn
    obtain ⟨b, hb, hbu, a, ha, hba⟩ := ih _ (show u.totalDegree < n by omega) hu v rfl
    refine ⟨b, hb, hbu.trans (dvd_mul_left u p), a, fun i => ?_, hba⟩
    rw [hv, mul_left_comm, ha, mul_assoc]

private theorem coeff_euler (j : σ) (p : R) (m : σ →₀ ℕ) :
    coeff m (X j * pderiv j p) = (m j : K) * coeff m p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, mul_add, coeff_add, coeff_add, hf, hg, mul_add]
  | monomial e a =>
    rw [X_mul_pderiv_monomial, smul_monomial, coeff_monomial, coeff_monomial]
    by_cases he : e = m <;> simp [he, nsmul_eq_mul]

variable [CharZero K] {q h p : MvPolynomial σ K} {c : ι → MvPolynomial σ K}

private theorem exists_partial (hp : Irreducible p) : ∃ j : σ, ¬ p ∣ pderiv j p := by
  classical
  have hd := degree_pos hp.ne_zero hp.not_isUnit
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup p.support
    (support_nonempty.mpr hp.ne_zero) (fun m => m.degree)
  change p.totalDegree = m.degree at he
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra! h
    rw [show m = 0 from Finsupp.ext h, map_zero] at he
    omega
  let g := X j * pderiv j p
  have hg : g ≠ 0 := by
    intro hz
    have hu := coeff_euler j p m
    rw [show X j * pderiv j p = 0 from hz, coeff_zero] at hu
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hj) (mem_support_iff.mp hm) hu.symm
  have hle : g.totalDegree ≤ p.totalDegree := by
    refine Finset.sup_le fun e he => ?_
    have h := mem_support_iff.mp he
    rw [show g = X j * pderiv j p from rfl, coeff_euler] at h
    exact le_totalDegree (mem_support_iff.mpr (right_ne_zero_of_mul h))
  refine ⟨j, fun h => ?_⟩
  have hu := totalDegree_le_of_dvd_of_isDomain (mul_dvd_mul_left (X j) h) hg
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) hp.ne_zero, totalDegree_X] at hu
  change 1 + p.totalDegree ≤ g.totalDegree at hu
  omega

/-- A first-order divisibility test for the support of a reduced denominator. -/
theorem factor_dvd (hq : q ≠ 0) (hc : Primitive q c)
    (hd : ∀ (j : σ) (i : ι), q ∣ h * c i * pderiv j q) (hp : Irreducible p) (hpq : p ∣ q) : p ∣ h := by
  classical
  obtain ⟨j, hj⟩ := exists_partial hp
  obtain ⟨i, hi⟩ : ∃ i, ¬ p ∣ c i := by
    by_contra! hi
    exact hp.not_isUnit (hc p hpq hi)
  obtain ⟨u, he, hu⟩ := (FiniteMultiplicity.of_prime_left hp.prime hq).exists_eq_pow_mul_and_not_dvd
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (multiplicity_ne_zero.mpr hpq)
  rw [hn] at he
  obtain ⟨v, hv⟩ := hd j i
  rw [he, pderiv_mul, pderiv_pow, Nat.succ_sub_one, pow_succ] at hv
  have hh : p ∣ h * c i * (n.succ : R) * pderiv j p * u := by
    refine ⟨u * v - h * c i * pderiv j u, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero n hp.ne_zero)
    linear_combination hv
  have hn' : IsUnit (n.succ : R) := by
    have hk : (n.succ : K) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hk).map (C : K →+* R)
  have hpn : ¬ p ∣ (n.succ : R) := fun h => hp.not_isUnit (isUnit_of_dvd_unit h hn')
  simp only [hp.prime.dvd_mul, hi, hpn, hj, hu, or_false] at hh
  exact hh

/-- The reduced denominator has no zero wherever the system is regular. -/
theorem eval_ne_zero {L : Type*} [Field L] (f : K →+* L) (x : σ → L)
    (hq : q ≠ 0) (hc : Primitive q c) (hd : ∀ (j : σ) (i : ι), q ∣ h * c i * pderiv j q)
    (hh : eval₂ f x h ≠ 0) : eval₂ f x q ≠ 0 := by
  let F := eval₂Hom f x
  suffices ht : ∀ a : R, a ∣ q → F a ≠ 0 from ht q dvd_rfl
  intro a
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun ht => (hq (zero_dvd_iff.mp ht)).elim
  | h₂ a ha => exact fun _ => (ha.map F).ne_zero
  | h₃ a p _ hp ih =>
    intro ht
    have he := factor_dvd hq hc hd hp.irreducible ((dvd_mul_right p a).trans ht)
    have hu : F p ≠ 0 := fun h₀ => hh (zero_dvd_iff.mp (h₀ ▸ map_dvd F he))
    rw [map_mul]
    exact mul_ne_zero hu (ih ((dvd_mul_left a p).trans ht))

end
end ZilberPink.Coordinates.FlagJets.Recenter.PoleOrder

/-!
## Removing poles of a horizontal change of frame

A reduced common denominator has no prime factors outside the
denominators of the connection matrices.
-/

namespace ZilberPink.Coordinates.Descent
open Filter Matrix FlagJets.Recenter
open scoped Topology
noncomputable section
variable {d r : ℕ} {I : Type}

theorem Fractions.reduce (A : Fractions d I) :
    ∃ C : Fractions d I, A.eval =ᶠ[general d] C.eval ∧ PoleOrder.Primitive C.den C.num := by
  obtain ⟨b, hb, _, c, he, hp⟩ := PoleOrder.exists_primitive A.nonzero A.num
  refine ⟨⟨c, b, hb⟩, ?_, hp⟩
  filter_upwards [general_ne A.nonzero, general_ne hb] with z h h'
  funext i
  apply (div_eq_div_iff h h').mpr
  have hi := congrArg (ev z) (he i)
  simp only [map_mul] at hi
  exact (mul_comm _ _).trans (hi.trans (mul_comm _ _))

abbrev MatrixFractions (d r : ℕ) := Fractions d (Fin r × Fin r)

def Fractions.matrix (A : MatrixFractions d r) (t : Vec d) : Mat r := fun i j => A.eval t (i, j)

variable {α : Fin r → ℤ} {B C : Chart d r} {X : Vec d → Mat r}

/-- Clear the equation for every coordinate direction with the same
denominators. This yields polynomial identities, even when the
original equation held only on a dense principal open. -/
private theorem ode_divides (A : MatrixFractions d r)
    (he : X =ᶠ[general d] A.matrix) (hX : Gauge α B C X) (m : Fin d) (i j : Fin r) :
    A.den ∣ (B.den * C.den) * A.num (i, j) * MvPolynomial.pderiv m A.den := by
  let q := A.den
  let a := A.num (i, j)
  let h := B.den * C.den
  let L := ∑ k, A.num (i, k) * C.num (.inr (.inl m), k, j)
  let R := ∑ k, B.num (.inr (.inl m), i, k) * A.num (k, j)
  have ht : h * (MvPolynomial.pderiv m a * q - a * MvPolynomial.pderiv m q) =
      q * (B.den * L - C.den * R) := by
    apply poly_general
    filter_upwards [hX.on, general_nhds he, general_ne A.nonzero, general_ne B.nonzero,
      general_ne C.nonzero] with z hz he ha hb hc
    have hd := slope_ratio (p := a) (f := fun z => X z i j) ha
      (he.mono fun t ht => congrArg (fun M : Mat r => M i j) ht) m
    have hder : slope (fun z => X z i j) m z = (X z * C.K z m) i j - (B.K z m * X z) i j :=
      congrArg (fun M : Mat r => M i j) (hz.ode m)
    have hl : (X z * C.K z m) i j = ev z L / (ev z q * ev z C.den) := by
      rw [he.self_of_nhds, mul_apply]
      simp only [Fractions.matrix, Chart.K, Fractions.eval, div_mul_div_comm, ← Finset.sum_div, L, map_sum, map_mul, q]
    have hr : (B.K z m * X z) i j = ev z R / (ev z B.den * ev z q) := by
      rw [he.self_of_nhds, mul_apply]
      simp only [Fractions.matrix, Chart.K, Fractions.eval, div_mul_div_comm, ← Finset.sum_div, R, map_sum, map_mul, q]
    rw [hder, hl, hr] at hd
    change ev z q ≠ 0 at ha
    rw [map_mul, ← hd]
    simp only [h, map_mul, map_sub]
    field_simp
    exact mul_comm _ _
  refine ⟨h * MvPolynomial.pderiv m a - (B.den * L - C.den * R), ?_⟩
  change h*a*MvPolynomial.pderiv m q = q * _
  linear_combination -ht

/-- A horizontal rational gauge admits a common denominator
nonvanishing everywhere on the intersection of the two charts. -/
theorem Gauge.remove_poles (hX : Gauge α B C X) :
    ∃ A : MatrixFractions d r, X =ᶠ[general d] A.matrix ∧
      ∀ z, ev z B.den ≠ 0 → ev z C.den ≠ 0 → ev z A.den ≠ 0 := by
  obtain ⟨A, he⟩ := Fractions.of_rational (f := fun z (i : Fin r × Fin r) => X z i.1 i.2)
    (fun i => hX.rational i.1 i.2)
  obtain ⟨T, ht, hp⟩ := A.reduce
  have h : X =ᶠ[general d] T.matrix :=
    (he.trans ht).mono fun z h => Matrix.ext fun i j => congrFun h (i, j)
  refine ⟨T, h, fun z hb hc => ?_⟩
  have hn : ev z (B.den * C.den) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
  exact PoleOrder.eval_ne_zero (algebraMap _ ℂ) z T.nonzero hp
    (fun m i => ode_divides T h hX m i.1 i.2) hn

end
end ZilberPink.Coordinates.Descent

/-!
## Horizontal isomorphisms on the intersection of two principal opens

The horizontal equations remove the poles of a gauge and of its
inverse. Specializing both identities proves invertibility at
every point of the intersection.
-/

namespace ZilberPink.Coordinates.Descent
open Filter Matrix
open scoped Topology
noncomputable section
variable {d r : ℕ} {α : Fin r → ℤ} {B C : Chart d r} {X Y : Vec d → Mat r} {z : Vec d}

theorem Fractions.matrix_analyticAt (A : MatrixFractions d r) (h : ev z A.den ≠ 0) (i j : Fin r) :
    AnalyticAt ℂ (fun t => A.matrix t i j) z := A.analyticAt h (i, j)

theorem Fractions.matrix_rational (A : MatrixFractions d r) : RationalMat A.matrix :=
  fun i j => A.rational (i, j)

theorem matrix_eq_at (h : X =ᶠ[general d] Y)
    (hx : ∀ i j, AnalyticAt ℂ (fun t => X t i j) z)
    (hy : ∀ i j, AnalyticAt ℂ (fun t => Y t i j) z) : X z = Y z := by
  ext i j
  exact general_at (h.mono fun _ h => congrArg (fun A : Mat r => A i j) h)
    (hx i j).continuousAt (hy i j).continuousAt

theorem product_analyticAt (hx : ∀ i j, AnalyticAt ℂ (fun t => X t i j) z)
    (hy : ∀ i j, AnalyticAt ℂ (fun t => Y t i j) z) (i j : Fin r) :
    AnalyticAt ℂ (fun t => (X t * Y t) i j) z := by
  simp_rw [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hx i k).fun_mul (hy k j)

/-- One matrix of fractions on the entire intersection. -/
structure Transition (α : Fin r → ℤ) (B C : Chart d r) where
  A : MatrixFractions d r
  gauge : Gauge α B C A.matrix
  regular : ∀ z, z ∈ B.domain → z ∈ C.domain → ev z A.den ≠ 0
  works : ∀ z, z ∈ B.domain → z ∈ C.domain → GaugeAt α B C A.matrix z

theorem Gauge.extend (h : Gauge α B C X) :
    ∃ E : Transition α B C, X =ᶠ[general d] E.A.matrix := by
  obtain ⟨F, hf, hF⟩ := h.remove_poles
  obtain ⟨T, ht, hT⟩ := h.inv.remove_poles
  have hg := h.congr hf
  have he : (fun t => F.matrix t * T.matrix t) =ᶠ[general d] (fun _ => 1) := by
    filter_upwards [hf, ht, h.on] with z hf ht ho
    rw [← hf, ← ht]
    exact (X z).mul_nonsing_inv (isUnit_iff_ne_zero.mpr ho.det)
  refine ⟨⟨F, hg, fun z hb hc => hF z hb.1 hc.1, ?_⟩, hf⟩
  intro z hb hc
  have h₁ := F.matrix_analyticAt (hF z hb.1 hc.1)
  have h₂ := T.matrix_analyticAt (hT z hc.1 hb.1)
  have hi : F.matrix z * T.matrix z = 1 :=
    matrix_eq_at he (product_analyticAt h₁ h₂) (fun _ _ => analyticAt_const)
  exact hg.specialize h₁ (det_ne_zero_of_right_inverse hi) hb hc

end
end ZilberPink.Coordinates.Descent

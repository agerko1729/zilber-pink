import ZilberPink.BoundaryMatch.Ordinary
import Mathlib.Data.Rat.Lemmas

/-!
# Separation by complex conjugation
-/

/-!
## Comparing nearby Hecke matches of different determinant square classes

Cross multiplication produces an integer quadratic in the source period.
If it vanished identically the product of the determinants would be a
square. Both its leading coefficient and the error at the source period
are controlled by the determinant of the first match when the ratio of
the two determinants is fixed.
-/

namespace ZilberPink.Legendre.CM

open private region row_bound gap near_bound from ZilberPink.PlaneCurves.Separation

namespace Ordinary

open Coordinates.UpperCharts
noncomputable section

private theorem nonsquare {N D : ℕ} (hn : 0 < N) (hd : ¬ IsSquare D) {a : ℤ} :
    (N : ℤ) * ((D : ℤ) * N) ≠ a ^ 2 := by
  intro he
  apply hd
  rw [← Rat.isSquare_natCast_iff, isSquare_iff_exists_sq]
  refine ⟨(a : ℚ) / N, ?_⟩
  have hh : (N : ℚ) * ((D : ℚ) * N) = (a : ℚ) ^ 2 := by exact_mod_cast he
  rw [div_pow, eq_div_iff (by positivity : (N : ℚ) ^ 2 ≠ 0)]
  linear_combination hh

private theorem row_near {z p q : ℂ} {A : MatZ} {N : ℕ} {T : ℝ} (hT : 1 ≤ T)
    (hp : p ∈ region T) (hq : q ∈ region T) (hz : ‖p - z‖ ≤ 1)
    (hn : 0 < N) (hA : A.det = N) (he : frac A p = q) :
    ‖row A z 1‖ ≤ (T ^ 3 + T) * N := by
  obtain ⟨hr, ha⟩ := row_bound hT hp hq hn hA he
  rw [show row A z 1 = (A 1 0 : ℂ) * (z - p) + row A p 1 by unfold row; ring, add_mul]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_sub_rev z p]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans (ha 1)) hr

private theorem crossed {z w : ℂ} {D : ℕ} (hd : 0 < D) (hs : ¬ IsSquare D)
    {T : ℝ} (hT : 1 ≤ T) (hw : ‖w‖ ≤ T) :
    ∃ B : ℝ, ∀ {p q p' q' : ℂ}, p ∈ region T → q ∈ region T → p' ∈ region T → q' ∈ region T →
      ‖p - z‖ ≤ 1 → ‖p' - z‖ ≤ 1 → ∀ {N : ℕ} {A A' : MatZ}, 0 < N → A.det = N → frac A p = q →
      A'.det = (↑(D * N) : ℤ) → frac A' p' = q' →
      ∃ i j k : ℤ, |(i : ℝ)| ≤ B * (N : ℝ) ^ 2 ∧ (i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) ∧
        ‖(i : ℂ) * z ^ 2 + j * z + k‖ ≤ B * (N : ℝ) ^ 2 *
          max (max ‖p - z‖ ‖q - w‖) (max ‖p' - z‖ ‖q' - w‖) := by
  let R := T ^ 3 + T
  let U := T ^ 3 + T * T ^ 3 + T
  let V := 2 * (T ^ 3) ^ 2 * D
  let W := 2 * R * U * D
  have hR : 0 ≤ R := by unfold R; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨max V W, fun {p q p' q'} hp hq hp' hq' h₁ h₂ {N A A'} hn ha he ha' he' => ?_⟩
  have hn' := Nat.mul_pos hd hn
  let d := max (max ‖p - z‖ ‖q - w‖) (max ‖p' - z‖ ‖q' - w‖)
  have hd₀ : 0 ≤ d := by unfold d; positivity
  let i := A 0 0 * A' 1 0 - A 1 0 * A' 0 0
  let j := A 0 0 * A' 1 1 + A 0 1 * A' 1 0 - A 1 0 * A' 0 1 - A 1 1 * A' 0 0
  let k := A 0 1 * A' 1 1 - A 1 1 * A' 0 1
  let r := A 0 0 * A' 1 1 - A 1 0 * A' 0 1
  have hid : (i : ℂ) * z ^ 2 + j * z + k =
      gap A z w * row A' z 1 - row A z 1 * gap A' z w := by
    unfold i j k gap row
    push_cast
    ring
  have hdet : A.det * A'.det = r * (r - j) + i * k := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    unfold r i j k
    ring
  have hcol := (row_bound hT hp hq hn ha he).2
  have hcol' := (row_bound hT hp' hq' hn' ha' he').2
  refine ⟨i, j, k, ?_, ?_, ?_⟩
  · rw [← Complex.norm_intCast]
    calc
      ‖(i : ℂ)‖ ≤ ‖(A 0 0 : ℂ)‖ * ‖(A' 1 0 : ℂ)‖ + ‖(A 1 0 : ℂ)‖ * ‖(A' 0 0 : ℂ)‖ := by
        unfold i
        push_cast
        rw [← norm_mul, ← norm_mul]
        exact norm_sub_le ..
      _ ≤ T ^ 3 * N * (T ^ 3 * (D * N : ℕ)) + T ^ 3 * N * (T ^ 3 * (D * N : ℕ)) := by
        gcongr <;> first | apply hcol | apply hcol'
      _ = V * (N : ℝ) ^ 2 := by unfold V; rw [Nat.cast_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  · by_contra! hx
    rw [ha, ha', Nat.cast_mul, hx.1, hx.2.1, sub_zero, zero_mul, add_zero, ← pow_two] at hdet
    exact nonsquare hn hs hdet
  have hr := row_near hT hp hq h₁ hn ha he
  have hr' := row_near hT hp' hq' h₂ hn' ha' he'
  have hg : ‖gap A z w‖ ≤ U * N * d := (near_bound hT hp hq hn ha he z w hw).trans
    (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
  have hg' : ‖gap A' z w‖ ≤ U * (D * N : ℕ) * d := (near_bound hT hp' hq' hn' ha' he' z w hw).trans
    (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
  rw [hid]
  apply (norm_sub_le ..).trans
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (U * N * d) * (R * (D * N : ℕ)) + (R * N) * (U * (D * N : ℕ) * d) :=
      add_le_add (mul_le_mul hg hr' (by positivity) (by positivity))
        (mul_le_mul hr hg' (by positivity) (by positivity))
    _ = W * (N : ℝ) ^ 2 * d := by unfold W; rw [Nat.cast_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hd₀

private theorem double_gap {z w : ℂ} (hz : 0 < z.im) (hj : IsAlgebraic ℚ (Andre.j z))
    (hqz : ¬ QuadraticSlope z) {D : ℕ} (hd : 0 < D) (hs : ¬ IsSquare D) {T : ℝ}
    (hT : 1 ≤ T) (hw : ‖w‖ ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p q p' q' : ℂ}, p ∈ region T → q ∈ region T → p' ∈ region T → q' ∈ region T →
      ‖p - z‖ ≤ 1 → ‖p' - z‖ ≤ 1 → ∀ {N : ℕ} {A A' : MatZ}, 0 < N → A.det = N → frac A p = q →
      A'.det = (↑(D * N) : ℤ) → frac A' p' = q' →
      1 ≤ cost C N * max (max ‖p - z‖ ‖q - w‖) (max ‖p' - z‖ ‖q' - w‖) := by
  obtain ⟨B, hB⟩ := crossed (z := z) hd hs hT hw
  obtain ⟨L, hL, hl⟩ := quadratic_gap hz hj hqz B
  refine ⟨L + (|B| + 2), by positivity, ?_⟩
  intro p q p' q' hp hq hp' hq' h₁ h₂ N A A' hn ha he ha' he'
  obtain ⟨i, j, k, hi, hne, hg⟩ := hB hp hq hp' hq' h₁ h₂ hn ha he ha' he'
  rw [cost_add, mul_assoc]
  exact (hl N hn i j k hi hne).trans (mul_le_mul_of_nonneg_left
    (hg.trans (mul_le_mul_of_nonneg_right (square_le_cost B hn) (by positivity))) (cost_pos _ _).le)

end
end Ordinary
end ZilberPink.Legendre.CM

/-!
## Separation by complex conjugation

Suppose each limiting value is isogenous to its complex conjugate, with
indices whose product is not a square. A near match of index N and its
complex conjugate can be pulled back to the same pair of neighborhoods.
The two resulting matches have indices N and N times the nonsquare
product. Their comparison gives a nonzero integer quadratic in the
ordinary source period.
-/

namespace ZilberPink.Legendre.CM

open private region region_open region_large from ZilberPink.PlaneCurves.Separation
open private Node.frac_adjugate from ZilberPink.NodeHeckeRelation

namespace Ordinary

open Coordinates.UpperCharts Filter Set
open scoped Topology
noncomputable section

/-- The two indices to the respective complex conjugates lie in different
square classes. This test concerns one complex embedding. -/
def incompatible (a b : ℂ) : Prop :=
  ∃ R S : ℕ, 0 < R ∧ 0 < S ∧ Correspondence R a (star a) ∧
    Correspondence S b (star b) ∧ ¬ IsSquare (R * S)

private theorem frac_back {A : MatZ} {z : ℂ} (ha : 0 < A.det) (hz : 0 < z.im) :
    frac A (frac A.adjugate z) = z := by
  have hadj : 0 < A.adjugate.det := by simpa [Matrix.det_adjugate] using ha
  rw [← frac_mul _ hadj hz, Matrix.mul_adjugate]
  have hn : (A.det : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp [frac, row, hn, mul_comm]

private theorem lift_close {z : ℂ} (hz : 0 < z.im) {A : MatZ} (ha : 0 < A.det)
    {T L : ℝ} (ht : z ∈ region T) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {x : ℂ}, 0 < N →
      cost C N * ‖x - Andre.j (frac A z)‖ < 1 →
      ∃ p ∈ region T, 0 < p.im ∧ Andre.j (frac A p) = x ∧ cost L N * ‖p - z‖ < 1 := by
  let w := frac A z
  have hw : 0 < w.im := frac_pos ha hz
  have hd : 0 < A.adjugate.det := by simpa [Matrix.det_adjugate] using ha
  have hh := analytic_frac hd hw
  have he : frac A.adjugate w = z := Node.frac_adjugate ha hz
  obtain ⟨K, hK, hk⟩ := hh.differentiableAt.isBigO_sub.exists_pos
  have hU : ∀ᶠ q in 𝓝 w, frac A.adjugate q ∈ region T ∧ ‖frac A.adjugate q - z‖ ≤ K * ‖q - w‖ := by
    rw [← he] at ht ⊢
    exact (hh.continuousAt.tendsto.eventually ((region_open T).mem_nhds ht)).and hk.bound
  obtain ⟨n, B, hB, hb⟩ := j_lift hw
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hb _ hU)
  let F := max r⁻¹ (K ^ n * B)
  let C := n * L + (|F| + 2)
  refine ⟨C, by unfold C; positivity, fun {N x} hn hx => ?_⟩
  have h₁ : 1 ≤ cost L N := one_le_cost hL.le _
  have hC : cost C N = cost L N ^ n * cost (|F| + 2) N := by
    unfold C
    rw [cost_add, cost_mul]
  have hg := const_le_cost F hn
  have hd' : dist x (Andre.j w) < r := by
    have hi : r⁻¹ ≤ cost C N := by
      rw [hC]
      exact ((le_max_left ..).trans hg).trans
        (le_mul_of_one_le_left (cost_pos _ _).le (one_le_pow₀ h₁))
    have := (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans_lt hx
    rw [inv_mul_lt_iff₀ hr, mul_one] at this
    rw [dist_eq_norm]
    exact this
  obtain ⟨q, ⟨hqt, hqk⟩, hq, heq, _, hqb⟩ := h hd'
  refine ⟨frac A.adjugate q, hqt, frac_pos hd hq, by rwa [frac_back ha hq], ?_⟩
  by_contra! hbad
  apply hx.not_ge
  calc
    _ ≤ (cost L N * ‖frac A.adjugate q - z‖) ^ n := one_le_pow₀ hbad
    _ ≤ (cost L N * (K * ‖q - w‖)) ^ n := by gcongr
    _ = cost L N ^ n * K ^ n * ‖q - w‖ ^ n := by rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ cost L N ^ n * K ^ n * (B * ‖x - Andre.j w‖) := mul_le_mul_of_nonneg_left hqb (by positivity)
    _ = (cost L N ^ n * (K ^ n * B)) * ‖x - Andre.j w‖ := by ring
    _ ≤ _ := by
      rw [hC]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((le_max_right ..).trans hg)
        (by positivity)) (norm_nonneg _)

private theorem cost_mono {A B : ℝ} (h : A ≤ B) (N : ℕ) : cost A N ≤ cost B N := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem two_lifts {z : ℂ} (hz : 0 < z.im) {A : MatZ} (ha : 0 < A.det)
    (he : Andre.j (frac A z) = star (Andre.j z)) {T L : ℝ} (ht : z ∈ region T) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {x : ℂ}, 0 < N → cost C N * ‖x - Andre.j z‖ < 1 →
      (∃ p ∈ region T, 0 < p.im ∧ Andre.j p = x ∧ cost L N * ‖p - z‖ < 1) ∧
      (∃ q ∈ region T, 0 < q.im ∧ Andre.j (frac A q) = star x ∧ cost L N * ‖q - z‖ < 1) := by
  obtain ⟨C, hC, hc⟩ := lift_close hz (A := 1) (by simp) ht hL
  obtain ⟨D, _, hd⟩ := lift_close hz ha ht hL
  have h₁ (s : ℂ) : frac 1 s = s := by simp [frac, row]
  simp only [h₁] at hc
  refine ⟨max C D, hC.trans_le (le_max_left ..), fun {N x} hn hx => ⟨hc hn ?_, hd hn ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (cost_mono (le_max_left ..) N) (norm_nonneg _)).trans_lt hx
  rw [he, ← star_sub, norm_star]
  exact (mul_le_mul_of_nonneg_right (cost_mono (le_max_right ..) N) (norm_nonneg _)).trans_lt hx

/-- A near match would give two near matches of incompatible determinant
square classes over the same pair of periods. No plane equation is needed. -/
theorem separated_conjugate {a b : ℂ} (ha : IsAlgebraic ℚ a) (hn : a ∉ Andre.singular)
    (h : incompatible a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : ℂ} {N : ℕ}, 0 < N → Correspondence N x y →
      1 ≤ cost C N * max ‖x - a‖ ‖y - b‖ := by
  obtain ⟨R, S, hR, hS, ⟨z, hz, hza, B, hb, he⟩, ⟨w, hw, hwb, C, hc, hf⟩, hs⟩ := h
  change Andre.j z = a at hza
  change Andre.j w = b at hwb
  subst a
  subst b
  have hqz : ¬ QuadraticSlope z := fun h => hn ⟨z, ⟨hz, h⟩, rfl⟩
  have hB : 0 < B.det := hb.symm ▸ Int.natCast_pos.mpr hR
  have hC : 0 < C.det := hc.symm ▸ Int.natCast_pos.mpr hS
  obtain ⟨T, hT, hzT, hwT⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((region_large hz).and (region_large hw))).exists
  obtain ⟨L, hL, hl⟩ := double_gap hz ha hqz (Nat.mul_pos hR hS) hs hT hwT.1.le
  obtain ⟨D, hD, hd⟩ := two_lifts hz hB he hzT hL
  obtain ⟨E, _, he'⟩ := two_lifts hw hC hf hwT hL
  refine ⟨max D E, hD.trans_le (le_max_left ..), fun {x y N} hN hxy => ?_⟩
  by_contra! hsmall
  have hx : cost D N * ‖x - Andre.j z‖ < 1 := (mul_le_mul
    (cost_mono (le_max_left ..) N) (le_max_left ..) (norm_nonneg _) (cost_pos _ _).le).trans_lt hsmall
  have hy : cost E N * ‖y - Andre.j w‖ < 1 := (mul_le_mul
    (cost_mono (le_max_right ..) N) (le_max_right ..) (norm_nonneg _) (cost_pos _ _).le).trans_lt hsmall
  obtain ⟨⟨p, hpT, hp, hpx, hp'⟩, ⟨u, huT, hu, hux, hu'⟩⟩ := hd hN hx
  obtain ⟨⟨q, hqT, hq, hqy, hq'⟩, ⟨v, hvT, hv, hvy, hv'⟩⟩ := he' hN hy
  have hstar : Correspondence N (star x) (star y) := hxy.map hN (starRingAut (R := ℂ))
  rw [← hpx, ← hqy] at hxy
  obtain ⟨A, hA, hA'⟩ := (correspondence_iff_frac hN hp hq).mp hxy
  rw [← hux, ← hvy] at hstar
  obtain ⟨J, hJ, hJ'⟩ := (correspondence_iff_frac hN (frac_pos hB hu) (frac_pos hC hv)).mp hstar
  let A' := C.adjugate * J * B
  have hi : A'.det = (↑((R * S) * N) : ℤ) := by
    unfold A'
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate, hJ, hb, hc]
    simp only [Fintype.card_fin, Nat.reduceSub, pow_one, Nat.cast_mul]
    ring
  have hi' : frac A' u = v := by
    have hj : 0 < J.det := hJ.symm ▸ Int.natCast_pos.mpr hN
    unfold A'
    rw [frac_mul _ hB hu, frac_mul _ hj (frac_pos hB hu), hJ', Node.frac_adjugate hC hv]
  have h₁ := one_le_cost hL.le N
  have hh := hl hpT hqT huT hvT
    ((le_mul_of_one_le_left (norm_nonneg _) h₁).trans hp'.le)
    ((le_mul_of_one_le_left (norm_nonneg _) h₁).trans hu'.le) hN hA hA' hi hi'
  simp only [mul_max_of_nonneg _ _ (cost_pos L N).le] at hh
  exact (max_lt (max_lt hp' hq') (max_lt hu' hv')).not_ge hh

/-- At an ordinary algebraic source these indices prevent isogeny of
the centers themselves. -/
theorem incompatible.not_related {a b : ℂ} (h : incompatible a b)
    (ha : IsAlgebraic ℚ a) (hn : a ∉ Andre.singular) : ¬ IncidenceCount.relatedJ a b := by
  obtain ⟨C, _, hc⟩ := separated_conjugate ha hn h
  rintro ⟨N, hN, hr⟩
  have hh := hc hN hr
  norm_num at hh

end
end Ordinary
end ZilberPink.Legendre.CM

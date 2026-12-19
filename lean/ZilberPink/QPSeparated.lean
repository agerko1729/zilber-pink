import ZilberPink.QPBox
import ZilberPink.QPRoots
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Quantitative separation in coordinate polydisks

Choose the tail coordinates first. Each nonzero polynomial
has a leading coefficient in the same height box on the
tail. The next coordinate avoids the roots of the finite
lists obtained by substitution.
-/

namespace ZilberPink.Separation

open Filter MvPolynomial HeightBox

def cost (d k : ℕ) : ℕ := k + 1 + d * (((k + 2) ^ (2 + d) + 2 * k) * k)

private theorem root_card (d m k : ℕ) (h : d ≤ m) :
    (forms (Fin d) k).ncard * k ≤ 2 ^ ((k+2) ^ (2+m) + k) := by
  have hk : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hc := ncard_forms_le (Fin d) k
  rw [Fintype.card_fin] at hc
  rw [pow_add]
  refine Nat.mul_le_mul (hc.trans (Nat.pow_le_pow_right (by decide) ?_)) hk
  rw [pow_add]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : k + 1 ≤ k + 2) _).trans
    (Nat.pow_le_pow_right (by omega) h))

private theorem leading_in_box {d k : ℕ} {p : MvPolynomial (Fin (d+1)) ℂ}
    (hp : p ∈ forms (Fin (d+1)) k) (hne : p ≠ 0) :
    (finSuccEquiv ℂ d p).leadingCoeff ∈ forms (Fin d) k ∧ (finSuccEquiv ℂ d p).leadingCoeff ≠ 0 := by
  let q := finSuccEquiv ℂ d p
  have hn : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    (fun h => hne ((finSuccEquiv ℂ d).injective (h.trans (map_zero _).symm)))
  rw [← Polynomial.coeff_natDegree] at hn ⊢
  refine ⟨⟨?_, fun e => ?_⟩,hn⟩
  · exact ((Nat.le_add_right ..).trans (totalDegree_coeff_finSuccEquiv_add_le p _ hn)).trans hp.1
  rw [finSuccEquiv_coeff_coeff]
  exact hp.2 _

private theorem exists_in_box (m d : ℕ) (hd : d ≤ m) (x : Fin d → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin d → ℂ, (∀ i, dist (y i) (x i) < ε) ∧
      ∀ᶠ k in atTop, ∀ p ∈ forms (Fin d) k, p ≠ 0 →
        (2 : ℝ)⁻¹ ^ (k+1 + d * (((k+2)^(2+m) + 2*k)*k)) ≤ ‖eval y p‖ := by
  classical
  induction d with
  | zero =>
    refine ⟨x, fun i => i.elim0, .of_forall fun k p hp hne => ?_⟩
    have he := p.eq_C_of_isEmpty
    have hn : p.coeff 0 ≠ 0 := by intro h; apply hne; rw [he, h, map_zero]
    rw [he, eval_C, zero_mul, add_zero]
    exact scalar_lower (hp.2 0) hn
  | succ d ih =>
    obtain ⟨y,hy,he⟩ := ih (by omega) (Fin.tail x)
    let F := fun k => (forms_finite (Fin (d+1)) k).toFinset
    let f := fun p => (finSuccEquiv ℂ d p).map (eval y)
    let N := fun k => (k+2)^(2+m) + k
    have hN (k) : (F k).card * k ≤ 2 ^ N k := by
      rw [show (F k).card = (forms (Fin (d+1)) k).ncard from (Set.ncard_eq_toFinset_card _ _).symm]
      exact root_card _ _ _ hd
    have hf (k) (p) (hp : p ∈ F k) : (f p).natDegree ≤ k := by
      have hp' : p ∈ forms (Fin (d+1)) k := by simpa [F] using hp
      apply Polynomial.natDegree_map_le.trans
      rw [natDegree_finSuccEquiv]
      exact (degreeOf_le_totalDegree _ _).trans hp'.1
    obtain ⟨z,hz,hg⟩ := avoid_polynomials F f N hf hN (x 0) hε
    refine ⟨Fin.cons z y, Fin.cases hz hy, ?_⟩
    filter_upwards [he,hg] with k he hg p hp hn
    obtain ⟨hc,hc'⟩ := leading_in_box hp hn
    have hb := he _ hc hc'
    have hh := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hb)
    have hi : (f p).leadingCoeff = eval y (finSuccEquiv ℂ d p).leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hh
    have hr := hg p (by simpa [F] using hp)
    rw [hi] at hr
    rw [eval_eq_eval_mv_eval', show k+1 + (d+1) * (((k+2)^(2+m) + 2*k)*k) =
      (k+1 + d * (((k+2)^(2+m) + 2*k)*k)) + ((N k+k)*k) by unfold N; ring, pow_add]
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans hr

theorem exists_separated_forms {d : ℕ} (x : Fin d → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin d → ℂ, (∀ i, dist (y i) (x i) < ε) ∧
      ∀ᶠ k in atTop, ∀ p ∈ forms (Fin d) k, p ≠ 0 → (2 : ℝ)⁻¹ ^ cost d k ≤ ‖eval y p‖ :=
  exists_in_box d d le_rfl x hε

end ZilberPink.Separation

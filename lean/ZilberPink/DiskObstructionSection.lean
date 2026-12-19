import ZilberPink.DiskObstructionThreshold
import ZilberPink.DiskObstructionScale

/-!
# Excluding uniformly small integral sections of positive degree

The cutoff need only be nonnegative and equal one on the inner closed polydisk.
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Filter Coordinates
open scoped Topology
variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ K : ℝ} {x : ℕ → Vec n}

def fs (z : Vec n) : ℝ := Real.log (1 + ∑ i, ‖z i‖^2)

private theorem fs_le {z : Vec n} {B : ℝ} (hb : 0 ≤ B) (hz : ∀ i, ‖z i‖ ≤ 2*Real.exp B) :
    fs z ≤ 4*(n:ℝ) + 2*B := by
  have h : ∑ i, ‖z i‖^2 ≤ (n:ℝ)*(2*Real.exp B)^2 := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hz i) 2)
  unfold fs
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add,two_mul B,Real.exp_add]
  have h₁ := Real.one_le_exp_iff.mpr hb
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4*(n:ℝ))) (sq_nonneg (Real.exp B))
  nlinarith only [h,h₁,h₂]

theorem excludes_sections {H A B R : ℝ} {t : Vec n} (hH : 2 ≤ H) (ha : 4*((n:ℝ)+1) ≤ A)
    (hB : 0 ≤ B) (hBH : B ≤ H) (hr : 128*(A+B) ≤ R) (ht : ∀ i, ‖t i‖ ≤ Real.exp B)
    (h : Obstruction t H (4*A) (R/32)) (j : ℕ) (hj : 0 < j)
    (f : Vec n → ℝ) (hf : ∀ z, 0 ≤ f z) (hc : ∀ z ∈ box t (Real.exp (-H)), f z = 1)
    (p : ZPoly n) (hd : p.totalDegree ≤ 2*j)
    (hp : ∀ z, ‖MvPolynomial.eval z (cast n p)‖ ≤ Real.exp (j*(fs z+2+A-R*f z))) : p = 0 := by
  by_contra hn
  have hR : 0 < R := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hT i := (ht i).trans (Real.exp_le_exp.mpr hBH)
  have hu : height p ≤ ((2*j:ℕ):ℝ)*(4*A) := by
    refine (height_iff hn).mpr (size_le zero_le_one fun z hz => (hp z).trans (Real.exp_le_exp.mpr ?_))
    have hh := fs_le (z:=z) (B:=0) le_rfl (fun i => by
      have h' : ‖z i‖ ≤ 1 := by simpa only [Pi.zero_apply,sub_zero] using hz i
      simpa using h'.trans (show (1:ℝ) ≤ 2 by norm_num))
    have he : fs z+2+A-R*f z ≤ 8*A := by linarith [mul_nonneg hR.le (hf z),Nat.cast_nonneg (α:=ℝ) n]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) j)]
  have hl := (loss_iff hn hH hT).mp (h p hn (2*j) hd hu)
  obtain ⟨z,hz,he⟩ := size_attains (cast n p) t (Real.exp_nonneg (-H))
  have hh (i : Fin n) : ‖z i‖ ≤ 2*Real.exp B := by
    have h₁ := (hz i).trans (Real.exp_le_exp.mpr (show -H ≤ B by linarith))
    linarith [norm_sub_norm_le (z i) (t i),ht i]
  rw [← he] at hl
  have h₁ := Real.exp_le_exp.mp (hl.trans (hp z))
  rw [hc z hz,mul_one] at h₁
  push_cast at h₁
  have h₂ : fs z+2+A-R < -R/16 := by linarith [fs_le hB hh]
  linarith only [h₁,mul_lt_mul_of_pos_left h₂ (Nat.cast_pos.mpr hj : (0:ℝ)<j)]

theorem exists_saving (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x)
    (hk : g < κ) (hK : κ ≤ K) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ ∀ᶠ a in (L : Filter ℕ), ∀ k : ℝ, (u a:ℝ)^κ ≤ k → k ≤ (u a:ℝ)^K →
      let H := 2*k*Real.log k
      let A := (u a:ℝ)^ξ
      let R := k^(1-ξ)
      2 ≤ H ∧ 4*((n:ℝ)+1) ≤ A ∧
      (∃ B, 0 ≤ B ∧ B ≤ H ∧ 128*(A+B) ≤ R ∧ ∀ i, ‖x a i‖ ≤ Real.exp B) ∧
      Obstruction (x a) H (4*A) (R/32) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hk
  obtain ⟨η,he,hh⟩ := exists_threshold hu hm hi hk
  obtain ⟨ξ,hξ,hξ',h⟩ := scales n (hu.1.trans_lt hr) hr' hK he
  refine ⟨ξ,hξ,hξ',?_⟩
  have hv : Tendsto (fun a => (u a:ℝ)) (L : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu.2
  filter_upwards [hh,hv.eventually h,hv.eventually (eventually_ge_atTop 1),
    eventually_all.mpr (fun i => hm i r hr)] with a hh h ha ht k hk₁ hk₂
  obtain ⟨hl,ha₁,ha₂,h₁,h₂⟩ := h k hk₁ hk₂
  have hp := (Real.one_le_rpow ha (hu.1.trans_lt hk).le).trans hk₁
  have hH : 2*k ≤ 2*k*Real.log k := le_mul_of_one_le_right (by positivity) hl
  have hκ : (u a:ℝ)^κ ≤ 2*k*Real.log k := by linarith
  exact ⟨by linarith,ha₁,⟨_,by positivity,(Real.rpow_le_rpow_of_exponent_le ha hr'.le).trans hκ,h₁,ht⟩,
    (hh _ hκ).mono ha₂ h₂⟩

theorem no_small_section (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x)
    (hk : g < κ) (hK : κ ≤ K) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ ∀ᶠ a in (L : Filter ℕ), ∀ k : ℝ, (u a:ℝ)^κ ≤ k → k ≤ (u a:ℝ)^K →
      ∀ j : ℕ, 0 < j → ∀ f : Vec n → ℝ, (∀ z, 0 ≤ f z) →
        (∀ z ∈ box (x a) (Real.exp (-(2*k*Real.log k))), f z = 1) →
      ∀ p : ZPoly n, p.totalDegree ≤ 2*j →
        (∀ z, ‖MvPolynomial.eval z (cast n p)‖ ≤ Real.exp (j*(fs z+2+(u a:ℝ)^ξ-k^(1-ξ)*f z))) → p = 0 := by
  obtain ⟨ξ,hξ,hξ',h⟩ := exists_saving hu hm hi hk hK
  refine ⟨ξ,hξ,hξ',?_⟩
  filter_upwards [h] with a h k hk₁ hk₂
  obtain ⟨h₁,h₂,⟨B,h₃,h₄,h₅,h₆⟩,h₇⟩ := h k hk₁ hk₂
  exact excludes_sections h₁ h₂ h₃ h₄ h₅ h₆ h₇

end
end ZilberPink.Precision.DiskObstruction

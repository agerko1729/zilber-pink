import ZilberPink.DiskObstructionGaussian
import ZilberPink.DiskObstructionSection

/-!
# Projective coefficient loss on a shrinking polydisk

The height hypothesis is stated using one common Gaussian integral
normalization. The conclusion is invariant under all nonzero scalings.
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Filter Coordinates Separation
open scoped Topology
variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ K : ℝ} {x : ℕ → Vec n}

theorem projective_bound {H A B R : ℝ} {t : Vec n} (hH : 2 ≤ H) (ha : 4*((n:ℝ)+1) ≤ A)
    (hB : 0 ≤ B) (hBH : B ≤ H) (hr : 128*(A+B) ≤ R) (ht : ∀ i, ‖t i‖ ≤ Real.exp B)
    (h : Obstruction t H (4*A) (R/32)) {m : ℕ} (hm : 0 < m)
    {p : JetRing n} (hp : p ≠ 0) (hd : p.totalDegree ≤ m) (hb : HasProjectiveBound p (m*A)) :
    ∃ z ∈ box t (Real.exp (-H)), ∀ e, ‖p.coeff e‖ * Real.exp (-(m*R)) < ‖MvPolynomial.eval z p‖ := by
  obtain ⟨c,f,g,hc,he,hb⟩ := hb
  let q := MvPolynomial.C c * p
  let v := q.map (starRingEnd ℂ)
  let F := f^2 + g^2
  have hv : cast n F = q*v := norm_poly f g he
  have hq : q ≠ 0 := mul_ne_zero (by simpa using hc) hp
  have hv' : v ≠ 0 := by
    intro hh
    apply hq
    ext e
    have := congrArg (MvPolynomial.coeff e) hh
    simpa [v,MvPolynomial.coeff_map] using this
  have hf : F ≠ 0 := fun he => mul_ne_zero hq hv' (hv.symm.trans (by rw [he,map_zero]))
  have hq₁ := (scaled_degree c p).trans hd
  have hv₁ : v.totalDegree ≤ m := (map_conj_degree q).le.trans hq₁
  have hf₁ : F.totalDegree ≤ 2*m := by
    rw [← cast_degree,hv,two_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hq₁ hv₁)
  have hq₂ (e : Fin n →₀ ℕ) : ‖q.coeff e‖ ≤ Real.exp (m*A) := by
    simpa [q,MvPolynomial.coeff_C_mul] using hb e
  have hv₂ (e : Fin n →₀ ℕ) : ‖v.coeff e‖ ≤ Real.exp (m*A) := by
    simpa [v,MvPolynomial.coeff_map] using hq₂ e
  have hf₂ : height F ≤ ((2*m:ℕ):ℝ)*(4*A) := by
    refine (height_iff hf).mpr (size_le zero_le_one fun z hz => ?_)
    have h₀ (i : Fin n) : ‖z i‖ ≤ Real.exp 0 := by simpa using hz i
    have h₁ := size_from_coeff (B:=0) le_rfl hq₁ hq₂ h₀
    have h₂ := size_from_coeff (B:=0) le_rfl hv₁ hv₂ h₀
    rw [hv,map_mul,norm_mul]
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    push_cast
    have h₃ : (n:ℝ) + A ≤ 4*A := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) m)]
  have hT i := (ht i).trans (Real.exp_le_exp.mpr hBH)
  have hl := (loss_iff hf hH hT).mp (h F hf (2*m) hf₁ hf₂)
  obtain ⟨z,hz,he⟩ := size_attains (cast n F) t (Real.exp_nonneg (-H))
  rw [← he,hv,map_mul,norm_mul] at hl
  have h₀ (i : Fin n) : ‖z i‖ ≤ Real.exp (B+1) := by
    have h₁ := (hz i).trans (Real.exp_le_exp.mpr (show -H ≤ B by linarith))
    rw [Real.exp_add]
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_nonneg B)
    linarith [norm_sub_norm_le (z i) (t i),ht i]
  have h₁ := size_from_coeff (show 0 ≤ B+1 by linarith) hv₁ hv₂ h₀
  refine ⟨z,hz,fun e => ?_⟩
  by_contra! he'
  have h₂ : ‖MvPolynomial.eval z q‖ ≤ Real.exp ((m:ℝ)*A - m*R) := by
    unfold q
    rw [map_mul,MvPolynomial.eval_C,norm_mul,sub_eq_add_neg,Real.exp_add]
    refine (mul_le_mul_of_nonneg_left he' (norm_nonneg _)).trans ?_
    rw [← mul_assoc,← norm_mul]
    exact mul_le_mul_of_nonneg_right (hb e) (Real.exp_nonneg _)
  have h₃ := hl.trans (mul_le_mul h₂ h₁ (norm_nonneg _) (Real.exp_nonneg _))
  rw [← Real.exp_add,Real.exp_le_exp] at h₃
  push_cast at h₃
  have h₄ : A - R + (n:ℝ) + A + (B+1) < -R/16 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  linarith only [h₃,mul_lt_mul_of_pos_left h₄ (Nat.cast_pos.mpr hm : (0:ℝ)<m)]

theorem exists_projective_saving (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x)
    (hk : g < κ) (hK : κ ≤ K) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ ∀ᶠ a in (L : Filter ℕ), ∀ k : ℝ, (u a:ℝ)^κ ≤ k → k ≤ (u a:ℝ)^K →
      ∀ m : ℕ, 0 < m → ∀ p : JetRing n, p ≠ 0 → p.totalDegree ≤ m → HasProjectiveBound p (m*(u a:ℝ)^ξ) →
      ∃ z ∈ box (x a) (Real.exp (-(2*k*Real.log k))),
        ∀ e, ‖p.coeff e‖ * Real.exp (-(m*k^(1-ξ))) < ‖MvPolynomial.eval z p‖ := by
  obtain ⟨ξ,hξ,hξ',h⟩ := exists_saving hu hm hi hk hK
  refine ⟨ξ,hξ,hξ',?_⟩
  filter_upwards [h] with a h k hk₁ hk₂ m hm p hp hd hg
  obtain ⟨h₁,h₂,⟨B,h₃,h₄,h₅,h₆⟩,h₇⟩ := h k hk₁ hk₂
  exact projective_bound h₁ h₂ h₃ h₄ h₅ h₆ h₇ hm hp hd hg

end
end ZilberPink.Precision.DiskObstruction

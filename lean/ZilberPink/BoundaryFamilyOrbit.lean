import ZilberPink.BoundaryPositivityFamily
import ZilberPink.HodgeResidueGauge

/-! A single cyclic cover turns the normalized logarithmic model
into a rational nilpotent pencil. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates HodgeMinors WeightEstimate NormedSpace
open scoped Topology
noncomputable section

variable {r : ℕ} {T : RationalChange r} (D : Residue.Data T.l)

open scoped Matrix.Norms.Frobenius in
theorem nilpotent_fixed (σ : ℂ ≃+* ℂ) : σ.mapMatrix D.N = D.N := by
  obtain ⟨n,hn⟩ := D.nilp
  have h (z : ℂ) : phase D.N z = ∑ t ∈ Finset.range (n+2), (t.factorial:ℂ)⁻¹ • (z^t • D.N^t) := by
    rw [phase,exp_eq_tsum ℂ]
    simp only [smul_pow]
    apply tsum_eq_sum
    intro i hi
    rw [pow_eq_zero_of_le (by have := mt Finset.mem_range.mpr hi;omega : n ≤ i) hn,smul_zero,smul_zero]
  have ht : σ.mapMatrix T.l = T.l := by
    ext i j
    obtain ⟨q,hq⟩ := T.l_rat i j
    change σ (T.l i j) = T.l i j
    rw [←hq,map_ratCast]
  ext i j
  let p : Polynomial ℂ := ∑ t ∈ Finset.range (n+2), Polynomial.monomial t ((t.factorial:ℂ)⁻¹ * (D.N^t) i j)
  have hp (z : ℂ) : p.eval z = phase D.N z i j := by
    simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_monomial,h,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hu : p.map σ.toRingHom = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (infinite_range_of_injective (Nat.cast_injective : Function.Injective (fun n : ℕ => (n:ℂ)))).mono
    rintro _ ⟨k,rfl⟩
    have he : phase D.N (k:ℂ) = (T.l^D.m)^k := by
      rw [←mul_one (k:ℂ),Residue.phase_multiple,phase,one_smul,D.pow_exp]
    have hf : σ.mapMatrix ((T.l^D.m)^k) = (T.l^D.m)^k := by rw [map_pow,map_pow,ht]
    change (p.map σ.toRingHom).eval (k:ℂ) = p.eval (k:ℂ)
    have hw := Polynomial.eval₂_at_apply (p:=p) σ.toRingHom (k:ℂ)
    rw [map_natCast,←Polynomial.eval_map] at hw
    rw [hw,hp,he]
    exact congrArg (fun M : Mat r => M i j) hf
  have h₁ : p.coeff 1 = D.N i j := by
    simp [p,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  change σ.toRingHom (D.N i j) = D.N i j
  rw [←h₁,←Polynomial.coeff_map,hu]

open scoped Matrix.Norms.Elementwise
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r} {k : ℝ}

theorem ramified_pencil (h : Residue.Puncture w a Q H k D) :
    ∃ P : LogPencil w a Q, P.N = -D.N ∧ (∀ σ : ℂ ≃+* ℂ, σ.mapMatrix P.N = P.N) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ p, step a (P.A t) p = step a ((D.P t)⁻¹ * Residue.frame D H k (t^D.m)) p := by
  obtain ⟨F,hF,h₀,hf⟩ := h.ramified.extension
  have he (z : ℂ) : phase (-D.N) z = phase D.N (-z) := by simp [phase]
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ p, step a (F t) p =
      step a (phase D.N (logCoord t) * diskFrame H k D.m t) p := by
    filter_upwards [hf] with t ht p
    have hk := BoundaryPositivity.mul_steps (phase D.N (logCoord t)) ht.2 p
    rwa [←mul_assoc,←phase_add,add_neg_cancel,phase,zero_smul,exp_zero,one_mul] at hk
  have hbranch : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t →
      ∀ p, step a (phase (-D.N) z * F t) p = step a (normalized H k D.m z) p := by
    filter_upwards [hh,eventually_disk] with t ht hn z hz p
    rw [he,BoundaryPositivity.mul_steps _ ht,←h.ramified.every_branch hn.1 hn.2.le hz,←mul_assoc,phase_neg_mul,one_mul]
  let P : LogPencil w a Q := ⟨-D.N,D.nilp.neg,F,hF,h₀,_,
    h.ramified.normalized_shift (nilpotent_fixed D (starRingAut (R:=ℂ))),hbranch⟩
  refine ⟨P,rfl,fun σ => by change σ.mapMatrix (-D.N) = _;rw [map_neg,nilpotent_fixed],?_⟩
  filter_upwards [hh,eventually_disk] with t ht hn p
  rw [h.frame_power hn.1 hn.2.le,mul_assoc,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (D.P_det hn.1))]
  exact ht p

end
end ZilberPink.Fuchsian.BoundaryFamily

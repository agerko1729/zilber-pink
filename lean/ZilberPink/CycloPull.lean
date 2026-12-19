import ZilberPink.CycloScaled

/-!
# Transfer of a specialized factorization to a power pullback
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} {F G H : Polynomial (Polynomial E)} {k n D : ℕ} {ζ ξ : ℂ}

def pull (F : Polynomial (Polynomial E)) (k : ℕ) := F.map (compRingHom (X^k))

theorem atValue_pull (F : Polynomial (Polynomial E)) (k : ℕ) (ξ : ℂ) :
    atValue (pull F k) ξ = atValue F (ξ^k) := by
  ext i
  simp only [atValue,pull,coeff_map]
  change ((F.coeff i).comp (X^k)).eval₂ (algebraMap E ℂ) ξ = _
  rw [eval₂_comp,eval₂_pow,eval₂_X]
  rfl

theorem Width.product (hf : Width n F) (hg : Width D G) : Width (n+D) (F*G) := by
  intro i
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le_of_le (hf _) (hg _)

theorem Width.scaled (hf : Width D F) (n k : ℕ) : Width (n+D*k) (C (X^n)*pull F k) := by
  intro i
  rw [coeff_C_mul,pull,coeff_map]
  apply natDegree_mul_le_of_le (natDegree_X_pow _).le
  change ((F.coeff i).comp (X^k)).natDegree ≤ _
  exact natDegree_comp_le.trans (Nat.mul_le_mul (hf _) (natDegree_X_pow _).le)

theorem lift_product (hw : Width D F) (hξ : ξ^k = ζ)
    (hd : 4*n+D*k < (minpoly E ξ).natDegree) (hG : Width (2*n) G) (hH : Width (2*n) H)
    {g h : Polynomial ℂ} (hg : atValue G ξ = C (ξ^n)*g) (hh : atValue H ξ = C (ξ^n)*h)
    (he : g*h = atValue F ζ) : G*H = C (X^(2*n))*pull F k := by
  have e : atValue (G*H) ξ = atValue (C (X^(2*n))*pull F k) ξ := by
    simp only [atValue,Polynomial.map_mul,Polynomial.map_C]
    change atValue G ξ * atValue H ξ = C ((X^(2*n)).eval₂ (algebraMap E ℂ) ξ) * atValue (pull F k) ξ
    rw [hg,hh,mul_mul_mul_comm,he,← C_mul,← pow_add,eval₂_pow,eval₂_X,atValue_pull,hξ,two_mul]
  apply Polynomial.ext
  intro j
  apply bounded_eval_inj ((hG.product hH j).trans (by omega)) ((hw.scaled (2*n) k j).trans (by omega)) hd
  have h := congrArg (fun q : Polynomial ℂ => q.coeff j) e
  simp only [atValue,coeff_map] at h
  exact h

theorem no_factor (hm : F.Monic) (hi : Irreducible (pull F k)) (hw : Width D F)
    (hξ : ξ^k = ζ) (hd : 4*n+D*k < (minpoly E ξ).natDegree)
    {S : Finset ℕ} (hc : ∀ i ∈ S, ∃ j ≤ 2*n, ξ^n*ζ^i = ξ^j)
    {g h : Polynomial ℂ} (hg : ∀ i, g.coeff i ∈ powers E ζ S) (hh : ∀ i, h.coeff i ∈ powers E ζ S)
    (hg' : 0 < g.natDegree) (hh' : 0 < h.natDegree) (he : g*h = atValue F ζ) : False := by
  obtain ⟨G,hG,hG',heG⟩ := scaled_factor hc hg
  obtain ⟨H,hH,hH',heH⟩ := scaled_factor hc hh
  have e := lift_product hw hξ hd hG' hH' heG heH he
  have hne : G*H ≠ 0 := by rw [e]; exact mul_ne_zero (by simp) hi.ne_zero
  have hmn : g*h ≠ 0 := he.trans_ne (hm.map _).ne_zero
  have hdeg : (pull F k).natDegree = g.natDegree+h.natDegree := by
    rw [← natDegree_mul (left_ne_zero_of_mul hmn) (right_ne_zero_of_mul hmn),he,pull,atValue,hm.natDegree_map,hm.natDegree_map]
  have hv : pull F k ∣ G*H := by rw [e]; exact dvd_mul_left _ _
  rcases hi.prime.dvd_mul.mp hv with h|h
  · have hb := natDegree_le_of_dvd h (left_ne_zero_of_mul hne)
    omega
  have hb := natDegree_le_of_dvd h (right_ne_zero_of_mul hne)
  omega

end
end ZilberPink.CycloSpecialization

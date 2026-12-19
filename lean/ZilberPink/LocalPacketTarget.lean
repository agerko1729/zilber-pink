import ZilberPink.LocalPacketEisenstein
import ZilberPink.LocalPacketRounding

/-!
# A rounded polynomial in a specified congruence class

All coefficients except the prescribed offset in
the constant term belong to the Gaussian integers.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

variable {E : Type} [Field E]

def gaussianPoly (J : 𝓞 E) (q r : Polynomial ℤ) : Polynomial (𝓞 E) :=
  q.map (Int.castRingHom _) + C J * r.map (Int.castRingHom _)

theorem gaussianPoly_degree (J : 𝓞 E) (q r : Polynomial ℤ) :
    (gaussianPoly J q r).natDegree ≤ max q.natDegree r.natDegree :=
  (natDegree_add_le _ _).trans (max_le_max natDegree_map_le ((natDegree_C_mul_le _ _).trans natDegree_map_le))

theorem gaussianPoly_map (J : 𝓞 E) (q r : Polynomial ℤ) (φ : 𝓞 E →+* ℂ) :
    (gaussianPoly J q r).map φ = poly q + C (φ J)*poly r := by
  simp only [gaussianPoly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,
    Subsingleton.elim (φ.comp (Int.castRingHom _)) (Int.castRingHom ℂ)]

theorem perturb_map (φ : 𝓞 E →+* ℂ) (m : ℕ) (c : 𝓞 E) (k : ℕ) (q : Polynomial (𝓞 E)) :
    (perturb m c k q).map φ = X^m + (C (φ c) + C (k:ℂ)^2 * q.map φ) := by
  rw [perturb,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_add,
    Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,map_natCast]

private theorem scale_bound {u : Polynomial ℂ} (h : ∀ i, ‖u.coeff i‖ ≤ 2) (k : ℕ) (i : ℕ) :
    ‖(C (k:ℂ)^2*u).coeff i‖ ≤ 2*(k:ℝ)^2 := by
  rw [← C_pow,coeff_C_mul,norm_mul,norm_pow,Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem exists_perturbation (φ : 𝓞 E →+* ℂ) {J : 𝓞 E} (hJ : φ J = Complex.I)
    {t : ℂ} {m : ℕ} {f g : Polynomial ℤ} (hc : IsCoprime (realPoly f) (realPoly g))
    (hg : g.natDegree ≠ 0) (hm : f.natDegree + g.natDegree ≤ m) (B : ℝ) (c : 𝓞 E) {k : ℕ} (hk : 0 < k) :
    ∃ (q r : Polynomial ℤ) (a b : Polynomial ℂ), (gaussianPoly J q r).natDegree < m+2 ∧
      a.natDegree + f.natDegree < m+2 ∧ b.natDegree + g.natDegree < m+2 ∧
      (∀ i, ‖a.coeff i‖ ≤ 2*(k:ℝ)^2) ∧ (∀ i, ‖b.coeff i‖ ≤ 2*(k:ℝ)^2) ∧
      (perturb (m+2) c k (gaussianPoly J q r)).map φ =
        lifted (quad t) * X^m + (a*poly f + b*poly g) - C (B:ℂ) * lifted (quad t) := by
  obtain ⟨p,s,hp,hs,he⟩ := exists_two_targets (t:=t) (m:=m) (by omega) B (φ c) hk
  obtain ⟨q,r,a,b,hq,hr,ha,hb,ha',hb',he'⟩ := exists_mixed hc hg (by omega) hp hs
  let W := fun u : Polynomial ℂ => C (k:ℂ)^2 * u
  have hd (u : Polynomial ℂ) : (W u).natDegree ≤ u.natDegree := by
    unfold W
    rw [← C_pow]
    exact natDegree_C_mul_le _ _
  refine ⟨q,r,W a,W b,(gaussianPoly_degree _ _ _).trans_lt (max_lt hq hr),
    (Nat.add_le_add_right (hd a) _).trans_lt ha,(Nat.add_le_add_right (hd b) _).trans_lt hb,
    scale_bound ha' k,scale_bound hb' k,?_⟩
  rw [perturb_map,gaussianPoly_map,hJ,he']
  unfold W
  linear_combination he

end
end ZilberPink.Precision.LineApprox.LocalPacket

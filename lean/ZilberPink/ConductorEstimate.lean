import ZilberPink.ClusterPower

/-!
# Mahler estimates over all embeddings of a pencil
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

variable {E : Type} [Field E] {m k : ℕ} {t : ℂ} {A : ℝ}
    {J c : 𝓞 E} {q s f : Polynomial ℤ}

theorem family_bound (h : Majorant m t A) (φ : 𝓞 E →+* ℂ) (hJ : J^2 = -1) (hJ' : φ J = Complex.I)
    (hc : ‖φ c‖ ≤ A) (hd : (gaussianPoly J q s).natDegree < m) (hf : f.natDegree < m)
    (hb : ∀ u : ℂ, ‖u‖ ≤ 1 → Bounds A 15 ((perturb m c k (gaussianPoly J q s)).map φ-C u*poly f))
    (ψ : 𝓞 E →+* ℂ) (hc' : ‖ψ c‖ ≤ A) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    ((perturb m c k (gaussianPoly J q s)).map ψ-C u*poly f).mahlerMeasure ≤ A^17 := by
  let Q := perturb m c k (gaussianPoly J q s)
  let p := Q.map ψ-C u*poly f
  have hQ : Q.natDegree = m := perturb_degree hd
  have hp : p.natDegree < m+1 := by
    apply Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · exact natDegree_map_le.trans_eq hQ
    exact (natDegree_C_mul_le _ _).trans ((degree_poly f).le.trans hf.le)
  have h₀ : Bounds A 15 (Q.map φ) := by simpa only [C_0,zero_mul,sub_zero] using hb 0 (by simp)
  have h₁ : Bounds A 15 (Q.map φ-poly f) := by simpa only [C_1,one_mul] using hb 1 (by simp)
  have hh (i : ℕ) : ‖(poly f).coeff i‖ ≤ 2*A^15 := by
    have he := norm_sub_le ((Q.map φ).coeff i) ((Q.map φ-poly f).coeff i)
    rw [← coeff_sub,sub_sub_cancel] at he
    linarith [h₀ i,h₁ i]
  have hA : A ≤ A^15 := le_self_pow₀ h.one (by decide)
  have hB : 5*A^15 ≤ A^16 := by
    rw [pow_succ' A 15]
    exact mul_le_mul_of_nonneg_right (by linarith [h.large]) (pow_nonneg h.pos.le _)
  have hj (i : ℕ) : ‖p.coeff i‖ ≤ A^16 := by
    have he := conjugate_bound (c:=c) hJ φ hJ' ψ q s m k i
    change ‖(Q.map ψ).coeff i‖ ≤ ‖(Q.map φ).coeff i‖ + ‖φ c‖ + ‖ψ c‖ at he
    unfold p
    rw [coeff_sub,coeff_C_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have ht := mul_le_of_le_one_left (norm_nonneg ((poly f).coeff i)) hu
    linarith [hh i,h₀ i]
  calc
    _ ≤ p.sum (fun _ a => ‖a‖) := mahlerMeasure_le_sum_norm_coeff _
    _ = ∑ i ∈ Finset.range (m+1), ‖p.coeff i‖ := sum_over_range' _ (by simp) _ hp
    _ ≤ ∑ _ ∈ Finset.range (m+1), A^16 := Finset.sum_le_sum fun i _ => hj i
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add_one,pow_succ' A 16]
      exact mul_le_mul_of_nonneg_right h.degree (pow_nonneg h.pos.le _)

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster

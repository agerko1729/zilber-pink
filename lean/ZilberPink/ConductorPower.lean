import ZilberPink.ClusterPower

/-!
# Perturbing the cluster equation by a second parameter

A single rounded polynomial has a band estimate
throughout the closed unit disk of parameters.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

variable {m N : ℕ} {t : ℂ} {r A : ℝ} {E : Type} [Field E] {k : ℕ} {J c : 𝓞 E}
    (φ : 𝓞 E →+* ℂ) (hJ : φ J = Complex.I)


include hJ in
theorem Data.round_pencil (h : Data m t r A) (hn : 0 < N) (hk : 0 < k) (hk' : 2*(k:ℝ)^2+1 ≤ A^N) :
    ∃ q s f : Polynomial ℤ, let M := (m+2)*N
      let p := (perturb M c k (gaussianPoly J q s)).map φ
      (gaussianPoly J q s).natDegree < M ∧ f ≠ 0 ∧ f.natDegree < M ∧
        ∀ u : ℂ, ‖u‖ ≤ 1 → Band (p-C u*poly f) t r (A^12) N ∧ Bounds (A^N) 15 (p-C u*poly f) := by
  obtain ⟨hr,hr',h,h₂,f,g,hc,hg,hd,hf',hg'⟩ := h
  let M := (m+2)*N
  let B := A^N
  let Q := model m N t B
  have hQ : IsMonicOfDegree Q M := ⟨(model_degree m N hn t B).2,(model_degree m N hn t B).1⟩
  have hm : 0 < M := Nat.mul_pos (by omega) hn
  have h₁ : IsCoprime (realPoly (f^N)) (realPoly (g^N)) := by
    unfold realPoly
    rw [Polynomial.map_pow,Polynomial.map_pow]
    exact hc.pow_left.pow_right
  have hg₁ : (g^N).natDegree ≠ 0 := by rw [natDegree_pow]; exact mul_ne_zero hn.ne' hg
  have hd₁ : (f^N).natDegree+(g^N).natDegree < M := by
    rw [natDegree_pow,natDegree_pow,← mul_add,mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hn
  obtain ⟨q,s,a,b,hp,ha,hb,ha',hb',he⟩ := round_lower (c:=c) φ hJ h₁ hg₁ hd₁ hk (Q-X^M)
    (hQ.natDegree_sub_X_pow hm.ne')
  let p := (perturb M c k (gaussianPoly J q s)).map φ
  have he' : p = model m N t (A^N)+(a*(poly f)^N+b*(poly g)^N) := by
    change p = _ at he
    rw [show X^M+(Q-X^M) = Q by abel] at he
    simpa only [poly,Polynomial.map_pow] using he
  have hn' : g^N ≠ 0 := by intro h; simp [h] at hg₁
  have hdeg : p.natDegree = M := ((perturb_monic hp).natDegree_map _).trans (perturb_degree hp)
  refine ⟨q,s,g^N,hp,hn',by omega,fun u hu => ?_⟩
  let v := p-C u*poly (g^N)
  have ea : ErrorTerm m N A a := ⟨ha.le,fun i => by rw [pow_one]; linarith [ha' i]⟩
  have eb : ErrorTerm m N A (b - C u) := by
    refine ⟨(natDegree_sub_le _ _).trans (max_le hb.le (by simp)),fun i => ?_⟩
    have hC : ‖(C u).coeff i‖ ≤ 1 := by rw [coeff_C]; split <;> simp [hu]
    rw [pow_one,coeff_sub]
    exact (norm_sub_le _ _).trans (by linarith [hb' i])
  have hlt : (C u*poly (g^N)).natDegree < p.natDegree := by
    apply (natDegree_C_mul_le _ _).trans_lt
    rw [degree_poly,hdeg]
    omega
  have hv : v.natDegree = M := (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hdeg
  have he : v = model m N t (A^N)+(a*(poly f)^N+(b-C u)*(poly g)^N) := by
    unfold v
    rw [he',show poly (g^N) = (poly g)^N from Polynomial.map_pow _ _]
    ring
  exact ⟨band h hn hf' hg' ea eb he hr',coefficients hv h.one h₂ (disk h hn hf' hg' ea eb he)⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster

import ZilberPink.ClusterData
import ZilberPink.ClusterCoefficients
import ZilberPink.ClusterTarget
import ZilberPink.LocalPacketConjugates
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Rounding a high power in a coprime basis

The multiplicity can absorb any prescribed
finite collection of coefficient norms.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

variable {m N : ℕ} {t : ℂ} {r A : ℝ} {E : Type} [Field E] {k : ℕ} {J c : 𝓞 E}
    (φ : 𝓞 E →+* ℂ) (hJ : φ J = Complex.I)

include hJ in
theorem Data.round (h : Data m t r A) (hn : 0 < N) (hk : 0 < k) (hk' : 2*(k:ℝ)^2 ≤ A^N) :
    ∃ q s : Polynomial ℤ, let M := (m+2)*N
      let p := (perturb M c k (gaussianPoly J q s)).map φ
      (gaussianPoly J q s).natDegree < M ∧ Band p t r (A^12) N ∧ Bounds (A^N) 15 p := by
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
  have ea : ErrorTerm m N A a := ⟨ha.le,fun i => by rw [pow_one]; exact (ha' i).trans hk'⟩
  have eb : ErrorTerm m N A b := ⟨hb.le,fun i => by rw [pow_one]; exact (hb' i).trans hk'⟩
  have hdeg : p.natDegree = M := ((perturb_monic hp).natDegree_map _).trans (perturb_degree hp)
  exact ⟨q,s,hp,band h hn hf' hg' ea eb he' hr',
    coefficients hdeg h.one h₂ (disk h hn hf' hg' ea eb he')⟩

include hJ in
theorem Data.measured (h : Data m t r A) (hn : 0 < N) (hk : 0 < k) (hk' : 2*(k:ℝ)^2 ≤ A^N)
    (hj : J^2 = -1) (hc : ‖φ c‖ ≤ A^N) (hc' : ∀ σ : E →+* ℂ, ‖coeffMap σ c‖ ≤ A^N) :
    ∃ s : Polynomial (𝓞 E), let M := (m+2)*N
      s.natDegree < M ∧ Band ((perturb M c k s).map φ) t r (A^12) N ∧
        Measures (perturb M c k s) ((A^N)^17) := by
  obtain ⟨q,s,hd,hb,hv⟩ := h.round (c:=c) φ hJ hn hk hk'
  have hM : 2 ≤ (m+2)*N := (show 2 ≤ m+2 by omega).trans (Nat.le_mul_of_pos_right _ hn)
  obtain ⟨d,he⟩ : ∃ d, (m+2)*N = d+2 := ⟨(m+2)*N-2,by omega⟩
  have hA := times h.2.2.1 hn
  refine ⟨gaussianPoly J q s,hd,hb,?_⟩
  rw [he] at hd hv hA ⊢
  exact measures_perturb hj φ hJ hA hd hc hc' hv

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster

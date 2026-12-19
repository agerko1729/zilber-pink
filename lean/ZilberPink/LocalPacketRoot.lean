import ZilberPink.LocalPacketConjugates
import ZilberPink.KummerTwoRoots

/-!
# Finding a nearby Eisenstein root over a number field
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

variable {E : Type} [Field E] {m k : ℕ} {A δ : ℝ} {t : ℂ} (h : Majorant (m+2) t A)
    (φ : E →+* ℂ) {J c : 𝓞 E} (hJ : J^2 = -1) (hi : coeffMap φ J = Complex.I)
    (hC : ∀ σ : E →+* ℂ, ‖coeffMap σ c‖ ≤ A) (hk : 0 < k) (hK : 2*(k:ℝ)^2 ≤ A)
include h hJ hi hC hk hK

theorem exists_rounded_root {f g : Polynomial ℤ}
    (hc : IsCoprime (realPoly f) (realPoly g)) (hg : g.natDegree ≠ 0)
    (hm : f.natDegree + g.natDegree ≤ m) (hf' : Bounds A 1 (poly f)) (hg' : Bounds A 1 (poly g))
    (hfz : ∃ z, (poly f).eval z = 0 ∧ ‖t-z‖ ≤ δ) (hgz : ∃ z, (poly g).eval z = 0 ∧ ‖t-z‖ ≤ δ)
    {r : ℝ} (hr : 0 < r) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (he : A^10*δ < r^2) :
    ∃ (q : Polynomial (𝓞 E)) (z : ℂ), q.natDegree < m+2 ∧ Measures (perturb (m+2) c k q) (A^17) ∧
      ((perturb (m+2) c k q).map (coeffMap φ)).eval z = 0 ∧ ‖t-z‖ < r := by
  obtain ⟨q,s,a,b,hq,ha,hb,ha',hb',hp⟩ := exists_perturbation (t:=t) (coeffMap φ) hi hc hg hm (A^12) c hk
  have h₄ : 2*(k:ℝ)^2 ≤ A^1 := by simpa using hK
  obtain ⟨hp',hB,heval⟩ := rounding_bounds h hf' hg' (fun i => (ha' i).trans h₄) (fun i => (hb' i).trans h₄) ha hb
  let Q := (perturb (m+2) c k (gaussianPoly J q s)).map (coeffMap φ)
  have hsecond : 1 ≤ ‖Q.derivative.derivative.eval t‖ := by unfold Q; rw [hp]; exact large_second h hp' hB
  have hQ : Bounds A 15 Q := by unfold Q; rw [hp]; exact perturbed_bounds h hB
  have hmon : (perturb (m+2) c k (gaussianPoly J q s)).Monic := perturb_monic hq
  have hqd : Q.natDegree = m+2 := (hmon.natDegree_map _).trans (perturb_degree hq)
  have hqn : Q ≠ 0 := (hmon.map _).ne_zero
  have hev : ‖Q.eval t‖ ≤ A^3 * (A^4 * δ + A^4 * δ) := by
    unfold Q
    rw [hp,eval_sub,eval_mul,quad_eval,mul_zero,sub_zero]
    refine heval.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h.pos.le _))
    exact add_le_add (eval_near h hf' (by omega) hfz hd') (eval_near h hg' (by omega) hgz hd')
  have hh : (Q.natDegree:ℝ)^2 * ‖Q.eval t‖ < r^2 * ‖Q.derivative.derivative.eval t‖ := by
    rw [hqd]
    exact ((mul_le_mul_of_nonneg_left hev (sq_nonneg _)).trans (norm_bound h hd)).trans_lt
      (he.trans_le (le_mul_of_one_le_right (sq_nonneg r) hsecond))
  obtain ⟨z,hz,ht⟩ := root_of_second hr.le hqn hh
  exact ⟨_,z,hq,measures_perturb hJ (coeffMap φ) hi h hq (hC φ) hC hQ,hz,ht⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket

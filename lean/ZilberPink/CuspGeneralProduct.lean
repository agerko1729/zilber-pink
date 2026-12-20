import ZilberPink.CuspGeneralLower
import ZilberPink.CuspGeneralPair
import ZilberPink.CuspBranchesProduct

/-!
# Estimates for a finite collection of algebraic slopes
-/

namespace ZilberPink.Legendre.CuspGeneral

open Filter CM Delta Set CuspBalance CuspBranches RatioLog
open scoped Topology
noncomputable section

private theorem upgrade {A a : ℝ} {x : ℂ} {n p : ℕ} (hA : 0 ≤ A)
    (h : a ≤ A*(n:ℝ)^p*‖x‖) : a ≤ A*rate n^p*‖x‖ := by
  refine h.trans ?_
  gcongr
  exact le_rate n

variable {I : Type} [Fintype I]

variable {d e : I → ℕ} (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
variable {u : I → ℂ} (hU : ∀ i, u i ≠ 0) (hA : ∀ i, IsAlgebraic ℚ (u i))
include hd he hU hA

theorem gap_product :
    ∃ (B : ℕ) (K : ℝ), 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : ℂ, Dominant n x y →
      ¬ Matched B (jInvariant x) (jInvariant y) →
      (∏ i, max (size (jInvariant x)^d i) (size (jInvariant y)^e i)) ≤
        K*rate n^Fintype.card I * ‖product d e u (jInvariant x) (jInvariant y)‖ := by
  choose K hK hk using fun i => gap_factor (hd i) (he i) (hU i) (hA i)
  let B := Finset.univ.sup fun i => limitDet (d i) (e i)
  refine ⟨B,∏ i, K i,Finset.prod_pos (fun i _ => hK i),?_⟩
  filter_upwards [eventually_all.mpr hk] with n hn x y hxy hm
  have h (i : I) := hn i x y hxy (fun h =>
    hm (h.mono (Finset.le_sup (f:=fun i => limitDet (d i) (e i)) (Finset.mem_univ i))))
  have hx := size_pos (jInvariant x)
  have hh := Finset.prod_le_prod (s:=Finset.univ)
    (fun i _ => (pow_nonneg hx.le (d i)).trans (le_max_left ..)) (fun i _ => h i)
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,product,norm_prod] using hh

omit hd he hU hA in
private theorem combine {a b c x y z A B C n : ℝ} {p q r : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : a ≤ A*n^p*x) (hv : b ≤ B*n^q*y) (hw : c ≤ C*n^r*z) :
    a*b*c ≤ (A*B*C)*n^(p+q+r)*(x*y*z) := by
  calc
    _ ≤ (A*n^p*x)*(B*n^q*y)*(C*n^r*z) := mul_le_mul (mul_le_mul hu hv hb (ha.trans hu)) hw hc
      (mul_nonneg (ha.trans hu) (hb.trans hv))
    _ = _ := by rw [pow_add,pow_add]; ring

theorem gap_axes {P Q : Polynomial ℂ} (hP : Axis P) (hQ : Axis Q) :
    ∃ (B : ℕ) (K : ℝ) (k : ℕ), 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : ℂ, Dominant n x y →
      B < discIndex x → B < discIndex y → ¬ Matched B (jInvariant x) (jInvariant y) →
        envelope d e P.natDegree Q.natDegree (size (jInvariant x)) (size (jInvariant y)) ≤
          K*rate n^k*‖P.eval (jInvariant x) * Q.eval (jInvariant y) * product d e u (jInvariant x) (jInvariant y)‖ := by
  obtain ⟨B,K,hK,hg⟩ := gap_product hd he hU hA
  obtain ⟨A,D,hD,hx⟩ := hP.bound
  obtain ⟨C,E,hE,hy⟩ := hQ.bound
  refine ⟨max (max A C) B,D*E*K,6*P.natDegree + 6*Q.natDegree + Fintype.card I,by positivity,?_⟩
  filter_upwards [hg] with n hg x y hxy h₁ h₂ hn
  have hx' := hx x hxy.1 n (by omega) hxy.2.2.1
  have hy' := hy y hxy.2.1 n (by omega) hxy.2.2.2.1
  have hg' := hg x y hxy (fun h => hn (h.mono (le_max_right ..)))
  have hX := size_pos (jInvariant x)
  have hY := size_pos (jInvariant y)
  rw [envelope,norm_mul,norm_mul]
  exact combine (by positivity) (by positivity)
    (Finset.prod_nonneg (fun i _ => (pow_nonneg hX.le (d i)).trans (le_max_left ..))) (upgrade hD.le hx') (upgrade hE.le hy') hg'

end
end ZilberPink.Legendre.CuspGeneral

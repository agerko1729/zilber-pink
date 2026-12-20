import ZilberPink.CuspBranchesPair
import ZilberPink.CuspBranchesAxis

/-!
# Lower bounds for products of cusp factors on CM pairs
-/

namespace ZilberPink.Legendre.CuspBranches

open Filter CM Delta Set CuspBalance
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I]

def product (d e : I → ℕ) (u : I → ℂ) (x y : ℂ) := ∏ i, (x^d i - u i*y^e i)

variable {d e : I → ℕ} (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
include hd he

theorem gap_product :
    ∃ (B : ℕ) (K : ℝ), 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : ℂ, Dominant n x y →
      ¬ Matched B (jInvariant x) (jInvariant y) → ∀ u : I → ℂ, (∀ i, ‖u i‖ = 1) →
      (∏ i, max (size (jInvariant x)^d i) (size (jInvariant y)^e i)) ≤
        K*(n:ℝ)^Fintype.card I * ‖product d e u (jInvariant x) (jInvariant y)‖ := by
  choose K hK hk using fun i => gap_factor (hd i) (he i)
  let B := Finset.univ.sup fun i => limitDet (d i) (e i)
  refine ⟨B,∏ i, K i,Finset.prod_pos (fun i _ => hK i),?_⟩
  filter_upwards [eventually_all.mpr hk] with n hn x y hxy hm u hu
  have h (i : I) := hn i x y hxy (fun h =>
    hm (h.mono (Finset.le_sup (f:=fun i => limitDet (d i) (e i)) (Finset.mem_univ i)))) (u i) (hu i)
  have hx := size_pos (jInvariant x)
  have hh := Finset.prod_le_prod (s:=Finset.univ)
    (fun i _ => (pow_nonneg hx.le (d i)).trans (le_max_left ..)) (fun i _ => h i)
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,product,norm_prod] using hh

omit hd he in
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
      ∀ u : I → ℂ, (∀ i, ‖u i‖ = 1) →
        envelope d e P.natDegree Q.natDegree (size (jInvariant x)) (size (jInvariant y)) ≤
          K*(n:ℝ)^k*‖P.eval (jInvariant x) * Q.eval (jInvariant y) * product d e u (jInvariant x) (jInvariant y)‖ := by
  obtain ⟨B,K,hK,hg⟩ := gap_product hd he
  obtain ⟨A,D,hD,hx⟩ := hP.bound
  obtain ⟨C,E,hE,hy⟩ := hQ.bound
  refine ⟨max (max A C) B,D*E*K,6*P.natDegree + 6*Q.natDegree + Fintype.card I,by positivity,?_⟩
  filter_upwards [hg] with n hg x y hxy h₁ h₂ hn u hu
  have hx' := hx x hxy.1 n (by omega) hxy.2.2.1
  have hy' := hy y hxy.2.1 n (by omega) hxy.2.2.2.1
  have hg' := hg x y hxy (fun h => hn (h.mono (le_max_right ..))) u hu
  have hX := size_pos (jInvariant x)
  have hY := size_pos (jInvariant y)
  rw [envelope,norm_mul,norm_mul]
  exact combine (by positivity) (by positivity)
    (Finset.prod_nonneg (fun i _ => (pow_nonneg hX.le (d i)).trans (le_max_left ..))) hx' hy' hg'

end
end ZilberPink.Legendre.CuspBranches

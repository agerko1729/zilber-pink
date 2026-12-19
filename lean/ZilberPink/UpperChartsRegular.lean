import ZilberPink.RegularDerivative
import ZilberPink.RegularMatrix

/-!
# The differential of a rational function in the base coordinates
-/

namespace ZilberPink.Coordinates.RegularOverAlgebraics

open Filter MvPolynomial Specialization
open scoped Topology

local notation "K" => algebraicClosure ℚ ℂ

variable {n d : ℕ} {g : Vec d → Vec n} {f : Vec d → ℂ}

theorem integerConstant (m : ℤ) : RegularOverAlgebraics g (fun _ => (m : ℂ)) := by
  refine (polynomial (z := g) (C (m : K))).congr (.of_forall fun t => ?_)
  change eval₂ (algebraMap K ℂ) (g t) (C (m : K)) = (m : ℂ)
  rw [eval₂_C,map_intCast]

theorem negative (hf : RegularOverAlgebraics g f) : RegularOverAlgebraics g (fun t => -f t) := by
  simpa using (integerConstant (-1)).mul hf

theorem coframe (hf : RegularOverAlgebraics g f) (hg : AnalyticAt ℂ g 0) :
    ∃ β : Vec d → Vec n, (∀ i, RegularOverAlgebraics g (fun t => β t i)) ∧
      ∀ᶠ t in 𝓝 0, ∀ v, fderiv ℂ f t v = ∑ i, fderiv ℂ g t v i * β t i := by
  let P := fun (p : MvPolynomial (Fin n) K) t => value (g t) p
  have hP (p : MvPolynomial (Fin n) K) : RegularOverAlgebraics g (P p) := polynomial p
  have ha := hf.analyticAt hg
  have hn := hf.negative
  obtain ⟨p,q,h⟩ := hf
  have hq : ∀ᶠ t in 𝓝 (0 : Vec d), P q t ≠ 0 := h.mono fun _ ht => ht.1
  have he : (fun t => f t * P q t) =ᶠ[𝓝 0] P p := h.mono fun _ ht => (eq_div_iff ht.1).mp ht.2
  let β := fun t i => (P (pderiv i p) t + -f t * P (pderiv i q) t) * (P q t)⁻¹
  refine ⟨β,fun i => ((hP _).add (hn.mul (hP _))).mul ((hP q).inv hg.continuousAt hq.self_of_nhds),?_⟩
  filter_upwards [ha.eventually_analyticAt,((hP q).analyticAt hg).eventually_analyticAt,
    hg.eventually_analyticAt,hq,he.eventuallyEq_nhds] with t ht ht' hgt hne he' v
  have hd (a : MvPolynomial (Fin n) K) :
      fderiv ℂ (P a) t v = ∑ i, P (pderiv i a) t * fderiv ℂ g t v i := by
    rw [show fderiv ℂ (P a) t v = _ from fderiv_value a hgt v]
    apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_apply hgt.differentiableAt]
    rfl
  have hm : f t * fderiv ℂ (P q) t v + P q t * fderiv ℂ f t v = fderiv ℂ (P p) t v := by
    have he'' := he'.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_fun_mul ht.differentiableAt ht'.differentiableAt] at he''
    exact DFunLike.congr_fun he'' v
  calc
    _ = (fderiv ℂ (P p) t v - f t * fderiv ℂ (P q) t v) * (P q t)⁻¹ := by
      rw [← hm,add_sub_cancel_left,mul_comm (P q t),mul_assoc,mul_inv_cancel₀ hne,mul_one]
    _ = _ := by
      rw [hd p,hd q,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold β
      ring

end ZilberPink.Coordinates.RegularOverAlgebraics

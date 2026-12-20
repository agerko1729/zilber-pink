import ZilberPink.GaugeRegularOps
import ZilberPink.PlaneVariationResidue

/-!
# Regular gauges are meromorphic at finite and infinite ends
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {F G : ℂ → Mat r} {p : ℂ}

theorem Regular.mero_comp (h : Regular P F) {f : ℂ → ℂ} (hf : MeromorphicAt f p)
    (he : ∀ᶠ z in 𝓝[≠] p, f z ∉ P) : MeromorphicAt (fun z => F (f z)) p := by
  obtain ⟨n,q,hq⟩ := h
  have ha (s : Polynomial ℂ) : MeromorphicAt (fun z => s.eval (f z)) p := by
    simp_rw [Polynomial.eval_eq_sum_range]
    exact MeromorphicAt.fun_sum fun k _ => (MeromorphicAt.const _ _).mul (hf.pow k)
  apply PlaneVariation.meromorphic_entries
  intro i j
  refine ((ha (q i j)).div ((ha (polePolynomial P)).pow n)).congr ?_
  filter_upwards [he] with z hz
  change _ / (polePolynomial P).eval (f z) ^ n = F (f z) i j
  rw [eval_polePolynomial,hq _ hz]

theorem eventually_off_inv (P : Finset ℂ) : ∀ᶠ z : ℂ in 𝓝[≠] 0, z⁻¹ ∉ P := by
  obtain ⟨R,hR⟩ := off_large P
  exact ((tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero).eventually
    (eventually_ge_atTop R)).mono fun z hz => hR _ hz

theorem Regular.mero (h : Regular P F) (p : ℂ) : MeromorphicAt F p :=
  h.mero_comp (MeromorphicAt.id p) (eventually_off P p)

theorem Regular.mero_infinity (h : Regular P F) : MeromorphicAt (fun z => F z⁻¹) 0 :=
  h.mero_comp (MeromorphicAt.id 0).inv (eventually_off_inv P)

theorem LogFrameAt.transfer {A B : ℂ → Mat r} (h : LogFrameAt A p) (hf : MeromorphicAt F p)
    (hg : MeromorphicAt G p) (hi : ∀ᶠ z in 𝓝[≠] p, G z * F z = 1)
    (hd : ∀ᶠ z in 𝓝[≠] p, HasDerivAt G (A z * G z - G z * B z) z) : LogFrameAt B p := by
  obtain ⟨C,T,K,hc,hc',ht⟩ := h
  refine ⟨fun z => C z * G z,T,K,meromorphic_product hc hg,(meromorphic_product hf hc').congr ?_,?_⟩
  · filter_upwards [hi] with z hz
    rw [Matrix.mul_inv_rev,Matrix.inv_eq_right_inv hz]
  filter_upwards [ht,hi,hd] with z h₁ h₂ h₃
  refine ⟨?_,?_,h₁.2.2⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero h₁.1 (Matrix.det_ne_zero_of_right_inverse h₂)
  apply (h₁.2.1.fun_mul h₃).congr_deriv
  simp only [sub_mul,mul_sub,mul_assoc]
  abel
end
end ZilberPink.Fuchsian

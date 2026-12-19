import ZilberPink.LegendreGraphSystem

/-!
# Comparing horizontal systems using conjugate initial values
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open OrbitDescent.Jet

namespace PlaneGraph

variable {I : Type} {x y : ℂ → I → ℂ} {σ : ArithmeticAut} {f g : ℂ → ℂ}

def partner (σ : ArithmeticAut) (T : Mat 2) (f g : ℂ → ℂ) : Mat 2 :=
  σ.toRingHom.mapMatrix (along T f 0) * (frame (g 0) (g 0))⁻¹

theorem partner_start (σ : ArithmeticAut) (T : Mat 2) (f : ℂ → ℂ) (hg : g 0 ∉ twice) :
    along (partner σ T f g) g 0 = σ.toRingHom.mapMatrix (along T f 0) := by
  rw [along,partner,mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_frame hg)),mul_one]

theorem partner_det (σ : ArithmeticAut) {T : Mat 2} (hT : T.det ≠ 0) (hf : f 0 ∉ twice) (hg : g 0 ∉ twice) :
    (partner σ T f g).det ≠ 0 := by
  rw [partner,Matrix.det_mul,← RingHom.map_det,along,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  exact mul_ne_zero ((map_ne_zero σ).mpr (mul_ne_zero hT (det_frame hf))) (inv_ne_zero (det_frame hg))

theorem along_pair (H : ConjugateODE σ.toRingEquiv x y) (h : RationalPair σ.toRingEquiv x y f g)
    (hf : f 0 ∉ twice) (hg : g 0 ∉ twice) (T : Mat 2) (i j : Fin 2) :
    GermPair σ (fun t => along T f t i j) (fun t => along (partner σ T f g) g t i j) := by
  let U := partner σ T f g
  obtain ⟨ha,hb⟩ := h.analytic H
  have ht := analytic_along T ha hf
  have hu := analytic_along U hb hg
  have hc := coefficient_pair H h hf hg
  have he : ConjugateDerivatives σ (along T f) (along U g) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k l
      cases n with
      | zero =>
        rw [iteratedDeriv_zero,iteratedDeriv_zero]
        exact congrArg (fun M : Mat 2 => M k l) (partner_start σ T f hg).symm
      | succ n =>
        rw [iteratedDeriv_succ',iteratedDeriv_succ',(equation_along T ha hf k l).iteratedDeriv_eq n,
          (equation_along U hb hg k l).iteratedDeriv_eq n]
        exact conjugate_product_order n ht hu (hc.analytic H).1 (hc.analytic H).2
          (fun m hm => ih m (Nat.lt_succ_of_le hm)) (fun m _ => hc.derivatives H m) k l
  exact ⟨ht i j,hu i j,fun n => he n i j⟩

end PlaneGraph
end
end ZilberPink.Legendre

import ZilberPink.PacketCurveFiber
import Mathlib.RingTheory.Polynomial.IntegralNormalization

/-!
# Avoiding exceptional leading coefficients at every point of a cluster
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

variable {n : ℕ} {E : CoeffField} {m N : ℕ} {S : Finset ℂ} {z t : ℂ}

theorem eval_aut (p : Polynomial E) (z : ℂ) (τ : ℂ ≃+* ℂ) (hτ : ∀ a : E, τ (a:ℂ) = a) :
    (view p).eval (τ z) = τ ((view p).eval z) := by
  unfold view
  rw [eval_map,eval_map,eval₂_eq_sum_range,eval₂_eq_sum_range,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul,map_pow,show τ (algebraMap E ℂ (p.coeff i)) = algebraMap E ℂ (p.coeff i) from hτ _]

theorem avoids (h : ConjugateSet E m N S) (hz : z ∈ S) {p : Polynomial E} (hp : p ≠ 0)
    (hd : p.natDegree < N) : (view p).eval z ≠ 0 := by
  intro hh
  have he (t : S) : (view p).eval t.val = 0 := by
    obtain ⟨τ,hτ,ht⟩ := h.orbit z hz t.val t.property
    rw [← ht,eval_aut _ _ τ hτ,hh,map_zero]
  have hd' : (view p).natDegree < Fintype.card S := by
    rw [Fintype.card_coe]
    exact natDegree_map_le.trans_lt (hd.trans_le h.count)
  have he' := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Subtype.val_injective he hd'
  exact hp (Polynomial.map_eq_zero_iff (algebraMap E ℂ).injective |>.mp he')

def scaled (F : Fin n → Polynomial (Polynomial E)) (z : ℂ) (x : Vec n) : Vec n :=
  fun i => (view (F i).leadingCoeff).eval z * x i

def normalize (F : Fin n → Polynomial (Polynomial E)) (i : Fin n) : Polynomial (Polynomial E) :=
  (F i).integralNormalization

def avoidBound (F : Fin n → Polynomial (Polynomial E)) : ℕ :=
  Finset.univ.sup (fun i => (F i).leadingCoeff.natDegree) + 1

variable {F : Fin n → Polynomial (Polynomial E)} {x y : Vec n}

theorem monic_normalize (hd : ∀ i, 0 < (F i).natDegree) (i : Fin n) : (normalize F i).Monic :=
  monic_integralNormalization (ne_zero_of_natDegree_gt (hd i))

theorem solves_scaled (hd : ∀ i, 0 < (F i).natDegree) (hx : solves F z x) :
    solves (normalize F) z (scaled F z x) := by
  intro i
  have hh := hx i
  rw [atValue,eval_map] at hh
  unfold atValue normalize scaled view
  rw [eval_map,eval_map]
  change (F i).integralNormalization.eval₂ _ ((eval₂RingHom (algebraMap E ℂ) z) (F i).leadingCoeff * x i) = 0
  rw [integralNormalization_eval₂_leadingCoeff_mul (hd i),hh,mul_zero]

theorem related_unscale (h : ConjugateSet E m N S) (ht : t ∈ S) (hd : ∀ i, 0 < (F i).natDegree)
    (hN : avoidBound F ≤ N) (hr : Related E z (scaled F z x) t (scaled F t y)) : Related E z x t y := by
  obtain ⟨τ,hτ,hzt,he⟩ := hr
  refine ⟨τ,hτ,hzt,funext fun i => ?_⟩
  have hp := avoids h ht (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hd i)))
    ((Nat.lt_succ_of_le (Finset.le_sup (f:=fun i => (F i).leadingCoeff.natDegree) (Finset.mem_univ i))).trans_le hN)
  apply mul_left_cancel₀ hp
  have hs := congrFun he i
  simpa only [Function.comp_apply,scaled,map_mul,← eval_aut _ _ τ hτ,hzt] using hs

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

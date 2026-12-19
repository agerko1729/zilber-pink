import ZilberPink.IsogenyHeightGrading
import ZilberPink.IsogenyHeightPresentation

/-!
# Intrinsic height under simultaneous control of elliptic factors

At a maximal point the estimate bounds the intrinsic height of
the whole subvariety. In particular it applies to every singleton.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Factors
variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {I J : Type}
    {V : WeightedVariation M 1} {u : X → I → ℂ}
open Tensor
variable [Finite I] [IrreducibleSpace X]

theorem Presentation.intrinsicHeight (h : Presentation V u) :
    ∃ N : ℕ, ∀ {Z : Subvariety X} {x : X}, x ∈ (Z : Set X) → V.V.dimPointLie x = V.V.data.g Z →
      ∀ {b : ℕ}, 2 ≤ b → Control (periods (u x)) b → V.V.intrinsicHeight Z ≤ b^N := by
  obtain ⟨_,Q,hQ,h⟩ := h
  let t := basisFormats V.r (MatrixWords.characterDegree V.V.weight V.V.label)
  obtain ⟨d,hd,hl⟩ := lengthBound_of_pointBasisHeight V.V.weight V.V.label Q
  obtain ⟨C,k,hC,hk⟩ := uniform_basisHeight_of_grade_span V.r t.1 t.2
  let p := 4*((V.r*V.r+1)*2)
  obtain ⟨N,hN⟩ := absorb_constant ((d:ℝ)*C) ((p+1)*k)
  refine ⟨N,fun {Z x} hx hm {b} hb hc => hN hb ?_⟩
  obtain ⟨P,hP⟩ := h x
  have hp := V.V.polarized x x (V.V.covers x)
  rw [V.weight,hQ] at hp
  obtain ⟨e,he,hq,hB,D,T,hs,hT⟩ := marked_generators P hP hp hb hc
  have hi (u v) : pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing (V.V.Q x) u v := by rw [hq,hQ]
  let A := e.l * V.V.H x x
  let c := pointBasisHeight V.V.weight V.V.label A
  have hh : V.V.intrinsicHeight Z ≤ d*c := V.V.intrinsicHeight_le Z
    ⟨x,hx,hm,(lengthBound_transport_iff e he hi _).mp (hl A)⟩
  have hr : (c:ℝ) ≤ C*(1+(b:ℝ)^p)^k := by
    have ht := hk hB T hs _ (by positivity) hT
    unfold c pointBasisHeight
    rw [V.weight]
    simpa only [t,V.weight] using ht
  have hu : 1 + (b:ℝ)^p ≤ (b:ℝ)^(p+1) := by
    exact_mod_cast absorb_one hb (le_rfl : b^p ≤ b^p)
  rw [pow_mul (b:ℝ) (p+1) k,mul_assoc]
  exact (Nat.cast_le.mpr hh).trans (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hu _) hC.le)) (Nat.cast_nonneg _))

theorem Presentation.point_height (h : Presentation V u) {S : Set X}
    (hc : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ S, Chow.DefinedOverAlgebraics M.chow {x} →
      Control (periods (u x)) (pointBudget M x ^ N)) : V.V.ArithmeticPointHeightBound S := by
  obtain ⟨N,hN,hc⟩ := hc
  obtain ⟨k,hk⟩ := h.intrinsicHeight
  refine ⟨N*k,fun x hx he => ?_⟩
  change V.V.intrinsicHeight _ ≤ pointBudget M x ^ (N*k)
  rw [pow_mul]
  have hb := two_le_pointBudget M x
  have hh : 2 ≤ pointBudget M x ^ N := hb.trans (Nat.le_self_pow hN.ne' _)
  exact hk (Set.mem_singleton x) (maximal_at_singleton V.V x) hh (hc x hx he)

end
end ZilberPink.Legendre.IsogenyHeight

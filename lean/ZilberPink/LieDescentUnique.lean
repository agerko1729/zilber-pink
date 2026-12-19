import ZilberPink.LieDescentFlat
import ZilberPink.LieDescentLocal

/-!
# Uniqueness of horizontal Lie isomorphisms on a punctured line

Only the source needs a moving realization. Compare any
two invertible horizontal bracket maps by their quotient.
-/

namespace ZilberPink.Fuchsian

open Coordinates AffineLine Matrix
open scoped Matrix.Norms.Frobenius

variable {P : Finset ℂ} {r : ℕ}

theorem Horizontal.comp {A B C F G : ℂ → Mat r} (h : Horizontal P B C G) (k : Horizontal P A B F) :
    Horizontal P A C (fun t => G t * F t) := by
  intro z hz
  apply ((h z hz).fun_mul (k z hz)).congr_deriv
  simp only [sub_mul,mul_sub,mul_assoc]
  abel

def BracketMap (L : Mat r) (b c : Vec r → Vec r → Vec r) : Prop :=
  ∀ u v, L.mulVec (b u v) = c (L.mulVec u) (L.mulVec v)

namespace BracketMap

variable {L M : Mat r} {a b c : Vec r → Vec r → Vec r}

theorem mul (h : BracketMap L b c) (k : BracketMap M a b) : BracketMap (L*M) a c := by
  intro u v
  rw [← mulVec_mulVec,k,h,mulVec_mulVec,mulVec_mulVec]

theorem inv (h : BracketMap L b c) (hd : L.det ≠ 0) : BracketMap L⁻¹ c b := by
  intro u v
  have hu := isUnit_iff_ne_zero.mpr hd
  have he := h (L⁻¹.mulVec u) (L⁻¹.mulVec v)
  simp only [mulVec_mulVec,L.mul_nonsing_inv hu,one_mulVec] at he
  rw [← he,mulVec_mulVec,L.nonsing_inv_mul hu,one_mulVec]

end BracketMap

variable {V : Variation (model P) r} {z : Space P} {hs : (model P).Smooth} (D : V.MonodromySplit hs z)
  {A B F G : ℂ → Mat D.s} (U : Realization D.moving.variation A)

theorem identity_of_moving (h : Horizontal P A A F) (hi : ∀ t ∉ P, (F t).det ≠ 0)
    (hb : ∀ x, BracketMap (F (coord x)) (U.bracket (D.E.br ℂ) x) (U.bracket (D.E.br ℂ) x)) :
    ∀ t ∉ P, F t = 1 := by
  have hd (x : Space P) : (U.bettiEnd F x).det ≠ 0 := by
    rw [Realization.bettiEnd,det_mul,det_mul]
    exact mul_ne_zero (mul_ne_zero ((U.C x _).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr (U.det x))).ne_zero
      (hi _ (coord_notMem x))) (U.det x)
  have he (x : Space P) : BracketMap (U.bettiEnd F x) (D.E.br ℂ) (D.E.br ℂ) := by
    have hu : BracketMap (U.C x (coord x)) (D.E.br ℂ) (U.bracket (D.E.br ℂ) x) :=
      fun u v => (U.bracket_frame (D.E.br ℂ) x u v).symm
    exact ((hu.inv (U.det x)).mul (hb x)).mul hu
  have ha := D.eq_one_of_local_bracket hd (U.bettiEnd_flat h) he
  intro t ht
  let x := of t ht
  let M := U.C x t
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (U.det x)
  have hh : M⁻¹ * F t * M = 1 := ha x
  calc
    F t = M * (M⁻¹ * F t * M) * M⁻¹ := by rw [mul_assoc M⁻¹,M.mul_nonsing_inv_cancel_left _ hu,
      mul_assoc,M.mul_nonsing_inv hu,mul_one]
    _ = 1 := by rw [hh,mul_one,M.mul_nonsing_inv hu]

theorem unique_of_moving {b : Space P → Vec D.s → Vec D.s → Vec D.s}
    (hF : Horizontal P A B F) (hG : Horizontal P A B G)
    (hi : ∀ t ∉ P, (F t).det ≠ 0) (hj : ∀ t ∉ P, (G t).det ≠ 0)
    (hf : ∀ x, BracketMap (F (coord x)) (U.bracket (D.E.br ℂ) x) (b x))
    (hg : ∀ x, BracketMap (G (coord x)) (U.bracket (D.E.br ℂ) x) (b x)) :
    ∀ t ∉ P, F t = G t := by
  have hd (t) (ht : t ∉ P) : ((G t)⁻¹ * F t).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero ((G t).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr (hj t ht))).ne_zero (hi t ht)
  have he := identity_of_moving D U ((hG.inverse hj).comp hF) hd
    (fun x => ((hg x).inv (hj _ (coord_notMem x))).mul (hf x))
  intro t ht
  have ha : (G t)⁻¹ * F t = 1 := he t ht
  rw [← (G t).mul_nonsing_inv_cancel_left (F t) (isUnit_iff_ne_zero.mpr (hj t ht)),ha,mul_one]

end ZilberPink.Fuchsian

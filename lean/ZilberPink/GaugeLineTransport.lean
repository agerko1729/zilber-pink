import ZilberPink.GaugeLineSteps
import ZilberPink.GaugeLineMeromorphic

/-!
# Transporting logarithmic ends and flat frames along a regular gauge
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open AffineLine

theorem Iso.logarithmic (h : Iso P a A B) (ha : LogarithmicEnds P (A none)) :
    LogarithmicEnds P (B none) := by
  obtain ⟨U,W,hu,hw,h⟩ := h
  constructor
  · intro p hp
    exact (ha.finite p hp).transfer (hu.regular.mero p) (hw.regular.mero p)
      ((eventually_off P p).mono fun z hz => (h z hz).1) ((eventually_off P p).mono fun z hz => hw.horizontal z hz)
  refine ha.infinite.transfer hu.regular.mero_infinity hw.regular.mero_infinity
    ((eventually_off_inv P).mono fun z hz => (h _ hz).1) ?_
  filter_upwards [eventually_off_inv P,self_mem_nhdsWithin] with z hz hn
  have hh := (hw.horizontal _ hz).scomp z (hasDerivAt_inv hn)
  simpa only [Function.comp_def,atInfinity,smul_sub,smul_mul_assoc,mul_smul_comm] using hh

variable {V : Variation (model P) r} (H : Realization V (A none))
    (h : Arrow P a A B F) (hi : ∀ z ∉ P, (F z).det ≠ 0)

def reframe : Realization V (B none) where
  C x t := F t * H.C x t
  det x := by rw [Matrix.det_mul];exact mul_ne_zero (hi _ (coord_notMem x)) (H.det x)
  equation x := by
    apply ((h.horizontal _ (coord_notMem x)).fun_mul (H.equation x)).congr_deriv
    simp only [sub_mul,mul_assoc]
    abel
  overlap x := by
    refine (H.overlap x).mono fun y hy hv => ?_
    rw [mul_assoc,hy hv]

theorem reframe_filtration (x : Space P) (p : ℤ) :
    (reframe H h hi).filtration x p = (F (coord x)).mulVec '' H.filtration x p := by
  rw [Realization.filtration,Realization.filtration,image_image]
  exact image_congr fun _ _ => (Matrix.mulVec_mulVec ..).symm

theorem reframe_bracket (b : Vec r → Vec r → Vec r) (x : Space P) (u v : Vec r) :
    (reframe H h hi).bracket b x ((F (coord x)).mulVec u) ((F (coord x)).mulVec v) =
      (F (coord x)).mulVec (H.bracket b x u v) := by
  obtain ⟨u,rfl⟩ := H.surjective x u
  obtain ⟨v,rfl⟩ := H.surjective x v
  rw [H.bracket_frame,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact (reframe H h hi).bracket_frame b x u v

end FilteredLine
end
end ZilberPink.Fuchsian

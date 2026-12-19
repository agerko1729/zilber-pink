import ZilberPink.EulerSum
import ZilberPink.AVBased

/-!
# Reference and endomorphism markings of a differential system
-/

namespace ZilberPink.Fuchsian

open Set Filter Coordinates AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open EndHodge

namespace Realization

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {A : ℂ → Mat r}
    (C : Realization V A) (hs : (model P).Smooth) (z : Space P)

def based : Realization (V.based hs z) A where
  C x t := C.C x t * (V.referenceTransport z x).v
  det x := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (C.det x) (V.referenceTransport z x).reverse.det_left_ne_zero
  equation x := by
    simpa only [mul_assoc] using (C.equation x).mul_const (V.referenceTransport z x).v
  overlap x := by
    refine (C.overlap x).mono fun y h hy => ?_
    let D := V.originalLattice z
    have hm (i : Space P) : D.marking i = V.referenceTransport z i := one_mul _
    have ht := D.transition_eq hs ((V.based hs z).covers y) hy
    rw [hm,hm] at ht
    change C.C y (coord y) * (V.referenceTransport z y).v * ((D.variation hs).transition _ _).l = _
    rw [ht,RationalChange.mul_l,RationalChange.mul_l]
    have he := h (V.connectedPatch_subset x hy)
    change _ * ((V.referenceTransport z y).l * _ * (V.referenceTransport z x).v) = _
    rw [← mul_assoc,← mul_assoc,mul_assoc (C.C y _) _ (V.referenceTransport z y).l,
      (V.referenceTransport z y).vl,mul_one,he]

theorem based_filtration (x : Space P) (p : ℤ) : (C.based hs z).filtration x p = C.filtration x p := by
  rw [filtration_step,filtration_step,V.based_H]
  change step V.label ((C.C x _ * (V.referenceTransport z x).v) * ((V.referenceTransport z x).l * _)) p = _
  rw [← mul_assoc,mul_assoc (C.C x _) _ (V.referenceTransport z x).l,(V.referenceTransport z x).vl,mul_one]

def endomorphisms : Realization V.endomorphisms (ad ∘ A) where
  C x := action ∘ C.C x
  det x := action_det_ne (C.det x)
  equation x := adjoint_equation (C.equation x) (C.det x)
  overlap x := by
    refine (C.overlap x).mono fun y h hy => ?_
    change action _ * (pair (V.change y x y) (V.change x y y)).map (Int.castRingHom ℂ) = action _
    rw [V.endomorphism_change (V.covers y) hy,← action_mul,h hy]

theorem endomorphisms_standard {x : Space P} (h : ∀ p, C.filtration x p = step V.label 1 p) (p : ℤ) :
    C.endomorphisms.filtration x p = step V.endomorphisms.label 1 p := by
  have hd : (C.C x (coord x) * V.H x x).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (C.det x) (V.polarized x x (V.covers x)).basis
  simp only [filtration_step] at h ⊢
  change step (label V.label) (action (C.C x (coord x)) * action (V.H x x)) p = step (label V.label) 1 p
  rw [← action_mul,EndHodge.step_eq hd (by simp : (1 : Mat r).det ≠ 0) h p,action_one]

end Realization
end
end ZilberPink.Fuchsian

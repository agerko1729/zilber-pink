import ZilberPink.FATransport

/-!
# Real and complex vectors with finite monodromy orbit
-/

namespace ZilberPink.Coordinates

open Matrix Set

variable {r : ℕ}

namespace RationalChange

theorem star_mulVec_l (e : RationalChange r) (v : Vec r) :
    star (e.l.mulVec v) = e.l.mulVec (star v) := by
  have h : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q, hq⟩ := e.l_rat i j
    simp [← hq]
  exact (funext fun i => (starRingEnd ℂ).map_mulVec e.l v i).trans (by rw [h]; rfl)

theorem real_mulVec_v (e : RationalChange r) {v : Vec r} (h : star v = v) :
    star (e.v.mulVec v) = e.v.mulVec v := by
  rw [← e.inv_l, star_mulVec_l, h]

theorem mulVec_v_ne_zero (e : RationalChange r) {v : Vec r} (h : v ≠ 0) :
    e.v.mulVec v ≠ 0 := by
  intro he
  apply h
  rw [← one_mulVec v, ← e.lv, ← mulVec_mulVec, he, mulVec_zero]

end RationalChange

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X} {v : Vec r}

theorem finiteOrbit_of_equivariant (hv : V.FiniteMonodromyOrbit z v) (f : Vec r → Vec r)
    (h : ∀ e ∈ V.monodromyGroup z, e.l.mulVec (f v) = f (e.l.mulVec v)) :
    V.FiniteMonodromyOrbit z (f v) := by
  apply (hv.image f).subset
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e.l.mulVec v, ⟨e, he, rfl⟩, (h e he).symm⟩

/-- Equality of complex linear actions can be tested on real vectors with finite orbit. -/
theorem finiteOrbit_real_test (hv : V.FiniteMonodromyOrbit z v) {A B : Mat r}
    (h : ∀ u, star u = u → V.FiniteMonodromyOrbit z u → A.mulVec u = B.mulVec u) :
    A.mulVec v = B.mulVec v := by
  let R := fun u : Vec r => u + star u
  let C := fun u : Vec r => Complex.I • (u - star u)
  have hr : star (R v) = R v := by simp [R, add_comm]
  have hc : star (C v) = C v := by
    simp only [C, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]
  have hR := V.finiteOrbit_of_equivariant hv R fun e _ => by
    simp only [R, mulVec_add, e.star_mulVec_l]
  have hC := V.finiteOrbit_of_equivariant hv C fun e _ => by
    simp only [C, mulVec_smul, mulVec_sub, e.star_mulVec_l]
  have he : v = (2 : ℂ)⁻¹ • (R v - Complex.I • C v) := by
    simp only [R, C, smul_smul, Complex.I_mul_I, neg_one_smul]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  rw [he]
  simp only [mulVec_smul, mulVec_sub, h _ hr hR, h _ hc hC]

end Variation

end ZilberPink.Coordinates

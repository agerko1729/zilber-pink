import ZilberPink.FlatFormSteps
import ZilberPink.FirstMonodromyBetti
import ZilberPink.ModularDescentContinue
import ZilberPink.FirstMonodromyTransfer

/-!
# Infinitesimal symmetries of a curve of flags

In an adapted frame the minors below compare an infinitesimal
matrix action with the velocity of the flag. The minors continue
through critical points of the flag curve.
-/

namespace ZilberPink.Fuchsian

open Coordinates AffineLine Filter Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace CurveSymmetry

variable {r : ℕ} (a : Fin r → ℤ)

def minors (C A : Mat r) : Mat r →ₗ[ℂ] (lowerEntries a × lowerEntries a → ℂ) where
  toFun S u :=
    let f := lowerCoordinates a 1
    f (sandwich C C⁻¹ S) u.1 * f A u.2 - f (sandwich C C⁻¹ S) u.2 * f A u.1
  map_add' U T := by
    funext i
    simp only [map_add, Pi.add_apply]
    ring
  map_smul' c T := by
    funext i
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem zero_of_parabolic {C A S : Mat r} {c : ℂ}
    (h : C * S * C⁻¹ - c • A ∈ parabolicSpace a 1) : minors a C A S = 0 := by
  have hh := (lowerCoordinates_eq_zero_iff a 1 _ (by simp)).mpr h
  rw [map_sub,map_smul,sub_eq_zero] at hh
  let f := lowerCoordinates a 1
  funext i
  change f (C*S*C⁻¹) i.1 * f A i.2 - f (C*S*C⁻¹) i.2 * f A i.1 = 0
  change f (C*S*C⁻¹) = c • f A at hh
  rw [hh]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem parabolic_of_zero {C A S : Mat r} (hn : A ∉ parabolicSpace a 1)
    (h : minors a C A S = 0) : ∃ c : ℂ, C * S * C⁻¹ - c • A ∈ parabolicSpace a 1 := by
  let f := lowerCoordinates a 1
  have ha : f A ≠ 0 := fun he => hn ((lowerCoordinates_eq_zero_iff a 1 _ (by simp)).mp he)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change f A i ≠ 0 at hi
  refine ⟨f (C*S*C⁻¹) i / f A i, (lowerCoordinates_eq_zero_iff a 1 _ (by simp)).mp ?_⟩
  rw [map_sub,map_smul,sub_eq_zero]
  funext j
  change f (C*S*C⁻¹) j = f (C*S*C⁻¹) i / f A i * f A j
  rw [div_mul_eq_mul_div,eq_div_iff hi]
  exact sub_eq_zero.mp (congrFun h (j,i))

theorem analytic_minors {C A : ℂ → Mat r} {x : ℂ} (S : Mat r)
    (hc : AnalyticAt ℂ C x) (hd : (C x).det ≠ 0) (ha : AnalyticAt ℂ A x) :
    AnalyticAt ℂ (fun t => minors a (C t) (A t) S) x := by
  let f := LinearMap.toContinuousLinearMap (lowerCoordinates a 1)
  have hu : AnalyticAt ℂ (fun t => f (C t*S*(C t)⁻¹)) x :=
    (f.analyticAt _).comp ((hc.mul analyticAt_const).mul (Infinitesimal.analytic_inv_family hc hd))
  have hv := (f.analyticAt _).comp ha
  refine analyticAt_pi_iff.mpr fun i => ?_
  exact ((analyticAt_pi_iff.mp hu i.1).mul (analyticAt_pi_iff.mp hv i.2)).sub
    ((analyticAt_pi_iff.mp hu i.2).mul (analyticAt_pi_iff.mp hv i.1))

end CurveSymmetry

namespace Realization

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (R : Realization V A) (x : Space P)

def symmetries : Submodule ℂ (Mat r) where
  carrier := {S | ∀ᶠ t in 𝓝 (coord x), CurveSymmetry.minors V.label (R.C x t) (A t) S = 0}
  zero_mem' := Eventually.of_forall fun _ => map_zero _
  add_mem' h k := (h.and k).mono fun t ht => by rw [map_add,ht.1,ht.2,add_zero]
  smul_mem' c _ h := h.mono fun t ht => by rw [map_smul,ht,smul_zero]

end Realization

end
end ZilberPink.Fuchsian

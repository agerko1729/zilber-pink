import ZilberPink.MotionSitesAdjoints
import ZilberPink.CrossTubeNormalize

/-!
# Complex affine changes of punctured lines
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {Q P : Finset ℂ} {x y : punctured P}
    {V : Variation (model P) r} {A B : ℂ → Mat r}

open Energy.Characters LogDegree

structure AffineSites (Q P : Finset ℂ) where
  a : ℂ
  b : ℂ
  ne : a ≠ 0
  mem : ∀ t, a*t+b ∈ P ↔ t ∈ Q

namespace AffineSites

variable (e : AffineSites Q P)

def coord (t : ℂ) := e.a*t+e.b

def symm : AffineSites P Q := by
  refine ⟨e.a⁻¹,-(e.a⁻¹*e.b),inv_ne_zero e.ne,fun t => ?_⟩
  rw [←e.mem,mul_add,←mul_assoc,mul_inv_cancel₀ e.ne,one_mul,mul_neg,←mul_assoc,mul_inv_cancel₀ e.ne,one_mul]
  simp

theorem left (t : ℂ) : e.symm.coord (e.coord t) = t := by
  change e.a⁻¹*(e.a*t+e.b) + -(e.a⁻¹*e.b) = t
  simp [mul_add,e.ne]

theorem right (t : ℂ) : e.coord (e.symm.coord t) = t := by
  change e.a*(e.a⁻¹*t + -(e.a⁻¹*e.b)) + e.b = t
  simp [mul_add,e.ne]

theorem injective : Injective e.coord := (show LeftInverse _ _ from e.left).injective

theorem image : Q.image e.coord = P := by
  ext t
  constructor
  · rintro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    exact (e.mem u).mpr hu
  exact fun h => Finset.mem_image.mpr ⟨_,(e.symm.mem t).mpr h,e.right t⟩

include e in
theorem card : P.card = Q.card := by
  rw [←e.image,Finset.card_image_of_injective _ e.injective]

def act (σ : ArithmeticAut) : AffineSites (Q.image σ) (P.image σ) := by
  refine ⟨σ e.a,σ e.b,(map_ne_zero σ).mpr e.ne,fun t => ?_⟩
  obtain ⟨u,rfl⟩ := σ.surjective t
  simpa only [←map_mul,←map_add,Finset.mem_image,σ.injective.eq_iff,exists_eq_right] using e.mem u

def point (x : punctured Q) : punctured P := ⟨e.coord x.val,(e.mem _).not.mpr x.property⟩

def change (x : punctured Q) : Change ⟨Q,x⟩ ⟨P,e.point x⟩ := by
  let f : ℂ ≃ₜ ℂ := (Homeomorph.smulOfNeZero e.a e.ne).trans (Homeomorph.addRight e.b)
  refine ⟨f,?_,rfl⟩
  change f '' (Q : Set ℂ)ᶜ = (P : Set ℂ)ᶜ
  rw [image_compl_eq f.bijective]
  change (e.coord '' (Q : Set ℂ))ᶜ = (P : Set ℂ)ᶜ
  rw [←Finset.coe_image,e.image]

def onModel (x : AffineLine.Space Q) : AffineLine.Space P :=
  of (e.coord (AffineLine.coord x)) ((e.mem _).not.mpr (coord_notMem x))

theorem regular : (model Q).RegularInCharts (model P) e.onModel := by
  let p : Fin 2 → MvPolynomial (Fin 2) ℂ := ![1,MvPolynomial.C e.a * MvPolynomial.X 1 + MvPolynomial.C e.b]
  refine fun _ => ⟨univ,0,0,p,fun _ => 1,isOpen_univ,mem_univ _,fun x _ => ⟨by simp,by simp,?_⟩⟩
  intro i
  fin_cases i <;> simp [onModel,p,coord]

def fromNormalized (P : Finset ℂ) {u v : ℂ} (h : u ≠ v) : AffineSites (AffineLine.normalized u v P) P := by
  have hn := sub_ne_zero.mpr h.symm
  refine ⟨v-u,u,hn,fun z => ⟨fun hz => Finset.mem_image.mpr ⟨_,hz,by simp [hn]⟩,fun hz => ?_⟩⟩
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hz
  rwa [show (v-u)*z+u = w by rw [←he]; field_simp; ring]

end AffineSites
end
end ZilberPink.ScottMotion

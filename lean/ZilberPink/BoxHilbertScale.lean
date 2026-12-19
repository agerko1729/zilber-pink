import ZilberPink.BoxHilbertPoint
import ZilberPink.DiskCoverDegree

/-!
# Translating and rescaling the projection of an affine prime
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Coordinates Precision.DiskMoments.FieldCover
open Separation (CoeffField)
variable {n q : ℕ} {E : CoeffField}

structure Box (E : CoeffField) (n : ℕ) where
  center : Fin n → E
  scalar : E
  ne : scalar ≠ 0

namespace Box
variable (B : Box E n)

def stretch (z : Vec n) : Vec n := fun i => (B.center i:ℂ) + (B.scalar:ℂ)*z i

def shrink (z : Vec n) : Vec n := fun i => (B.scalar:ℂ)⁻¹ * (z i - (B.center i:ℂ))

theorem scalar_ne : (B.scalar:ℂ) ≠ 0 := (map_ne_zero (algebraMap E ℂ)).mpr B.ne

theorem shrink_stretch (z) : B.shrink (B.stretch z) = z := by
  ext i
  simp only [shrink,stretch,add_sub_cancel_left,inv_mul_cancel_left₀ B.scalar_ne]

theorem shrink_injective : Function.Injective B.shrink := by
  intro x y h
  funext i
  exact sub_left_inj.mp (mul_left_cancel₀ (inv_ne_zero B.scalar_ne) (congrFun h i))

theorem shrink_continuous : Continuous B.shrink :=
  continuous_pi fun i => continuous_const.mul ((continuous_apply i).sub continuous_const)

variable (P : PrimeChart.Spec q) (π : Fin n → Fin q)

def param (i : Fin n) : Affine.Ring E P :=
  algebraMap E _ B.scalar⁻¹ * (Affine.coord E P (π i) - algebraMap E _ (B.center i))

def proj : Poly E n →+* Affine.Ring E P :=
  MvPolynomial.eval₂Hom (algebraMap E _) (B.param P π)

theorem map_param (u : Affine.Ring E P →ₐ[E] ℂ) :
    u ∘ B.param P π = B.shrink (u ∘ Affine.coord E P ∘ π) := by
  funext i
  simp only [Function.comp_apply,param,map_mul,map_sub,u.commutes,map_inv₀]
  rfl

theorem map_proj (u : Affine.Ring E P →ₐ[E] ℂ) (p : Poly E n) :
    u (B.proj P π p) = MvPolynomial.eval₂ (algebraMap E ℂ) (B.shrink (u ∘ Affine.coord E P ∘ π)) p := by
  change u.toRingHom (MvPolynomial.eval₂ _ _ _) = _
  rw [MvPolynomial.eval₂_comp_left u.toRingHom,show u.toRingHom.comp (algebraMap E _) = algebraMap E ℂ
    from RingHom.ext u.commutes,show u.toRingHom ∘ B.param P π = _ from B.map_param P π u]

theorem proj_inj {U : Set (Vec n)} (ho : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ z ∈ U, ∃ v ∈ PrimeChart.locus P, v ∘ π = B.stretch z) : Function.Injective (B.proj P π) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  by_contra hn
  have he : MvPolynomial.map (algebraMap E ℂ) p ≠ 0 := fun h =>
    hn (MvPolynomial.map_injective _ (algebraMap E ℂ).injective (h.trans (map_zero _).symm))
  obtain ⟨z,hz⟩ := hne
  obtain ⟨t,ht,hu⟩ := ((PrimeChart.frequently_eval_ne he z).and_eventually (ho.mem_nhds hz)).exists
  obtain ⟨v,hv,hπ⟩ := hl t hu
  obtain ⟨u,hv'⟩ := Affine.exists_ev E P hv
  apply ht
  have hh := B.map_proj P π u p
  rw [hp,map_zero,← Function.comp_assoc,hv',hπ,shrink_stretch] at hh
  rw [MvPolynomial.eval_map,← hh]

end Box
end
end ZilberPink.BoxHilbert

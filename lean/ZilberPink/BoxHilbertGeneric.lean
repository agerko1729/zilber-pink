import ZilberPink.BoxHilbertScale
import ZilberPink.BoxHilbertDegree

/-!
# Bounded generic affine fibers give bounded degrees

Use the rational function field over the supplied constants, counting
only embeddings that respect these constants.
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Coordinates Precision.DiskMoments.FieldCover
open Separation (CoeffField)
variable {n q : ℕ} {E : CoeffField}

namespace Box
variable (B : Box E n) (P : PrimeChart.Spec q) (π : Fin n → Fin q)

variable [NumberField E] {U : Set (Vec n)}

theorem equations (ho : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ z ∈ U, ∃ v ∈ PrimeChart.locus P, v ∘ π = B.stretch z) (d : ℕ)
    (hd : ∀ z ∈ U, ∃ s : Finset (Vec q), s.card ≤ d ∧ ∀ v, Affine.Generic E P v → v ∘ π = B.stretch z → v ∈ s) :
    ∃ D ≤ d, ∀ x, Nonempty (Equation (B.proj P π) D x) := by
  classical
  let A := Poly E n
  let k := FractionRing A
  let L := Affine.Ext E P
  let ρ := B.proj P π
  have hi : Function.Injective (Affine.up E P) := IsFractionRing.injective _ _
  have hj : Function.Injective ((Affine.up E P).comp ρ) := hi.comp (B.proj_inj P π ho hne hl)
  letI : Algebra k L := (IsFractionRing.lift (K:=k) (g:=(Affine.up E P).comp ρ) hj).toAlgebra
  have he (a : A) : algebraMap k L (algebraMap A k a) = Affine.up E P (ρ a) := IsFractionRing.lift_algebraMap _ _
  let W := {v : Vec q | B.shrink (v ∘ π) ∈ U}
  have hW : IsOpen W := ho.preimage (B.shrink_continuous.comp (continuous_pi (fun j => continuous_apply (π j))))
  obtain ⟨t,ht⟩ := hne
  obtain ⟨v,hv,hv'⟩ := hl t ht
  have hw : v ∈ W := by change B.shrink (v ∘ π) ∈ U; rwa [hv',shrink_stretch]
  obtain ⟨y,⟨hy,hw⟩,hg⟩ := Affine.exists_generic E P hW ⟨v,hv,hw⟩
  obtain ⟨σ,hσ,he'⟩ := Affine.map_of_generic E P hy hg
  letI : Algebra k ℂ := (σ.comp (algebraMap k L)).toAlgebra
  let a : L →ₐ[k] ℂ := { __ := σ, commutes' := fun _ => rfl }
  have ha (τ : L →ₐ[k] ℂ) (p : A) : τ (Affine.up E P (ρ p)) = a (Affine.up E P (ρ p)) := by
    rw [← he,τ.commutes,a.commutes]
  have hc (τ : L →ₐ[k] ℂ) (b : E) : τ (Affine.constants E P b) = (b:ℂ) := by
    have hh := ha τ (MvPolynomial.C b)
    rw [show ρ (MvPolynomial.C b) = algebraMap E _ b from MvPolynomial.eval₂Hom_C ..] at hh
    exact hh.trans (hσ b)
  let f := fun τ : L →ₐ[k] ℂ => τ ∘ Affine.point E P
  have hproj (τ : L →ₐ[k] ℂ) : f τ ∘ π = B.stretch (B.shrink (y ∘ π)) := by
    apply B.shrink_injective
    rw [shrink_stretch,← he']
    let u := fun τ : L →ₐ[k] ℂ => Affine.restrict E P τ.toRingHom (hc τ)
    change B.shrink (u τ ∘ Affine.coord E P ∘ π) = B.shrink (u a ∘ Affine.coord E P ∘ π)
    rw [← map_param,← map_param]
    funext j
    have hh := ha τ (MvPolynomial.X j)
    rw [show ρ (MvPolynomial.X j) = B.param P π j from MvPolynomial.eval₂Hom_X' ..] at hh
    exact hh
  obtain ⟨s,hs,hs'⟩ := hd _ hw
  let g : (L →ₐ[k] ℂ) → s := fun τ => ⟨f τ,hs' _ (Affine.generic_map E P τ.toRingHom (hc τ)) (hproj τ)⟩
  have hg : Function.Injective g := by
    intro u v huv
    have hh := Affine.map_ext E P u.toRingHom v.toRingHom (hc u) (hc v) (congrArg Subtype.val huv)
    exact AlgHom.ext (fun x => DFunLike.congr_fun hh x)
  have := Finite.of_injective _ hg
  have := finite_of_embeddings a
  have hdim : Module.finrank k L ≤ d := by
    rw [← AlgHom.card k L ℂ,← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective _ hg).trans (by simpa using hs)
  refine ⟨_,hdim,fun x => ?_⟩
  exact equation_of_finite (K:=k) ρ x (Affine.up E P) hi (RingHom.id _) (fun a => (he a).symm)

end Box
end
end ZilberPink.BoxHilbert

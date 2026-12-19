import ZilberPink.OrbitPacketsGeneric
import ZilberPink.BoxHilbertGeneric

/-!
# Degree bounds from bounded arithmetic fibers over an open set

Only points satisfying the generic relation ideal over the constants
are counted. A field automorphism puts one such fiber into the open
set. Its lifts need not lie in a common complex component.
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Coordinates Precision.DiskMoments.FieldCover
open Separation (CoeffField)
variable {n q : ℕ} {E : CoeffField}

namespace Box
variable (B : Box E n) (P : PrimeChart.Spec q) (π : Fin n → Fin q)

theorem proj_inj_zeros {U : Set (Vec n)} (ho : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ z ∈ U, ∃ v ∈ Affine.Zeros E P, v ∘ π = B.stretch z) : Function.Injective (B.proj P π) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  by_contra hn
  have he : MvPolynomial.map (algebraMap E ℂ) p ≠ 0 := fun h =>
    hn (MvPolynomial.map_injective _ (algebraMap E ℂ).injective (h.trans (map_zero _).symm))
  obtain ⟨z,hz⟩ := hne
  obtain ⟨t,ht,hu⟩ := ((PrimeChart.frequently_eval_ne he z).and_eventually (ho.mem_nhds hz)).exists
  obtain ⟨v,hv,hπ⟩ := hl t hu
  obtain ⟨u,hv'⟩ := Affine.ev_zeros E P hv
  apply ht
  have hh := B.map_proj P π u p
  rw [hp,map_zero,← Function.comp_assoc,hv',hπ,shrink_stretch] at hh
  rw [MvPolynomial.eval_map,← hh]

variable [NumberField E] {U : Set (Vec n)}

theorem equations_zeros (hE : Precision.Gaussian.field ≤ E) (ho : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ z ∈ U, ∃ v ∈ Affine.Zeros E P, v ∘ π = B.stretch z) (d : ℕ)
    (hd : ∀ z ∈ U, ∃ s : Finset (Vec q), s.card ≤ d ∧ ∀ v, Affine.Generic E P v → v ∘ π = B.stretch z → v ∈ s) :
    ∃ D ≤ d, ∀ x, Nonempty (Equation (B.proj P π) D x) := by
  classical
  let A := Poly E n
  let k := FractionRing A
  let L := Affine.Ext E P
  let ρ := B.proj P π
  have hi : Function.Injective (Affine.up E P) := IsFractionRing.injective _ _
  have hj : Function.Injective ((Affine.up E P).comp ρ) := hi.comp (B.proj_inj_zeros P π ho hne hl)
  letI : Algebra k L := (IsFractionRing.lift (K:=k) (g:=(Affine.up E P).comp ρ) hj).toAlgebra
  have he (a : A) : algebraMap k L (algebraMap A k a) = Affine.up E P (ρ a) := IsFractionRing.lift_algebraMap _ _
  let W := B.shrink ⁻¹' U
  have hW : IsOpen W := ho.preimage B.shrink_continuous
  obtain ⟨t,ht⟩ := hne
  have hw : W.Nonempty := ⟨B.stretch t,by change B.shrink (B.stretch t) ∈ U; rwa [shrink_stretch]⟩
  have hw' (t : Vec n) (ht : t ∈ W) : ∃ v ∈ Affine.Zeros E P, v ∘ π = t := by
    obtain ⟨v,hv,he⟩ := hl _ ht
    exact ⟨v,hv,B.shrink_injective (by rw [he,shrink_stretch])⟩
  obtain ⟨σ,hσ,hw⟩ := Affine.generic_embedding E P π hE hW hw hw'
  let y := σ ∘ Affine.point E P
  change B.shrink (y ∘ π) ∈ U at hw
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
    rw [shrink_stretch]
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

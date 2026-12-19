import ZilberPink.RamifiedIrreducible
import ZilberPink.LocalPacketMass

/-!
# The conjugating automorphism fixes the projected value

Different factors of the separable norm polynomial
cannot have a common root. Thus each lift determines
the projected conjugate to which it belongs.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation

private theorem unique_factor {s : Finset ℂ} {p : ℂ → Polynomial ℂ} (h : (∏ x ∈ s, p x).Separable)
    {x y z : ℂ} (hx : x ∈ s) (hy : y ∈ s) (h₁ : (p x).eval z = 0) (h₂ : (p y).eval z = 0) : x = y := by
  classical
  by_contra hn
  have hd : p x * p y ∣ ∏ x ∈ s, p x := by
    rw [← Finset.prod_pair hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
  obtain ⟨a,b,he⟩ := (h.of_dvd hd).isCoprime
  have hh := congrArg (fun p : Polynomial ℂ => p.eval z) he
  simp [h₁,h₂] at hh

variable {E : CoeffField}

theorem view_embed (p : Polynomial (𝓞 E)) : view (embed p) = p.map (base E) := Polynomial.map_map _ _ _

private theorem aut_eval (τ : ℂ ≃+* ℂ) (p : Polynomial ℂ) {x : ℂ} (hx : p.eval x = 0) :
    (p.map τ.toRingHom).eval (τ x) = 0 := by
  change (p.map τ.toRingHom).eval (τ.toRingHom x) = 0
  rw [eval_map,eval₂_at_apply,hx,map_zero]

variable [NumberField E] {F : Polynomial (Polynomial (𝓞 E))} {f : Polynomial (𝓞 E)} {z : ℂ}

theorem transitive_of_norm (hf : f.Monic) (hs : (f.map (base E)).Separable)
    (hz : (f.map (base E)).eval z = 0) (hi : Irreducible (embed (normPoly f F))) :
    (fiber (base E) F z).Separable ∧ Transitive E z (fiber (base E) F z) := by
  obtain ⟨s,_,hmem,he⟩ := normPoly_product hf (base E) hs F
  rw [← view_embed] at he
  have hz' := (hmem _).mpr hz
  let u := fiber (base E) F
  have hp : (∏ x ∈ s, u x).Separable := by rw [← he]; exact hi.separable.map
  refine ⟨hp.of_dvd (Finset.dvd_prod_of_mem _ hz'),?_⟩
  have hr (x : ℂ) (hx : (u z).eval x = 0) : (view (embed (normPoly f F))).eval x = 0 := by
    rw [he,eval_prod]
    exact Finset.prod_eq_zero hz' hx
  intro x y hx hy
  obtain ⟨τ,hτ,hxy⟩ := aut_root hi (hr x hx) (hr y hy)
  have hfix : τ.toRingHom.comp (base E) = base E := RingHom.ext (fun a => hτ (algebraMap (𝓞 E) E a))
  have hz'' : τ z ∈ s := by
    apply (hmem _).mpr
    have hh := aut_eval τ _ hz
    rwa [Polynomial.map_map,hfix] at hh
  have hx' := aut_eval τ _ hx
  rw [fiber_map,hfix,hxy] at hx'
  exact ⟨τ,hτ,unique_factor hp hz'' hz' hx' hy,hxy⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane

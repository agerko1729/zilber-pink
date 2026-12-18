import ZilberPink.DomainPolarization
import ZilberPink.IntegralConjugate
import ZilberPink.RemarkingDomain

/-!
# Integral markings for domain actions

A rational action on the generic domain with a finite-index
subgroup of integral elements of the generic group has both
an invariant lattice and an invariant rational polarization.
When the acting group contains monodromy, these define a
new marking on the variation.
-/

namespace ZilberPink.Coordinates

open DomainQuotient Set

variable {r : ℕ} {Γ H : Subgroup (RationalChange r)}

namespace RationalChange

variable (e : RationalChange r)

theorem conjugate_isometry {Q : Matrix (Fin r) (Fin r) ℚ}
    (hQ : ∀ t ∈ Γ, ∀ v u, pairing Q (t.l.mulVec v) (t.l.mulVec u) = pairing Q v u) :
    ∀ t ∈ e.conjugateGroup Γ, ∀ v u,
      pairing (e.pushPairing Q) (t.l.mulVec v) (t.l.mulVec u) = pairing (e.pushPairing Q) v u := by
  intro t ht v u
  have hm := (e.mem_conjugateGroup Γ t).mp ht
  have hx (x : Vec r) : (e⁻¹ * t * e).l.mulVec (e.v.mulVec x) = e.v.mulVec (t.l.mulVec x) := by
    simp only [mul_l, inv_l, Matrix.mulVec_mulVec, mul_assoc, lv, mul_one]
  rw [pairing_pushPairing, pairing_pushPairing, ← hx, ← hx]
  exact hQ _ hm _ _

theorem conjugate_mapsTo {G : Set (Mat r)} (hN : ∀ t ∈ Γ, MapsTo t.act G G) :
    ∀ t ∈ e.conjugateGroup Γ, MapsTo t.act (e.act '' G) (e.act '' G) := by
  rintro t ht _ ⟨g, hg, rfl⟩
  refine ⟨(e⁻¹ * t * e).act g, hN _ ((e.mem_conjugateGroup Γ t).mp ht) hg, ?_⟩
  change e.act (((e.reverse.comp t).comp e).act g) = t.act (e.act g)
  rw [comp_act, comp_act, act_reverse]

end RationalChange

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X}

theorem exists_referenceLattice (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
    (hD : ∀ e ∈ Γ, ∀ B ∈ frames (V.hodgeDomain z), e.l * B ∈ frames (V.hodgeDomain z))
    (hH : ∀ e ∈ H, e.l ∈ V.genericGroup z ∧ e.integral) (hi : H.relIndex Γ ≠ 0) :
    ∃ D : V.ReferenceLattice z,
      let W := D.variation hs
      let Γ' := D.e.conjugateGroup Γ
      (∀ e ∈ Γ', ∀ v u, pairing (W.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (W.Q z) v u) ∧
      (∀ e ∈ Γ', e.integral) ∧ (∀ e ∈ Γ', MapsTo e.act (W.genericGroup z) (W.genericGroup z)) := by
  obtain ⟨Q, hp, hQ⟩ := V.exists_invariant_polarization hs z hD hH hi
  obtain ⟨e, he⟩ := RationalChange.exists_integral_conjugate (fun t ht => (hH t ht).2) hi
  let D : V.ReferenceLattice z :=
    { e := e
      Q := Q
      integral := fun _ ht => he _ (hΓ ht)
      isometry := fun _ ht => hQ _ (hΓ ht)
      polarized := fun γ => hp _ ⟨_, V.transportedFrame_mem_hodgeDomain hs γ, rfl⟩
        (V.polarized_transportedFrame γ) }
  refine ⟨D, e.conjugate_isometry hQ, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact he t ht
  · rw [D.genericGroup_eq hs]
    exact e.conjugate_mapsTo (V.normalizes_of_preserves_domain hs z hD)

end Variation
end ZilberPink.Coordinates

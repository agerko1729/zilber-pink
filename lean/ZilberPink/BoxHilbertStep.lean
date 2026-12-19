import ZilberPink.BoxHilbertLifts

/-!
# Hilbert irreducibility survives the addition of an indeterminate

Two distinct members of a fixed finite list of polynomials remain
distinct eventually. Apply this also to the products of the
interpolated divisors.
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Filter
variable {R : Type} [CommRing R]
variable {ι : Type} {l : Filter ι}

theorem eventual_nonzero {A : ι → Type} [∀ i, CommRing (A i)] {φ : (i : ι) → R →+* A i}
    (h : ∀ x ≠ 0, ∀ᶠ i in l, φ i x ≠ 0) (f : Polynomial R) (hf : f ≠ 0) :
    ∀ᶠ i in l, mapRingHom (φ i) f ≠ 0 := by
  filter_upwards [h _ (leadingCoeff_ne_zero.mpr hf)] with i hi he
  apply hi
  change (φ i) (f.coeff f.natDegree) = 0
  rw [← coeff_map,show f.map (φ i) = 0 from he,coeff_zero]

variable [IsDomain R] [Algebra ℚ R] {K : ι → Type} [∀ i, Field (K i)] {φ : (i : ι) → R →+* K i}

theorem Good.polynomial (h : Good l φ) : Good l (fun i => mapRingHom (φ i)) := by
  classical
  refine ⟨eventual_nonzero h.nonzero,fun p hp hi => ?_⟩
  obtain ⟨S,hS⟩ := h.biDivisors p hp
  have he (u v : S) : ∀ᶠ i in l, biMap (φ i) (u.val * v.val) = biMap (φ i) p → u.val * v.val = p := by
    rcases eq_or_ne (u.val*v.val) p with h'|h'
    · exact .of_forall (fun _ _ => h')
    have hn := eventual_nonzero (eventual_nonzero h.nonzero) _ (sub_ne_zero.mpr h')
    filter_upwards [hn] with i hh h'
    exact (hh (by rw [map_sub,h',sub_self])).elim
  filter_upwards [hS,eventually_all.mpr fun u => eventually_all.mpr (he u)] with i hS he
  let a := biMap (φ i)
  have hm : (a p).Monic := hp.map _
  apply hm.irreducible_iff_natDegree.mpr
  refine ⟨fun hh => hi.not_isUnit ?_,fun f g hf hg hfg => ?_⟩
  · have hd : p.natDegree = 0 := (hp.natDegree_map _).symm.trans ((congrArg natDegree hh).trans natDegree_one)
    rw [eq_one_of_monic_natDegree_zero hp hd]
    exact isUnit_one
  obtain ⟨u,hu,hu'⟩ := hS f hf ⟨g,hfg.symm⟩
  obtain ⟨v,hv,hv'⟩ := hS g hg ⟨f,hfg.symm.trans (mul_comm _ _)⟩
  have hx : u*v = p := he ⟨u,hu⟩ ⟨v,hv⟩ (by rw [map_mul,hu',hv',hfg])
  rcases hi.isUnit_or_isUnit hx.symm with h|h
  · left
    exact natDegree_eq_zero_of_isUnit (hu' ▸ h.map a)
  · right
    exact natDegree_eq_zero_of_isUnit (hv' ▸ h.map a)

end
end ZilberPink.BoxHilbert

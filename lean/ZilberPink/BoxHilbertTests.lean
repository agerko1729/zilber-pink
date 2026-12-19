import ZilberPink.BoxHilbertDivisors

/-!
# Simultaneous finite tests for specialization
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Filter
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

abbrev Tests (R : Type) [CommRing R] := Finset R × Finset (Polynomial R)

def Tests.image (s : Tests R) (φ : R →+* A) : Tests A := by
  classical
  exact (s.1.image φ,s.2.image (mapRingHom φ))

structure Solves (s : Tests R) (φ : R →+* A) : Prop where
  nonzero : ∀ x ∈ s.1, x ≠ 0 → φ x ≠ 0
  irreducible : ∀ p ∈ s.2, p.Monic → Irreducible p → Irreducible (p.map φ)

theorem solves_equiv (s : Tests R) (φ : R ≃+* A) : Solves s φ.toRingHom :=
  ⟨fun _ _ hx he => hx (φ.injective (he.trans (map_zero _).symm)),
    fun _ _ _ hi => (MulEquiv.irreducible_iff (mapEquiv φ)).mpr hi⟩

theorem Solves.comp {s : Tests R} {φ : R →+* A} {ψ : A →+* B}
    (h : Solves s φ) (k : Solves (s.image φ) ψ) : Solves s (ψ.comp φ) := by
  classical
  constructor
  · exact fun x hx hn => k.nonzero _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩) (h.nonzero x hx hn)
  intro p hp hm hi
  rw [← Polynomial.map_map]
  exact k.irreducible _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩) (hm.map φ) (h.irreducible p hp hm hi)

theorem good_of_solves {K : Tests R → Type} [∀ i, CommRing (K i)] {φ : (i : Tests R) → R →+* K i}
    (h : ∀ i, Solves i (φ i)) : Good atTop φ := by
  classical
  constructor
  · intro x hx
    filter_upwards [eventually_ge_atTop (({x},∅):Tests R)] with i hi
    exact (h i).nonzero x (hi.1 (Finset.mem_singleton_self _)) hx
  · intro p hp hi
    filter_upwards [eventually_ge_atTop ((∅,{p}):Tests R)] with i hv
    exact (h i).irreducible p (hv.2 (Finset.mem_singleton_self _)) hp hi

theorem Good.solves {ι : Type} {l : Filter ι} {K : ι → Type} [∀ i, CommRing (K i)]
    {φ : (i : ι) → R →+* K i} (h : Good l φ) (s : Tests R) : ∀ᶠ i in l, Solves s (φ i) := by
  have hi (x : s.1) : ∀ᶠ i in l, x.val ≠ 0 → φ i x.val ≠ 0 := by
    by_cases hn : x.val = 0
    · exact .of_forall (fun _ hv => (hv hn).elim)
    exact (h.nonzero _ hn).mono fun _ hv _ => hv
  have hj (p : s.2) : ∀ᶠ i in l, p.val.Monic → Irreducible p.val → Irreducible (p.val.map (φ i)) := by
    by_cases hn : p.val.Monic ∧ Irreducible p.val
    · exact (h.irreducible _ hn.1 hn.2).mono fun _ hv _ _ => hv
    exact .of_forall (fun _ ha hb => (hn ⟨ha,hb⟩).elim)
  filter_upwards [eventually_all.mpr hi,eventually_all.mpr hj] with i hi hj
  exact ⟨fun x hx => hi ⟨x,hx⟩,fun x hx => hj ⟨x,hx⟩⟩

end
end ZilberPink.BoxHilbert

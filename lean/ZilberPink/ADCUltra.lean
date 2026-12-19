import ZilberPink.ADCRatio
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Topology.Irreducible

/-!
# A generic scalar coordinate

A generic point can be represented by evaluation in an
ultraproduct. The coefficients of the resulting fraction
remain in the original coefficient ring.
-/

namespace ZilberPink.Specialization

open Set Filter

variable {X R : Type} [TopologicalSpace X] [CommRing R] [IsDomain R]

private theorem exists_generic_ultrafilter {Y : Set X} (h : IsIrreducible Y) :
    ∃ L : Ultrafilter X, ∀ U : Set X, IsOpen U → (Y ∩ U).Nonempty → Y ∩ U ∈ (L : Filter X) := by
  let l : Filter X :=
    { sets := {A | ∃ U, IsOpen U ∧ (Y ∩ U).Nonempty ∧ Y ∩ U ⊆ A}
      univ_sets := ⟨univ,isOpen_univ,by simpa only [inter_univ] using h.1,subset_univ _⟩
      sets_of_superset := by
        rintro _ _ ⟨U,ho,hn,hs⟩ he
        exact ⟨U,ho,hn,hs.trans he⟩
      inter_sets := by
        rintro _ _ ⟨U,ho,hn,hs⟩ ⟨V,hp,hm,ht⟩
        exact ⟨U ∩ V,ho.inter hp,h.2 U V ho hp hn hm,fun _ hx =>
          ⟨hs ⟨hx.1,hx.2.1⟩,ht ⟨hx.1,hx.2.2⟩⟩⟩ }
  haveI : NeBot l := by
    refine neBot_iff.mpr fun he => ?_
    have hh : ∅ ∈ l := by rw [he]; exact mem_bot
    obtain ⟨_,_,⟨x,hx⟩,ht⟩ := hh
    exact ht hx
  exact ⟨Ultrafilter.of l,fun U ho hn => Ultrafilter.of_le l ⟨U,ho,hn,Subset.rfl⟩⟩

theorem ratio_of_irreducible {Y D : Set X} (hY : IsIrreducible Y) (ho : IsOpen D)
    (he : (Y ∩ D).Nonempty) (h : X → R →+* ℂ) (hf : ∀ b, IsOpen {x ∈ D | h x b ≠ 0})
    (f : X → ℂ) (E : Set (Polynomial R))
    (hu : ∀ x ∈ Y ∩ D, ∀ w, w = f x ↔ ∀ q ∈ E, q.eval₂ (h x) w = 0) :
    ∃ a b : R, (∃ x ∈ Y ∩ D, h x b ≠ 0) ∧ ∀ x ∈ Y ∩ D, h x b ≠ 0 → f x = h x a / h x b := by
  obtain ⟨L,hL⟩ := exists_generic_ultrafilter hY
  let ρ : R →+* (X → ℂ) :=
    { toFun := fun b x => h x b
      map_one' := funext fun x => map_one (h x)
      map_zero' := funext fun x => map_zero (h x)
      map_add' := fun a b => funext fun x => map_add (h x) a b
      map_mul' := fun a b => funext fun x => map_mul (h x) a b }
  let π : (X → ℂ) →+* Germ (L : Filter X) ℂ := Germ.coeRingHom _
  let ι := π.comp (algebraMap ℂ (X → ℂ))
  let g := π.comp ρ
  have hd : ∀ᶠ x in (L : Filter X), x ∈ Y ∩ D := hL D ho he
  have h₀ (b : R) : g b = 0 ↔ ∀ᶠ x in (L : Filter X), h x b = 0 := Germ.coe_eq
  have hk (x : X) (hx : x ∈ Y ∩ D) : RingHom.ker g ≤ RingHom.ker (h x) := by
    intro b hb
    change h x b = 0
    by_contra hn
    obtain ⟨u,hu,hu'⟩ := ((h₀ b).mp hb |>.and (hL _ (hf b) ⟨x,hx.1,hx.2,hn⟩)).exists
    exact hu'.2.2 hu
  have hq (q : Polynomial R) (hq : q ∈ E) : q.eval₂ g (π f) = 0 := by
    rw [← Polynomial.hom_eval₂]
    refine Germ.coe_eq.mpr (hd.mono fun x hx => ?_)
    let v := Pi.evalRingHom (fun _ : X => ℂ) x
    change v (q.eval₂ ρ f) = 0
    rw [Polynomial.hom_eval₂]
    exact (hu x hx _).mp rfl q hq
  obtain ⟨x,hx⟩ := he
  obtain ⟨a,b,hb,hw⟩ := ratio_of_uniqueness ι g (π f) h f ⟨x,hx,hk x hx⟩
    (fun x hx w h' => (hu x hx w).mpr fun q hy => h' q (hq q hy))
  have hn : ∀ᶠ x in (L : Filter X), h x b ≠ 0 := Ultrafilter.eventually_not.mpr ((h₀ b).not.mp hb)
  exact ⟨a,b,(hd.and hn).exists,fun x hx => hw x hx (hk x hx)⟩

end ZilberPink.Specialization

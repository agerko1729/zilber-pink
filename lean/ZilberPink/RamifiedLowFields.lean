import ZilberPink.RamifiedDatum
import ZilberPink.LocalPacketCoefficients

/-!
# Uniformly fixing low coefficient fields

A finite family of low-height polynomial sequences
admits common fields and primes above two satisfying
the bounds used in the plane-cover construction.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation Filter Coordinates
open scoped Topology

theorem low_of_subpower {T : ℕ → Datum} {l : Filter ℕ} {u b : ℕ → ℕ}
    (hu : Tendsto u l atTop) (hb : Subpower l b u) (h : ∀ᶠ a in l, (T a).Bounded (b a)) : Low l u T := by
  intro δ hδ
  filter_upwards [h,(subpower_iff_rpow hu).mp hb _ hδ] with a h h'
  exact ⟨h.1.trans h',h.2.1.mono h',h.2.2.trans (Real.exp_le_exp.mpr h')⟩

theorem exists_low_coefficients {n : ℕ} {ι : Type} [Finite ι] {l : Filter ℕ} {u : ℕ → ℕ}
    {p : ℕ → ι → MvPolynomial (Fin n) ℂ} (hu : Tendsto u l atTop) (h : ∀ i, LowHeight l u (fun a => p a i)) :
    ∃ T : ℕ → Datum, Low l u T ∧ ∀ᶠ a in l, (T a).k = 2 ∧ ∀ i j, (p a i).coeff j ∈ (T a).E := by
  classical
  obtain ⟨b,hb,h⟩ := low_coefficient_fields hu h
  let S := fun a (D : Datum) => D.Bounded (b a) ∧ D.k = 2 ∧ ∀ i j, (p a i).coeff j ∈ D.E
  have hw (a : ℕ) : ∃ D, (∃ D, S a D) → S a D := by
    by_cases h : ∃ D, S a D
    · obtain ⟨D,h⟩ := h
      exact ⟨D,fun _ => h⟩
    obtain ⟨D,_⟩ := exists_datum Gaussian.field le_rfl
    exact ⟨D,fun he => (h he).elim⟩
  choose T hT using hw
  have he : ∀ᶠ a in l, S a (T a) := by
    filter_upwards [h] with a h
    obtain ⟨E,hE,hG,hmem,hd,hgen⟩ := h
    letI := hE
    apply hT
    obtain ⟨P,hP,hp⟩ := exists_prime E
    let D : Datum := ⟨E,hE,hG,P,hP,2,by decide,hp⟩
    have hd' : (Module.finrank ℚ E:ℝ) ≤ b a := Nat.cast_le.mpr hd
    have hone : (1:ℝ) ≤ Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=E)
    refine ⟨D,⟨hd',hgen,?_⟩,rfl,hmem⟩
    change (2:ℝ) ≤ Real.exp (b a)
    linarith [Real.add_one_le_exp (b a)]
  exact ⟨T,low_of_subpower hu hb (he.mono fun _ h => h.1),he.mono fun _ h => h.2⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane

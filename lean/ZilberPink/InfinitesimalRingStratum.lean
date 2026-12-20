import ZilberPink.InfinitesimalSpectrum
import ZilberPink.InfinitesimalRingRank

/-!
# Normalized split data on the open locus of a specialization
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] {φ ψ : K →+* ℂ} {d : Fin r → ℤ} {m : ℤ}

variable {l n : ℕ} {w : Slots d l → K} {u : Fin l → K}
    {g : Vec n → Space d l} {q : Vec n → Fin l → ℂ} {a b : Vec n}

theorem Specializes.onProfile (h : Specializes φ ψ) (hs : OnProfile g q a)
    (h₁ : φ ∘ w = g a) (h₂ : ψ ∘ w = g b) (h₃ : φ ∘ u = q a) (h₄ : ψ ∘ u = q b)
    (hi : Injective (q b)) (he : (framePart (g b)).det ≠ 0) : OnProfile g q b := by
  have hf : Injective (φ ∘ u) := h₃.symm ▸ hs.distinct
  have hg : Injective (ψ ∘ u) := h₄.symm ▸ hi
  have hp : roots u φ = punctures q a := by rw [roots,punctures,h₃]
  have ht : roots u ψ = punctures q b := by rw [roots,punctures,h₄]
  have hd : scalarPart (g b) = polePolynomial (punctures q b) := by
    have hk : (scalarPart w).map φ = polePolynomial (roots u φ) := by rw [map_scalarPart,h₁,hp,hs.denominator]
    simpa only [map_scalarPart,h₂,ht] using h.denominator hf hg hk
  refine ⟨hi,he,hd,?_⟩
  rw [← ht]
  refine h.normal (N := matrixPart w) (A := fun z => system d l (g a,z)) hf hg ?_ ?_ ?_ (by rw [hp]; exact hs.normal)
  · rw [map_matrixPart,h₁]
    exact matrix_profile (g a)
  · rw [map_matrixPart,h₁,hp]
    exact central_clears (g a) hs.denominator
  rw [map_matrixPart,h₂,ht]
  exact central_clears (g b) hd

theorem eventually_open (hs : OnProfile g q a) (hg : ContinuousAt g a) (hq : ContinuousAt q a) :
    ∀ᶠ b in 𝓝 a, Injective (q b) ∧ (framePart (g b)).det ≠ 0 := by
  have hne (i j : Fin l) : ∀ᶠ b in 𝓝 a, i ≠ j → q b i ≠ q b j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hc (k : Fin l) : ContinuousAt (fun b => q b k) a := (continuous_apply k).continuousAt.comp hq
    have he := ((hc i).sub (hc j)).eventually_ne (sub_ne_zero.mpr (hs.distinct.ne h))
    exact he.mono fun _ h' _ => sub_ne_zero.mp h'
  have ht : ContinuousAt (fun b => (framePart (g b)).det) a :=
    continuous_id.matrix_det.continuousAt.comp ((analytic_frame (g a)).continuousAt.comp hg)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hne i)),ht.eventually_ne hs.frame] with b hb hn
  exact ⟨fun i j he => by by_contra hh;exact hb i j hh he,hn⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian

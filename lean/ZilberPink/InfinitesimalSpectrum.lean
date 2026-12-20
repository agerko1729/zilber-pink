import ZilberPink.InfinitesimalDenominator
import ZilberPink.InfinitesimalFiberValues

/-!
# Normalization persists when specializing a family of split systems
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

variable {l : ℕ} {u : Fin l → K} {N : PM r K}

theorem Specializes.profile (h : Specializes φ ψ) (hd : Profile d m (specialize φ N)) :
    Profile d m (specialize ψ N) := by
  apply profile_iff.mpr
  intro i j k hk
  have he := profile_iff.mp hd i j k hk
  change ((N i j).map φ).coeff k = 0 at he
  change ((N i j).map ψ).coeff k = 0
  rw [Polynomial.coeff_map] at he ⊢
  exact h _ he

theorem Specializes.denominator (h : Specializes φ ψ) {D : Polynomial K}
    (hf : Injective (φ ∘ u)) (hg : Injective (ψ ∘ u)) (he : D.map φ = polePolynomial (roots u φ)) :
    D.map ψ = polePolynomial (roots u ψ) := by
  rw [← map_product φ u hf] at he
  rw [← map_product ψ u hg]
  ext k
  rw [Polynomial.coeff_map,Polynomial.coeff_map]
  apply h.eq
  simpa only [Polynomial.coeff_map] using congrArg (fun q : Polynomial ℂ => q.coeff k) he

/-- Label the punctures in the coefficient ring. Distinctness is
required after specialization. Neither algebraicity of the original
point nor injectivity of the original specialization is assumed. -/
theorem Specializes.normal (h : Specializes φ ψ) (hf : Injective (φ ∘ u)) (hg : Injective (ψ ∘ u))
    (hn : Profile d ((l:ℤ)-1) (specialize φ N)) (ha : Clears (roots u φ) 1 (specialize φ N) A)
    (hb : Clears (roots u ψ) 1 (specialize ψ N) B) (hs : NormalSplit (roots u φ) A d) :
    NormalSplit (roots u ψ) B d := by
  have h₁ := card_roots φ u hf
  have h₂ := card_roots ψ u hg
  have hN : Profile d (((roots u φ).card:ℤ)-1) (specialize φ N) := by rwa [h₁]
  have hM : Profile d (((roots u ψ).card:ℤ)-1) (specialize ψ N) := by rw [h₂];exact h.profile hn
  obtain ⟨ht,he⟩ := (normal_iff hN ha).mp hs
  apply (normal_iff hM hb).mpr
  constructor
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    have hk := ht _ (mem_roots φ u i)
    rw [map_residue φ u hf] at hk
    rw [Function.comp_apply,map_residue ψ u hg]
    exact h.spectrum_scaled (factor_ne φ u hf i) (factor_ne ψ u hg i) hk
  rw [h₁,← map_last φ] at he
  rw [h₂,← map_last ψ]
  exact h.spectrum he

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian

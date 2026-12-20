import ZilberPink.InfinitesimalCharacteristic
import ZilberPink.FlagRank

/-!
# Normalized spectra and rank at a specialization of a complex point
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
variable {K : Type} [CommRing K] {d : Fin r → ℤ} {m : ℤ}

variable {φ ψ : K →+* ℂ}

def Specializes (φ ψ : K →+* ℂ) : Prop := ∀ a, φ a = 0 → ψ a = 0

theorem Specializes.eq (h : Specializes φ ψ) {a b : K} (he : φ a = φ b) : ψ a = ψ b := by
  have ht := h (a-b) (by rw [map_sub,he,sub_self])
  rwa [map_sub,sub_eq_zero] at ht

theorem Specializes.rational (h : Specializes φ ψ) {a : K} {q : ℚ} (he : φ a = q) : ψ a = q := by
  have hn : (q.den:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hh : φ (a*(q.den:K)) = φ (q.num:K) := by rw [map_mul,map_natCast,map_intCast,he,Rat.cast_def,div_mul_cancel₀ _ hn]
  rw [Rat.cast_def,eq_div_iff hn]
  simpa only [map_mul,map_natCast,map_intCast] using h.eq hh

theorem Specializes.spectrum (h : Specializes φ ψ) {T : Matrix (Fin r) (Fin r) K}
    (hT : UnitSpectrum (T.map φ)) : UnitSpectrum (T.map ψ) := by
  obtain ⟨q,hq⟩ := rational_characteristic hT
  apply spectrum_of_charpoly hT
  ext k
  rw [Matrix.charpoly_map,Matrix.charpoly_map,Polynomial.coeff_map,Polynomial.coeff_map]
  have ht := congrArg (fun p : Polynomial ℂ => p.coeff k) hq.symm
  simp only [Matrix.charpoly_map,Polynomial.coeff_map] at ht
  exact (h.rational ht).trans ht.symm

theorem Specializes.rank {I J : Type} [Fintype I] [Fintype J] (h : Specializes φ ψ) (A : Matrix I J K) :
    (A.map ψ).rank ≤ (A.map φ).rank := by
  let g := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let k := (A.map ψ).rank
  obtain ⟨s,t,he⟩ := (FlagRank.rank_iff_minor ((A.map ψ).submatrix g f) k).mp ((A.map ψ).rank_submatrix g f).ge
  rw [← (A.map φ).rank_submatrix g f]
  apply (FlagRank.rank_iff_minor _ k).mpr
  let B := (A.submatrix g f).submatrix s t
  refine ⟨s,t,fun hh => he ?_⟩
  change (ψ.mapMatrix B).det = 0
  rw [← ψ.map_det]
  exact h _ (by rw [φ.map_det];exact hh)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian

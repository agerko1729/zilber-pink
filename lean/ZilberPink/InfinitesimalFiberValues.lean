import ZilberPink.InfinitesimalNormal
import ZilberPink.InfinitesimalBaseChange

/-!
# One formula for the residues on every split fiber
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
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

def roots (u : Fin l → K) (φ : K →+* ℂ) := Finset.univ.image (φ ∘ u)
def product (u : Fin l → K) := ∏ i : Fin l, (Polynomial.X - Polynomial.C (u i))
def factor (u : Fin l → K) (i : Fin l) := ∏ j ∈ Finset.univ.erase i, (u i - u j)

variable (u : Fin l → K) (hi : Injective (φ ∘ u))

theorem mem_roots (i : Fin l) : φ (u i) ∈ roots u φ := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

include hi in
theorem card_roots : (roots u φ).card = l := by
  rw [roots,Finset.card_image_of_injective _ hi,Finset.card_fin]

include hi in
theorem map_product : (product u).map φ = polePolynomial (roots u φ) := by
  rw [product,Polynomial.map_prod,polePolynomial,roots,Finset.prod_image hi.injOn]
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Function.comp_apply]

include hi in
theorem map_factor (i : Fin l) : φ (factor u i) = poles ((roots u φ).erase (φ (u i))) (φ (u i)) := by
  have he : (roots u φ).erase (φ (u i)) = (Finset.univ.erase i).image (φ ∘ u) := by
    ext t
    simp only [roots,Finset.mem_erase,Finset.mem_image,Finset.mem_univ,true_and,and_true]
    constructor
    · rintro ⟨hn,j,rfl⟩
      exact ⟨j,fun h => hn (by rw [h];rfl),rfl⟩
    rintro ⟨j,hn,rfl⟩
    exact ⟨hi.ne hn,⟨j,rfl⟩⟩
  rw [factor,map_prod,he,poles,Finset.prod_image hi.injOn]
  simp only [map_sub,Function.comp_apply]

include hi in
theorem factor_ne (i : Fin l) : φ (factor u i) ≠ 0 := by
  rw [map_factor φ u hi]
  exact (poles_ne_zero _ _).mpr (Finset.notMem_erase _ _)

include hi in
theorem map_residue (N : PM r K) (i : Fin l) :
    residue (roots u φ) (specialize φ N) (φ (u i)) =
      (φ (factor u i))⁻¹ • (N.map (Polynomial.evalRingHom (u i))).map φ := by
  rw [map_factor φ u hi,residue,map_value]

def last (d : Fin r → ℤ) (m : ℤ) (N : PM r K) : Matrix (Fin r) (Fin r) K :=
  diagonal (fun i => (d i:K)) - Matrix.of fun i j =>
    if 0 ≤ m-1+d i-d j then (N i j).coeff (m-1+d i-d j).toNat else 0

theorem map_last (d : Fin r → ℤ) (m : ℤ) (N : PM r K) :
    (last d m N).map φ = indices d - topMatrix d m (specialize φ N) := by
  ext i j
  simp only [last,Matrix.map_apply,Matrix.sub_apply,diagonal_apply,indices,topMatrix,topValue,map_sub]
  change φ (if i=j then (d i:K) else 0) - φ (if 0 ≤ m-1+d i-d j then _ else 0) =
    (if i=j then (d i:ℂ) else 0) - (if 0 ≤ m-1+d i-d j then ((N i j).map φ).coeff _ else 0)
  split_ifs <;> simp only [map_intCast,map_zero,Polynomial.coeff_map]

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian

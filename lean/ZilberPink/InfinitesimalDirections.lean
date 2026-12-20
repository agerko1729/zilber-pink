import ZilberPink.InfinitesimalResidual

/-!
# The linear equations on tangent directions over the coefficient ring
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

variable {I J T : Type} [Fintype J] [DecidableEq J] [Fintype T]

def residualMap (L : Matrix I J K) (s : J → I) : (I → K) →ₗ[K] (I → K) where
  toFun y := residual L y s
  map_add' y z := by
    have he : (y+z) ∘ s = y ∘ s + z ∘ s := rfl
    simp only [residual,he,mulVec_add,smul_add]
    abel
  map_smul' c y := by
    have he : (c • y) ∘ s = c • (y ∘ s) := rfl
    simp only [residual,he,mulVec_smul,RingHom.id_apply,smul_sub,smul_comm (L.submatrix s id).det c]

abbrev Tests (d : Fin r → ℤ) (m : ℤ) := (Columns d m → Rows d m) × Rows d m

def directions (d : Fin r → ℤ) (m : ℤ) (D : Polynomial K) (N : PM r K) (x : K)
    (M : T → PM r K) (H : T → Matrix (Fin r) (Fin r) K) : Matrix (Tests d m) T K :=
  fun j k => equations d m D N (M k) x (H k) j.1 j.2

theorem entry_sum (C : T → PM r ℂ) (E : T → Mat r) (v : T → ℂ) :
    record d m (∑ k, v k • C k) (∑ k, v k • E k) = ∑ k, v k • record d m (C k) (E k) := by
  funext j
  cases j <;> simp only [record,Sum.elim_inl,Sum.elim_inr,coefficients,Matrix.sum_apply,Matrix.smul_apply,
    Finset.sum_apply,Pi.smul_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_smul]

theorem directions_apply (D : Polynomial K) (N : PM r K) (x : K) (M : T → PM r K)
    (H : T → Matrix (Fin r) (Fin r) K) (v : T → ℂ) (s : Columns d m → Rows d m) (i : Rows d m) :
    ((directions d m D N x M H).map φ).mulVec v (s,i) =
      residual ((matrix d m D N x).map φ)
        (record d m (∑ k, v k • specialize φ (M k)) (∑ k, v k • (H k).map φ)) s i := by
  let L := matrix d m D N x
  let g := residualMap (L.map φ) s
  rw [entry_sum]
  change _ = g (∑ k, v k • record d m (specialize φ (M k)) ((H k).map φ)) i
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  change (φ ∘ residual L (entry d m (M k) (H k)) s) i * v k = _
  rw [map_residual,map_entry,mul_comm]
  rfl

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian

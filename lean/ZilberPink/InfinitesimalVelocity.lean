import ZilberPink.InfinitesimalChart

/-!
# Linearity in the velocities of all coefficient and frame coordinates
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

def scalarLinear (d : Fin r → ℤ) (l : ℕ) : (Slots d l → ℂ) →ₗ[ℂ] Polynomial ℂ where
  toFun := scalarPart
  map_add' u v := by simp only [scalarPart,Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c u := by simp only [scalarPart,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,Polynomial.smul_monomial]

def matrixLinear (d : Fin r → ℤ) (l : ℕ) : (Slots d l → ℂ) →ₗ[ℂ] PM r ℂ where
  toFun := matrixPart
  map_add' u v := (assemble d (l-1)).map_add (fun j => u (.inr (.inl j))) (fun j => v (.inr (.inl j)))
  map_smul' c u := (assemble d (l-1)).map_smul c (fun j => u (.inr (.inl j)))

def velocityLinear (d : Fin r → ℤ) (l : ℕ) (D : Polynomial ℂ) (N : PM r ℂ) :
    (Slots d l → ℂ) →ₗ[ℂ] PM r ℂ where
  toFun v := D • matrixLinear d l v - scalarLinear d l v • N
  map_add' u v := by simp only [map_add,add_smul,smul_add];abel
  map_smul' c v := by simp only [map_smul,RingHom.id_apply,smul_sub,smul_assoc,smul_comm D c]

def initialLinear (d : Fin r → ℤ) (l : ℕ) (D : Polynomial ℂ) (x : ℂ) (U : Mat r) :
    (Slots d l → ℂ) →ₗ[ℂ] Mat r where
  toFun v := initial D x U v
  map_add' u v := by simp only [initial,show framePart (u+v) = framePart u + framePart v from rfl,add_mul,smul_add]
  map_smul' c u := by
    simp only [initial,show framePart (c • u) = c • framePart u from rfl,smul_mul_assoc,RingHom.id_apply,
      smul_comm (D.eval x) c]

private theorem combination {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (g : (Slots d l → ℂ) →ₗ[ℂ] Y) (v : Slots d l → ℂ) :
    ∑ k, v k • g (φ ∘ Pi.single k 1) = g v := by
  simp_rw [← map_smul g]
  rw [← map_sum]
  congr 1
  funext i
  simp [Pi.single_apply,apply_ite,Finset.sum_apply]

theorem velocity_sum (D : Polynomial K) (N : PM r K) (v : Slots d l → ℂ) :
    ∑ k, v k • specialize φ (velocity D N (Pi.single k 1)) = velocity (D.map φ) (specialize φ N) v := by
  simp_rw [map_velocity]
  exact combination φ (velocityLinear d l _ _) v

theorem initial_sum (D : Polynomial K) (x : K) (U : Matrix (Fin r) (Fin r) K) (v : Slots d l → ℂ) :
    ∑ k, v k • (initial D x U (Pi.single k 1)).map φ = initial (D.map φ) (φ x) (U.map φ) v := by
  simp_rw [map_initial]
  exact combination φ (initialLinear d l _ _ _) v

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian

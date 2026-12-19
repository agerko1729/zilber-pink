import ZilberPink.CauchyGateMatrix
import ZilberPink.CauchyGateSteps

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open FrameTaylor CauchyGate
variable (σ : ℂ ≃+* ℂ) {I : Type}

theorem map_series (F : ℕ → Matrix I I ℂ) (d : ℕ) :
    (series F d).map σ.toRingHom = series (fun j => (F j).map σ.toRingHom) d := by
  ext i j
  simp only [Matrix.map_apply,series]
  split <;> simp

variable [DecidableEq I]

theorem map_shift (p q : ℂ) (d l : ℕ) :
    (shift I p q d l).map σ.toRingHom = shift I (σ p) (σ q) d l := by
  ext i j
  simp only [Matrix.map_apply,shift]
  split <;> simp

@[simp] theorem onPermutation (e : Equiv.Perm I) (i j : I) :
    σ (e.permMatrix ℂ i j) = e.permMatrix ℂ i j := by
  change σ (if _ then 1 else 0) = if _ then 1 else 0
  split <;> simp

variable [Fintype I]

theorem map_register (e : Equiv.Perm I) (d : ℕ) :
    (register I d e).map σ.toRingHom = register I d e :=
  Matrix.ext fun i j => onPermutation σ _ i j

theorem map_transport (p q : ℂ) (A B : ℕ → Matrix I I ℂ) (d l : ℕ) :
    (transport p q A B d l).map σ.toRingHom =
    transport (σ p) (σ q) (fun j => (A j).map σ.toRingHom) (fun j => (B j).map σ.toRingHom) d l := by
  simp only [transport,Matrix.map_mul,map_series,map_shift]

theorem map_inverse (A B : Matrix I I ℂ) :
    ((gate A B)⁻¹).map σ.toRingHom = (gate (A.map σ.toRingHom) (B.map σ.toRingHom))⁻¹ := by
  simp [inv_gate,Matrix.fromBlocks_map,Matrix.map_sub,Matrix.map_add,Matrix.map_mul]

end
end ZilberPink.FrameConjugate

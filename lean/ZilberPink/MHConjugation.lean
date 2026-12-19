import ZilberPink.MHComponents
import ZilberPink.LocalLieExp

/-!
# Finiteness on the centralizer of the Lie algebra

The action of a possibly disconnected rational matrix
group on matrices commuting with its Lie algebra has
finite image. No rationality of the matrices being acted
on is required.
-/

namespace ZilberPink.Coordinates.RationalGroup

open Set Filter NormedSpace
open scoped Topology

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G)
include hG

theorem finite_image_of_exp {Y : Type*} {F : Mat r → Y}
    (h : ∀ A ∈ G, ∀ X ∈ lie G, F (A * exp X) = F A) : (F '' G).Finite := by
  obtain ⟨L, _, _, he⟩ := hG.exists_local_exp
  apply hG.finite_image_of_locally_constant
  intro A hA
  obtain ⟨C, hC, hac, hca⟩ := hG.inverse_mem A hA
  have ht : Tendsto (fun B : Mat r => C * B) (𝓝 A) (𝓝 1) := by
    simpa only [hca] using (show Continuous (fun B : Mat r => C * B) by fun_prop).tendsto A
  filter_upwards [ht.eventually he] with B hb hB
  have hh := h A hA _ (L (C * B)).property
  rwa [hb (hG.mul_mem C hC B hB), ← mul_assoc, hac, one_mul] at hh

theorem finite_conjugations {U : Set (Mat r)} (h : ∀ X ∈ lie G, ∀ T ∈ U, Commute X T) :
    ((fun A : Mat r => fun T : U => A * T.val * A⁻¹) '' G).Finite := by
  apply hG.finite_image_of_exp
  intro A _ X hX
  funext T
  have hc := (h X hX T.val T.property).exp_left.eq
  have hd := isUnit_iff_ne_zero.mpr (hG.det_ne (hG.exp_mem hX))
  change A * exp X * T.val * (A * exp X)⁻¹ = A * T.val * A⁻¹
  rw [Matrix.mul_inv_rev, mul_assoc A, hc, ← mul_assoc A,
    mul_assoc _ (exp X), ← mul_assoc (exp X), Matrix.mul_nonsing_inv _ hd, one_mul]

theorem finite_conjugate_orbit {T : Mat r} (h : ∀ X ∈ lie G, Commute X T) :
    ((fun A : Mat r => A * T * A⁻¹) '' G).Finite := by
  let U : Set (Mat r) := {T}
  have hf := hG.finite_conjugations (U := U) (fun X hX Y hY => by
    rw [show Y = T from hY]
    exact h X hX)
  have hk := hf.image (fun f : U → Mat r => f ⟨T, rfl⟩)
  rwa [← image_comp] at hk

end ZilberPink.Coordinates.RationalGroup

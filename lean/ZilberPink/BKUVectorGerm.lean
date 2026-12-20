import ZilberPink.BKUVectorLocal
import ZilberPink.AATComparison

/-!
# Uniform local loss over generic groups in a marking

An integral isometric copy of a generic group can be used
wherever it contains the marked point group. The bit loss
is determined by the intrinsic height of the generic group.
-/

namespace ZilberPink.Coordinates.Variation

open Tensor Tensor.BKUDetector
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {i x : X}

theorem near_localVectorDetection (hs : M.Smooth) (hi : x ∈ V.patch i) (m k : ℕ) :
    ∃ N : ℕ, M.Near x (fun y => ∀ (Y : Subvariety X) (s : V.GenericMark i Y),
      V.markedGroup i y ⊆ s.group → ∀ b : ℕ, V.intrinsicHeight Y ≤ 2^b →
        DetectsWithLoss s.group (operators s.rational) m k (N*(1+b))) := by
  obtain ⟨C,hC⟩ := V.near_intrinsicHeight hs hi
  obtain ⟨L,hL⟩ := point_detects V.weight V.label m k
  refine ⟨L*(1+C),hC.mono ?_⟩
  intro y hy Y s hsub b hb
  have he : s.e.act '' V.markedGroup s.x s.x = s.group :=
    s.e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
  have ht : s.height ≤ C*V.intrinsicHeight Y := by
    apply (hy Y s.x s.mem s.generic s.e s.integral s.isometry ?_).1
    rwa [he]
  have hh : s.height ≤ 2^(C+b) := by
    rw [pow_add]
    exact ht.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le hb)
  apply (hL s.polarized hh).mono
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith only [Nat.zero_le (C*b)]

end
end ZilberPink.Coordinates.Variation

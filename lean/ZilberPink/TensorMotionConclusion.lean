import ZilberPink.TensorMotionTraces
import ZilberPink.EllipticMotionConclusion
import ZilberPink.ConjugateTannakaDescent

/-!
# Integral conjugate traces after finite index restriction and tensor subquotients
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Matrix AffineLine PathCover Infinitesimal Equations.Filtered Tannakian Arithmetic ConjugateReturn
namespace MovingSystem

variable {P : Finset ℂ} {s : ℕ} {I : Type} {d : I → ℕ} {x : Space P}
    (V : ∀ i, Variation (model P) (d i)) (W : Variation (model P) s)
    (hV : ∀ i, OmitsDisks (V i) (planePoint x))

include hV in
theorem of_joint_power {m : ℕ} (hm : 0 < m)
    (h : powerTrace m (W.piMatrices ((model P).point x)) ∈ joint (fun i => (V i).piMatrices ((model P).point x))) :
    OmitsDisks W (planePoint x) := by
  apply of_plane_power V W hV hm
  let e := (MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)).symm.toMonoidHom
  have he {r} (U : Variation (model P) r) :
      (U.piMatrices ((model P).point x)).comp e = U.loopMatrices (classicalLine P) (planePoint x) := by
    apply MonoidHom.ext
    intro g
    have hu : planeLoops x (e g) = g := (MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)).apply_symm_apply g
    rw [MonoidHom.comp_apply,← planeLoops_matrix,hu]
  have hu (f : (model P).Loops x → ℂ) (hf : f ∈ joint (fun i => (V i).piMatrices ((model P).point x))) :
      f ∘ e ∈ joint (fun i => (V i).loopMatrices (classicalLine P) (planePoint x)) := by
    unfold joint at hf
    induction hf using Algebra.adjoin_induction with
    | mem _ hj =>
      obtain ⟨⟨i,j⟩,rfl⟩ := hj
      change entry ((V i).piMatrices _) j ∘ e ∈ _
      rw [← entry_comp,he]
      exact coefficients_le_joint _ i (entry_mem _ _)
    | algebraMap c => exact (joint _).algebraMap_mem c
    | add _ _ _ _ h₁ h₂ => exact (joint _).add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact (joint _).mul_mem h₁ h₂
  have hh : powerTrace m (W.piMatrices ((model P).point x)) ∘ e = powerTrace m (W.loopMatrices (classicalLine P) (planePoint x)) := by
    funext g
    simp only [Function.comp_apply,powerTrace,← he W,MonoidHom.comp_apply,map_pow]
  rw [← hh]
  exact hu _ h

include hV in
theorem of_joint_restriction (H : Subgroup ((model P).Loops x)) (hi : H.FiniteIndex)
    (h : matrixTrace ((W.piMatrices ((model P).point x)).comp H.subtype) ∈
      joint (fun i => ((V i).piMatrices ((model P).point x)).comp H.subtype)) :
    OmitsDisks W (planePoint x) := by
  have hm (g : (model P).Loops x) : g^H.index.factorial ∈ H :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd hi.index_ne_zero g (fun _ hm hn => Nat.dvd_factorial hm hn)
  exact of_joint_power V W hV (Nat.factorial_pos H.index) (powerTrace_mem_of_restriction _ _ H hm h)

theorem of_virtual_tensor {r} {U : Variation (model P) r} (hU : OmitsDisks U (planePoint x))
    (h : VirtuallyTensorSubquotient (U.piMatrices ((model P).point x)) (W.piMatrices ((model P).point x))) :
    OmitsDisks W (planePoint x) := by
  obtain ⟨H,hi,ht⟩ := h
  exact of_joint_restriction (fun _ : Unit => U) W (fun _ => hU) H hi (coefficients_le_joint _ () ht.character_mem)

/-- No arithmetic condition on the base, the mark or the fixed factors. -/
theorem of_rank_two_family (hd : ∀ i, d i ≤ 2) (H : Subgroup ((model P).Loops x)) (hi : H.FiniteIndex)
    (h : matrixTrace ((W.piMatrices ((model P).point x)).comp H.subtype) ∈
      joint (fun i => ((V i).piMatrices ((model P).point x)).comp H.subtype)) (w : punctured P) :
    OmitsDisks W w :=
  ScottMotion.omitsDisks_change
    (of_joint_restriction V W (fun i => EllipticMotion.of_rank_le_two (V i) (hd i) _) H hi h) w

theorem realization_of_rank_two_tensor {r : ℕ} (U : Variation (model P) r) (hr : r ≤ 2)
    (h : VirtuallyTensorSubquotient (U.piMatrices ((model P).point x)) (W.piMatrices ((model P).point x))) :
    Nonempty (W.MovingLoopRealization (smooth P)) :=
  EllipticMotion.realization_of_omission (of_virtual_tensor W (EllipticMotion.of_rank_le_two U hr _) h)

end MovingSystem
end
end ZilberPink.Fuchsian

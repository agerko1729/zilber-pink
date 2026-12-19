import ZilberPink.Compactification
import ZilberPink.ACLFlag

/-!
# Integral isometries identifying two point groups
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

open Matrix
variable {P Q R : Matrix (Fin r) (Fin r) ℚ} {G H J : Set (Mat r)}

def GroupAgreement (P : Matrix (Fin r) (Fin r) ℚ) (G : Set (Mat r))
    (Q : Matrix (Fin r) (Fin r) ℚ) (H : Set (Mat r)) : Prop :=
  ∃ e : RationalChange r, e.integral ∧
    (∀ u v, pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing P u v) ∧ e.act '' G = H

theorem GroupAgreement.symm (h : GroupAgreement P G Q H) : GroupAgreement Q H P G := by
  obtain ⟨e,hi,hq,hh⟩ := h
  refine ⟨e.reverse,⟨hi.2,hi.1⟩,?_,?_⟩
  · intro u v
    change pairing P (e.v.mulVec u) (e.v.mulVec v) = _
    rw [← hq,mulVec_mulVec,mulVec_mulVec,e.lv,one_mulVec,one_mulVec]
  rw [← hh,image_image]
  simp only [RationalChange.reverse_act,image_id']

theorem GroupAgreement.trans (h : GroupAgreement P G Q H) (h' : GroupAgreement Q H R J) :
    GroupAgreement P G R J := by
  obtain ⟨e,hi,hq,hh⟩ := h
  obtain ⟨d,hd,hr,hj⟩ := h'
  refine ⟨d.comp e,RationalChange.integral_comp hd hi,?_,?_⟩
  · intro u v
    change pairing R ((d.l * e.l).mulVec u) ((d.l * e.l).mulVec v) = _
    rw [← mulVec_mulVec,← mulVec_mulVec,hr,hq]
  rw [← hj,← hh,image_image]
  exact congrArg (fun f => f '' G) (funext fun T => d.comp_act e T)

end
end ZilberPink.Coordinates

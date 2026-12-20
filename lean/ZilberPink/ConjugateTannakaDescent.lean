import ZilberPink.ConjugateTannakaPower
import ZilberPink.PowerTraceAdjoint
import ZilberPink.WeilResidueLineTest

/-!
# Arithmeticity from ordinary joint characters after restriction to finite index
-/

namespace ZilberPink.Fuchsian.ArithmeticConnection

open Matrix Set Coordinates AffineLine PathCover Infinitesimal Tannakian Arithmetic ConjugateReturn
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {s : ℕ} {I : Type} {d : I → ℕ}
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (V : ∀ i, Variation (model P) (d i)) (W : Variation (model P) s)
    (hV : ∀ i, ArithmeticConnection (V i))

include hp hV in
theorem of_plane_power {x : punctured P} (hx : IsAlgebraic ℚ x.val) {m : ℕ} (hm : 0 < m)
    (h : powerTrace m (W.loopMatrices (classicalLine P) x) ∈ joint (fun i => (V i).loopMatrices (classicalLine P) x)) :
    ArithmeticConnection W := by
  obtain ⟨A,C,_,ha,_⟩ := W.exists_regular_realization
  let T := IntegralSystem.ofRealization x C hp ha
  obtain ⟨_,S,hS,he⟩ := IntegralSystem.exists_joint V hp hV h
  rw [← IntegralSystem.betti_eq x C hp ha] at he
  have hf := S.power_fg T hp hx hS he
  obtain ⟨F,_,hs⟩ := exists_generating_loops P x
  apply (iff_countable_short hp C ha hs hx).mpr
  intro γ _
  refine (finite_values_of_power T.actedRep hm hf (.fromPath (.mk γ))).countable.mono ?_
  rintro _ ⟨σ,rfl⟩
  refine ⟨σ,?_⟩
  change (T.actedRep σ (.fromPath (.mk γ))).trace = _
  rw [IntegralSystem.actedRep,Infinitesimal.returnRep_loop]
  exact return_trace (T.acted σ) (T.map_det σ) γ

variable {x : Space P} (hx : IsAlgebraic ℚ (planePoint x).val)

include hp hV hx in
theorem of_joint_power {m : ℕ} (hm : 0 < m)
    (h : powerTrace m (W.piMatrices ((model P).point x)) ∈ joint (fun i => (V i).piMatrices ((model P).point x))) :
    ArithmeticConnection W := by
  apply of_plane_power hp V W hV hx hm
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

include hp hV hx in
theorem of_joint_restriction (H : Subgroup ((model P).Loops x)) (hi : H.FiniteIndex)
    (h : matrixTrace ((W.piMatrices ((model P).point x)).comp H.subtype) ∈
      joint (fun i => ((V i).piMatrices ((model P).point x)).comp H.subtype)) :
    ArithmeticConnection W := by
  have hm (g : (model P).Loops x) : g^H.index.factorial ∈ H :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd hi.index_ne_zero g (fun _ hm hn => Nat.dvd_factorial hm hn)
  exact of_joint_power hp V W hV hx (Nat.factorial_pos H.index) (powerTrace_mem_of_restriction _ _ H hm h)

include hp hx in
theorem of_virtual_tensor {r} {U : Variation (model P) r} (hU : ArithmeticConnection U)
    (h : VirtuallyTensorSubquotient (U.piMatrices ((model P).point x)) (W.piMatrices ((model P).point x))) :
    ArithmeticConnection W := by
  obtain ⟨H,hi,ht⟩ := h
  exact of_joint_restriction hp (fun _ : Unit => U) W (fun _ => hU) hx H hi (coefficients_le_joint _ () ht.character_mem)

end
end ZilberPink.Fuchsian.ArithmeticConnection

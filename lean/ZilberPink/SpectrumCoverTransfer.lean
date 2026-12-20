import ZilberPink.SpectrumPullDescent
import ZilberPink.TensorMotionConclusion
import ZilberPink.CoverSpread

/-!
# Testing arbitrary variations on either line of a finite covering

The monodromy of the original variation embeds in the monodromy
representation of the pulled-back direct image via the marked sheet.
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

open DirectImage Tannakian Arithmetic
variable {f : Space P → Space Q} (hf : (model P).RegularInCharts (model Q) f)

theorem omitsDisks_of_push {r q : ℕ} (D : Charts hf q) (W : Variation (model P) r)
    {x : punctured Q} (h : OmitsDisks (D.push W) x) (y : punctured P) : OmitsDisks W y := by
  let z := of y.val y.property
  let U := (D.push W).pullback hf
  let ρ := U.piMatrices ((model P).point z)
  let τ := W.piMatrices ((model P).point z)
  have hi : Subquotient ρ τ := by
    refine ⟨r,insertAt (D.mark z),1,insertAt_injective _,fun v => ⟨v,Matrix.one_mulVec _⟩,?_⟩
    exact fun g => ⟨τ g,D.pi_mark (A:=ThreePointOptima.base P) (B:=ThreePointOptima.base Q) W z g,by simp⟩
  have hu : matrixTrace τ ∈ coefficients ρ :=
    trace_mem (coefficients ρ).toSubmodule τ (hi.entries_mem _ fun i j => entry_mem ρ (true,i,j))
  have hU := omitsDisks_pullback hf (planePoint z) h
  apply MovingSystem.of_joint_power (x:=z) (fun _ : Unit => U) W (fun _ => hU) (m:=1) (by decide)
  rw [show powerTrace 1 τ = matrixTrace τ from funext fun g => by rw [powerTrace,pow_one];rfl]
  exact coefficients_le_joint _ () hu

theorem omissionTest_iff_cover (hc : IsCoveringMap hf.onPoints) (hh : ∀ y, (f ⁻¹' {y}).Finite) :
    OmissionTest P ↔ OmissionTest Q := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Space P))
  have hn : ∃ u v, f u ≠ f v := by
    by_contra! h
    have he : f ⁻¹' {f x} = univ := eq_univ_of_forall (fun y => h y x)
    have hi := (hh (f x)).image coord
    rw [he] at hi
    exact P.finite_toSet.infinite_compl (hi.subset (fun t ht => ⟨of t ht,mem_univ _,rfl⟩))
  refine ⟨fun h => OmissionTest.of_nonconstant hf h hn,fun h => ?_⟩
  obtain ⟨q,⟨C⟩⟩ := hf.exists_directImageCharts hc ((model Q).point (f x)) (hh (f x))
  exact (omissionTest_iff_all P).mpr fun _ V => omitsDisks_of_push hf C V (h.omits _ (defaultMark Q)) _

end
end ZilberPink.ScottMotion

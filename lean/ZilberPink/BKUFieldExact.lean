import ZilberPink.BKUFieldLift
import ZilberPink.BKUFieldRigidity
import ZilberPink.BKUFieldMatching

/-!
# Exact local matching of a transported column

Parallel transport controls every nearby coherent conjugate of
the extended tuple. Openness of the projection on arithmetic
orbits supplies at least one such conjugate over each nearby
conjugate of the base.
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {n d r : ℕ}

namespace FieldTransport

open Specialization Matrix

variable {w : Vec n} {C : Chart w d} {A : Vec d → Mat r} {u : Vec r}

/-- The chosen automorphism may depend on the base conjugate.
The same automorphism takes the initial column to its exact transport. -/
theorem Parallel.exactMatch (h : Parallel C A u)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hi : (A 0).det ≠ 0) :
    ∀ᶠ t in 𝓝 0, (∃ σ : ArithmeticAut, C.g t = σ ∘ w) →
      ∃ τ : ArithmeticAut, C.g t = τ ∘ w ∧ (A t).mulVec u = τ ∘ (A 0).mulVec u := by
  obtain ⟨U,hU,W,hW,hh⟩ := mem_nhds_prod_iff.mp h
  have ht : Tendsto C.g (𝓝 0) (𝓝 w) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have hl := conjugate_append_near w ((A 0).mulVec u) hW
  filter_upwards [hU,ht.eventually hl,(analytic_det_frame ha).continuousAt.eventually_ne hi] with t hu hl hd hc
  obtain ⟨τ,hτ,hw⟩ := hl hc
  let z := τ ∘ origin w A u
  have he : Coherent C A u (t,z) := by
    refine ⟨?_,τ,rfl⟩
    rw [hτ]
    ext i
    simp only [z,origin,Function.comp_apply,Fin.append_left]
  have hb := hh (show (t,z) ∈ U ×ˢ W from ⟨hu,hw⟩) he
  change (A t)⁻¹.mulVec (z ∘ Fin.natAdd n) = u at hb
  have hm := congrArg (A t).mulVec hb
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec] at hm
  refine ⟨τ,hτ,hm.symm.trans ?_⟩
  ext i
  simp only [z,origin,Function.comp_apply,Fin.append_right]

end FieldTransport

namespace Variation.ArithmeticPatch

variable {X : Type} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    {M : ProjectiveModel X n} {hM : M.StableOverAlgebraics}
    {x : X} {L : M.ImmersedPlot (whole X) x d} {V : Variation M r}
    {D : V.ArithmeticPatch L} {P : ProjectiveModel.FieldProjection hM L} {u : Vec r}

theorem FirstOrderReal.exactMatch (h : D.FirstOrderReal P u) (hu : star u = u) :
    ∀ᶠ t in 𝓝 0, (∃ σ : ArithmeticAut, P.C.g t = σ ∘ P.C.g 0) →
      ∃ τ : ArithmeticAut, P.C.g t = τ ∘ P.C.g 0 ∧ D.transported P u t = τ ∘ D.transported P u 0 := by
  have ha (i j) : AnalyticAt ℂ (fun t => (D.c ∘ P.f) t i j) 0 :=
    (D.analytic i j).comp_of_eq P.analytic P.origin
  have hi : ((D.c ∘ P.f) 0).det ≠ 0 := by simpa only [Function.comp_apply,P.origin] using D.invertible
  have hh := (FieldTransport.firstOrderReal_iff_parallel (P.pullback D.deRham D.analytic) ha hi hu).mp h
  rw [P.C.center]
  exact hh.exactMatch ha hi

/-- Exact matching makes the relative error zero with scalar one. -/
theorem FirstOrderReal.firstOrderMatch (h : D.FirstOrderReal P u) (hu : star u = u) :
    D.FirstOrderMatch P u := by
  intro ε hε
  filter_upwards [h.exactMatch hu] with t ht hs
  obtain ⟨τ,hτ,he⟩ := ht hs
  refine ⟨τ,hτ,1,?_⟩
  rw [one_smul,←he,dist_self]
  exact mul_nonneg hε.le dist_nonneg

end Variation.ArithmeticPatch

end
end ZilberPink.Coordinates

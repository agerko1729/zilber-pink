import ZilberPink.ReturnTraceOmission
import ZilberPink.ReturnTraceAnalytic
import ZilberPink.HeckeDegreeLocus

/-!
# A dichotomy for holomorphic scalar values on an arithmetic orbit

A proper classical closure forces constancy on the arithmetic
envelope. The analyticity assumption is made on the whole model.
-/

namespace ZilberPink.Coordinates

open Function Set
open scoped Topology
noncomputable section

namespace ProjectiveModel

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] [T1Space X] {n : ℕ} {M : ProjectiveModel X n}

theorem StableOverAlgebraics.finite_of_nondense_values (h : M.StableOverAlgebraics)
    (a : X) {f : X → ℂ} (hf : ∀ z, M.GermAnalytic f z)
    (hn : ¬ Dense (range fun σ => f (h.act σ a))) : (range fun σ => f (h.act σ a)).Finite := by
  let Y := h.envelope (ZilberPink.point a)
  let N := M.onSubvariety Y
  let i := (Subtype.val : ↥(Y : Set X) → X)
  let g := f ∘ i
  have hr : N.RegularInCharts M i := (show N.SameCoordinates M i from
    fun y => ⟨1,one_ne_zero,(one_smul ℂ (M.rep y.val)).symm⟩).regular
  have hg (y) : N.GermAnalytic g y := by
    obtain ⟨j,hj,b,hb,he⟩ := hf (i y)
    exact ⟨j,hj,b,hb,hr.preimage_near he⟩
  have ha : a ∈ (Y : Set X) := M.subset_arithmeticClosure _ (mem_singleton _)
  let A := range fun σ => f (h.act σ a)
  have he : range g ⊆ closure A := by
    have hd := h.dense_generic_orbit Y ha Subset.rfl
    let v := fun x : M.value ⁻¹' (Y : Set X) => f (M.value x.val)
    have hv : Continuous v :=
      (continuous_iff_continuousAt.mpr fun z => (hf (M.value z)).continuousAt).comp continuous_subtype_val
    have hh : {y : M.value ⁻¹' (Y : Set X) | ∃ σ, h.act σ a = M.value y.val} ⊆ v ⁻¹' closure A := by
      rintro y ⟨σ,hh⟩
      exact subset_closure ⟨σ,congrArg f hh⟩
    rintro _ ⟨z,rfl⟩
    exact closure_minimal hh (isClosed_closure.preimage hv) (hd ⟨M.point z.val,z.property⟩)
  have hh : ¬ Dense (range g) := fun hd => hn fun z => closure_minimal he isClosed_closure (hd z)
  apply (finite_range_of_nondense hg hh).subset
  rintro _ ⟨σ,rfl⟩
  have hz : h.act σ a ∈ (Y : Set X) := by
    rw [← h.image_eq_of_definedOverAlgebraics (h.envelope_defined (ZilberPink.point a)) σ]
    exact mem_image_of_mem _ ha
  exact ⟨⟨_,hz⟩,rfl⟩

end ProjectiveModel

namespace GaugeDescent

theorem finite_of_nondense_values {I : Type} [Fintype I] (x : I → ℂ) {f : (I → ℂ) → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hn : ¬ Dense (range fun σ : ArithmeticAut => f (σ ∘ x))) :
    (range fun σ : ArithmeticAut => f (σ ∘ x)).Finite := by
  obtain ⟨B,h,a,g,hg,_,hb⟩ := orbit_parameter x hf
  letI := B.M.t1
  have hu := h.finite_of_nondense_values a hg (by simpa only [hb] using hn)
  simpa only [hb] using hu

end GaugeDescent
end
end ZilberPink.Coordinates

import ZilberPink.ModularValuationGraph
import ZilberPink.ModularValuationRealize
import ZilberPink.DisjointCuspCurve

/-! Arithmeticity and the dimension bound for the closed curve. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Factors DisjointCusp TriangleCusp ModelObj
variable {k : ℕ}

theorem ArrayData.graph_defined (E : ArrayData (Fin k)) :
    Chow.DefinedOverAlgebraics (power k).M.chow (graph E.pole E.shift) := by
  apply ((stable k).definedOverAlgebraics_iff_invariant (closed_graph ..)).mpr
  have he (σ : ArithmeticAut) (x : (power k).X) :
      js (origin.slot line k) ((stable k).act σ x) = σ ∘ js (origin.slot line k) x := by
    have h := invariants_equivariant k σ x
    simp only [invariants,comp_apply,←into_equivariant] at h
    have hh := congrArg (fun y => (AffinePrincipal.back 1 y).val) h
    simpa only [into,AffinePrincipal.back_into] using hh
  have hf (σ : ArithmeticAut) (x : (power k).X) (hx : x ∈ graph E.pole E.shift) :
      (stable k).act σ x ∈ graph E.pole E.shift := by
    intro i j
    rw [he]
    simpa only [ArrayData.pole,ArrayData.shift,map_mul,map_sub,map_inv₀,map_natCast,comp_apply] using
      congrArg σ (hx i j)
  intro σ
  refine Subset.antisymm (image_subset_iff.mpr (hf σ)) ?_
  intro x hx
  exact ⟨(stable k).act σ.symm x,hf σ.symm x hx,by simp⟩

theorem sdim_le {a c : Vec k} {Y : Subvariety (power k).X} (hy : (Y : Set (power k).X) ⊆ graph a c)
    (i : Fin k) : sdim Y ≤ 1 := by
  let h := origin.slot_regular line k i
  have hf (y : line.X) : (ProjectiveModel.fiberIn (origin.slot line k i) Y y).Finite := by
    rcases (ProjectiveModel.fiberIn (origin.slot line k i) Y y).eq_empty_or_nonempty with he | ⟨x,hx,hv⟩
    · rw [he];exact finite_empty
    apply (finite_invariants k (invariants k x)).subset
    rintro z ⟨hz,hz'⟩
    have he : origin.slot line k i z = origin.slot line k i x := hz'.trans hv.symm
    exact congrArg into (RelatedValues.ext_slot (hy hz) (hy hx) (i:=i)
      (congrArg (jInvariant ∘ AffineLine.coord) he))
  rw [←h.dimension_of_finite_fiberIn Y hf,←AffineLine.sdim_whole twice]
  exact (sdim_strictMono line.smooth.1).monotone (le_whole _)

end
end ZilberPink.Legendre.ModularValuation

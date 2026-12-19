import ZilberPink.PeriodIdentityPreimage
import ZilberPink.GOTransport
import ZilberPink.ACIRun

/-!
# Torsion-freeness of pullback monodromy survives the change of lattice
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

theorem ReferenceLattice.free_pullback (D : V.ReferenceLattice z) (hs : M.Smooth)
    {f : T → X} (hf : N.RegularInCharts M f) (t : T)
    (hfree : ∀ e ∈ (V.pullback hf).monodromyGroup t, IsOfFinOrder e → e = 1) :
    ∀ e ∈ ((D.variation hs).pullback hf).monodromyGroup t, IsOfFinOrder e → e = 1 := by
  rintro _ ⟨γ,rfl⟩ hγ
  have he : ((D.variation hs).pullback hf).transportChange γ =
      D.marking (f t) * (V.pullback hf).transportChange γ * (D.marking (f t))⁻¹ := by
    rw [pullback_transportChange,pullback_transportChange,D.transportChange]
  rw [he] at hγ ⊢
  rw [hfree _ ⟨γ,rfl⟩ (DiskMetric.isOfFinOrder_of_conjugate _ _ hγ),mul_one,mul_inv_cancel]

end
end ZilberPink.Coordinates.Variation

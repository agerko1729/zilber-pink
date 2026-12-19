import ZilberPink.ArcResolutionSource

/-!
# Lifting every approach to the base to a nonzero limit on the cone
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
open ArcResolution ComplexGerms
variable [Nonempty X] {A : Set X}

variable (M : ProjectiveModel X n)

def unitVector (x : X) : Vec n := (‖M.rep x‖ : ℂ)⁻¹ • M.rep x

omit [Nonempty X] in
theorem norm_unitVector (x : X) : ‖M.unitVector x‖ = 1 := by
  rw [unitVector,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (M.nonzero x))

omit [Nonempty X] in
theorem unitVector_mem (x : X) : M.unitVector x ∈ M.coneOf {x} :=
  .inr ⟨x,rfl,_,inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (M.nonzero x))),rfl⟩

theorem vectorPoint_unitVector (x : X) : M.vectorPoint (M.unitVector x) = x :=
  (M.vectorPoint_mem (M.coneOf_subset_repCone _ (M.unitVector_mem x))
    (norm_ne_zero_iff.mp (by rw [M.norm_unitVector];exact one_ne_zero))).mp (M.unitVector_mem x)

omit [Nonempty X] in
theorem unitVector_limit (F : Ultrafilter X) :
    ∃ v : Vec n, v ≠ 0 ∧ Tendsto M.unitVector (F : Filter X) (𝓝 v) := by
  have h : Metric.sphere (0 : Vec n) 1 ∈ F.map M.unitVector := by
    change ∀ᶠ x in (F : Filter X), M.unitVector x ∈ Metric.sphere 0 1
    exact Eventually.of_forall fun x => mem_sphere_zero_iff_norm.mpr (M.norm_unitVector x)
  obtain ⟨v,hv,ht⟩ := (isCompact_sphere _ _).ultrafilter_le_nhds (F.map M.unitVector) (le_principal_iff.mpr h)
  exact ⟨v,norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hv];exact one_ne_zero),ht⟩

end ProjectiveModel
end
end ZilberPink.Coordinates

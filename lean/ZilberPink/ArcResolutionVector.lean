import ZilberPink.MixedImageCone
import ZilberPink.WallPlotSource

/-!
# Lifting a nonzero vector on the cone to its unique projective point
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
variable [Nonempty X] (M : ProjectiveModel X n)

def vectorPoint (v : Vec n) : X :=
  Classical.epsilon (fun x => ∃ c : ℂ, c ≠ 0 ∧ v = c • M.rep x)

theorem vectorPoint_spec {v : Vec n} (h : v ∈ M.repCone) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ v = c • M.rep (M.vectorPoint v) :=
  Classical.epsilon_spec (h.resolve_left hv)

theorem vectorPoint_mem {A : Set X} {v : Vec n} (h : v ∈ M.repCone) (hv : v ≠ 0) :
    v ∈ M.coneOf A ↔ M.vectorPoint v ∈ A := by
  obtain ⟨a,ha,he⟩ := M.vectorPoint_spec h hv
  refine ⟨fun hu => ?_,fun hx => .inr ⟨_,hx,a,ha,he⟩⟩
  obtain ⟨x,hx,c,hc,he'⟩ := hu.resolve_left hv
  have ht : M.rep (M.vectorPoint v) = (a⁻¹*c) • M.rep x := by
    have hh := congrArg (fun w : Vec n => a⁻¹ • w) (he.symm.trans he')
    dsimp only at hh
    rwa [inv_smul_smul₀ ha,← mul_smul] at hh
  rwa [M.injective _ _ _ (mul_ne_zero (inv_ne_zero ha) hc) ht]

theorem vectorPoint_chart {v : Vec n} {j : Fin n} (h : v ∈ M.repCone) (hv : v j ≠ 0) :
    M.rep (M.vectorPoint v) j ≠ 0 ∧ M.chart j (M.vectorPoint v) = fun i => v i / v j := by
  obtain ⟨c,hc,he⟩ := M.vectorPoint_spec h (fun h' => hv (by rw [h'];rfl))
  have ht (i) : v i = c * M.rep (M.vectorPoint v) i := congrFun he i
  refine ⟨(mul_ne_zero_iff.mp ((ht j) ▸ hv)).2,funext fun i => ?_⟩
  exact ((congrArg₂ (· / ·) (ht i) (ht j)).trans (mul_div_mul_left _ _ hc)).symm

end ProjectiveModel
end
end ZilberPink.Coordinates

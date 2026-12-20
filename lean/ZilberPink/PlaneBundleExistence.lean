import ZilberPink.PlaneBundlePoint
import ZilberPink.PlaneBundleGlobal

/-!
# Meromorphic trivialization of a holomorphic vector bundle on the projective line
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Elementwise

namespace PlaneBundle

open RiemannCover CauchySystem Metric
open scoped ContDiff
variable {r : ℕ} {A : Atlas r}

/-- An everywhere invertible holomorphic frame on the affine line.
In the prescribed frame near infinity, both transition matrices are
meromorphic at infinity. The atlas can have arbitrarily many charts. -/
theorem Atlas.exists_frame (A : Atlas r) : Nonempty A.Frame := by
  obtain ⟨P⟩ := A.exists_cutoffs
  obtain ⟨a,c,T,h₀,hc,hT⟩ := P.prescribe_basis 0
  let F : ℂ → Mat r := fun z i j => P.assemble (T j) z i
  have hh : A.RegularMatrix F := fun j => A.regularSection_of_growth (P.holomorphic (T j)) (P.growth (T j))
  have he : (A.B a 0)⁻¹ * F 0 = c • (1:Mat r) := by
    ext i j
    exact (congrFun (P.coord_assemble (T j) h₀) i).trans (hT j i)
  have hdet : (F 0).det ≠ 0 := by
    intro hn
    have hn' := congrArg Matrix.det he
    rw [Matrix.det_mul,hn,mul_zero,Matrix.det_smul,Matrix.det_one,mul_one] at hn'
    exact pow_ne_zero _ hc hn'.symm
  exact hh.exists_frame ⟨0,hdet⟩

end PlaneBundle
end
end ZilberPink.Coordinates

import ZilberPink.PlaneVariationGlobal
import ZilberPink.ACXFrame

/-! The differential equation in a global frame of the flat bundle. -/

namespace ZilberPink.Coordinates.PlaneVariation.Global

open Filter Matrix HodgeMinors
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {V : Variation M d} {hf : Curve M P f} (F : Global V hf)

def connection (z : ℂ) := deriv (F.C (f z)) z * F.F z

theorem equation_self {z : ℂ} (hz : z ∉ P) :
    HasDerivAt (F.C (f z)) (F.connection z * F.C (f z) z) z := by
  rw [connection,F.C_self,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.basis z)),mul_one]
  exact (frobenius_analytic (F.C_analytic ⟨hz,V.covers _⟩)).differentiableAt.hasDerivAt

theorem equation {i : X} {z : ℂ} (hi : z ∈ V.nativeChart P f i) :
    HasDerivAt (F.C i) (F.connection z * F.C i z) z := by
  have he : F.C i =ᶠ[𝓝 z] fun t => F.C (f z) t * V.nativeBasis f i z := by
    filter_upwards [F.C_local (i := .inl i) hi.1,V.nativeBasis_flat hf hi] with t ht he
    exact ht.trans (congrArg (F.C (f z) t * ·) he)
  rw [he.self_of_nhds,← mul_assoc]
  exact ((F.equation_self hi.1).mul_const _).congr_of_eventuallyEq he

theorem analytic_connection {z : ℂ} (hz : z ∉ P) : AnalyticAt ℂ F.connection z := by
  let i := f z
  have hi : z ∈ V.nativeChart P f i := ⟨hz,V.covers _⟩
  have ha := (frobenius_analytic (F.C_analytic hi)).deriv
  have hb := frobenius_analytic (F.gauge_analytic (i := .inl i) hi)
  apply (ha.fun_mul hb).congr
  filter_upwards [(V.nativeChart_open hf i).eventually_mem hi] with t ht
  rw [(F.equation ht).deriv,show F.C i t = (F.gauge (.inl i) t)⁻¹ from (F.gauge_inv (i := .inl i) ht).symm,
    mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (F.gauge_det (i := .inl i) ht)),mul_one]

def realization {W : Variation (AffineLine.model P) d} (G : Global W (line_curve P)) :
    Fuchsian.Realization W G.connection where
  C := G.C
  det x := G.C_det ⟨AffineLine.coord_notMem x,by rw [line_coord]; exact W.covers _⟩
  equation x := G.equation ⟨AffineLine.coord_notMem x,by rw [line_coord]; exact W.covers _⟩
  overlap x := by
    apply ProjectiveModel.near_of_forall
    intro y hy
    have h : W.nativeBasis (line P) x (AffineLine.coord y) = (W.transition (W.covers y) hy).l := by
      rw [Variation.nativeBasis,line_coord]
      exact inv_eq_right_inv (W.transition hy (W.covers _)).lv
    rw [C,C,h]
    simp only [Variation.nativeBasis,line_coord,Variation.patchMatrix_self,inv_one,mul_one]

end
end ZilberPink.Coordinates.PlaneVariation.Global

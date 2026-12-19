import ZilberPink.ZNPeriod
import ZilberPink.ZKLoop

/-!
# The local monodromy theorem for a holomorphic punctured disk

Pull an integral polarized variation along a holomorphic map
from a punctured disk. Transport around any inner circle,
with or without a change of base point, is quasi-unipotent.
The map need only be defined analytically on the punctured disk.
-/

namespace ZilberPink.Coordinates

open Set Energy.Hermitian Energy.Hermitian.EndCover

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {p : ℂ} {r R : ℝ} {f : ℂ → X}

noncomputable def ProjectiveModel.holomorphicTurn
    (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t) (hr : 0 < r) (hr' : r < R) :
    Path (M.point (f (around p r 0))) (M.point (f (around p r 0))) where
  toFun t := M.point (f (around p r t.val))
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    (hf _ (around_finite hr hr' t.val)).continuousAt.comp_of_eq
      ((EndAngle.continuous_around p r).comp continuous_subtype_val).continuousAt rfl
  source' := rfl
  target' := congrArg (M.point ∘ f) (EndAngle.around_one p r)

namespace Variation

variable (V : Variation M d) {x y : M.Points}

theorem polynomialGrowth_of_disk (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (η : Path y x) (γ : Path x x)
    (hγ : ∀ t, γ t = M.point (f (around p r t.val))) :
    PolynomialGrowth (V.transportChange ((η.trans γ).trans η.symm)).l := by
  have h := EndAngle.finite_geometry p (hr.trans hr')
  obtain ⟨k,hk,hm⟩ := finite_param p hr hr'
  exact V.polynomialGrowth_of_parameter h.isOpen h.connected hf hk hm (around_finite hr hr') η γ hγ

theorem holomorphicDisk_based_quasiUnipotent
    (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t) (hr : 0 < r) (hr' : r < R)
    (η : Path y x) (γ : Path x x) (hγ : ∀ t, γ t = M.point (f (around p r t.val))) :
    ∃ m : ℕ, 0 < m ∧ ((V.transportChange ((η.trans γ).trans η.symm)).l ^ m - 1) ^ d = 0 := by
  let a := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((η.trans γ).trans η.symm))
  exact V.quasiUnipotent_of_growth (Homeomorph.refl _) y a
    (V.polynomialGrowth_of_disk hf hr hr' η γ hγ)

theorem holomorphicDisk_quasiUnipotent
    (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t) (hr : 0 < r) (hr' : r < R) :
    ∃ m : ℕ, 0 < m ∧ ((V.transportChange (ProjectiveModel.holomorphicTurn hf hr hr')).l ^ m - 1) ^ d = 0 := by
  have h := V.holomorphicDisk_based_quasiUnipotent hf hr hr' (.refl _)
    (ProjectiveModel.holomorphicTurn hf hr hr') (fun _ => rfl)
  simpa only [transportChange_trans_mul,transportChange_symm,transportChange_refl,inv_one,one_mul,mul_one] using h

end Variation
end ZilberPink.Coordinates

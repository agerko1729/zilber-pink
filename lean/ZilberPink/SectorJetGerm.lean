import ZilberPink.HorizontalJetBounds
import ZilberPink.LowFlagSystems
import ZilberPink.RationalJetSingle

/-!
# Varying comparison germs on an implicit locus

The discrepancy may take values outside the group.
Only a single strict bound on the sum of the jet
codimensions is used. The rank, base dimension and
polarized splitting at the center are explicit.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Tensor Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r t b s : ℕ}

structure SectorGerm (w : ℤ) (a : Fin r → ℤ) (U : Vec t → Mat r)
    (rows : Vec t →ₗ[ℂ] Vec b) (base : Vec t →ₗ[ℂ] Vec s) (orbitDim baseDim : ℤ) where
  G : Set (Mat r)
  rational : RationalGroup G
  rank : orbitDim ≤ Filtered.rank (parabolicSpace a (U 0)) (lieSpace rational)
  d : ℕ
  dim : (d : ℤ) ≤ baseDim
  p : Vec t → Vec d
  analytic_p : AnalyticAt ℂ p 0
  center : p 0 = 0
  S : Vec d → Mat r
  analytic_S : AnalyticAt ℂ S 0
  φ : Vec t → Mat r
  analytic : AnalyticAt ℂ φ 0
  det : (φ 0).det ≠ 0
  maximal : ∀ᶠ y in 𝓝 0, finrank ℂ (fderiv ℂ φ y).toLinearMap.range ≤ finrank ℂ (fderiv ℂ φ 0).toLinearMap.range
  formula : ∀ᶠ y in 𝓝 0, U y = (φ y)⁻¹ * S (p y)
  invertible : (U 0).det ≠ 0
  Q : Matrix (Fin r) (Fin r) ℚ
  B : Mat r
  polarized : Polarized w a Q B
  flag : ∀ q, step a (U 0) q = step a B q
  projection : Vec d →ₗ[ℂ] Vec s
  projects : ∀ v, projection (fderiv ℂ p 0 v) = base v
  horizontal : ∀ v, rows v = 0 → fderiv ℂ φ 0 v = 0

namespace SectorGerm

variable {w : ℤ} {a : Fin r → ℤ} {U : Vec t → Mat r}
    {rows : Vec t →ₗ[ℂ] Vec b} {base : Vec t →ₗ[ℂ] Vec s} {orbitDim baseDim : ℤ}
    (J : SectorGerm w a U rows base orbitDim baseDim)

def Tested : Prop :=
  let h := finrank ℂ (lieSpace J.rational)
  h = 0 ∨ ∃ l n, 0 < n ∧ weight (pullback J.G l J.φ) n + n^h < n * finrank ℂ (groupPolynomials J.G l)

theorem defect_le (hj : J.Tested) {k : ℕ} (v : Fin k → Vec t) (hi : LinearIndependent ℂ (fun i => base (v i)))
    (hz : ∀ i, rows (v i) = 0) {H : Set (Mat r)} (hH : RationalGroup H) (D : LineDetector H)
    (hf : ∀ᶠ y in 𝓝 0, ∀ j, Tensor.weight w a j < 0 → (rho D.m D.k (U y)⁻¹).mulVec D.v j = 0) :
    orbitDim - baseDim ≤ Filtered.rank (parabolicSpace a (U 0)) (lieSpace hH) - k := by
  have hv : LinearIndependent ℂ (fun i => fderiv ℂ J.p 0 (v i)) := by
    apply LinearIndependent.of_comp J.projection
    simpa only [Function.comp_def,J.projects] using hi
  have hD := (weight_zero_iff_filtered J.polarized D.integral.real J.invertible J.flag).mpr hf.self_of_nhds
  obtain ⟨m,hm,hb⟩ := restricted_of_horizontal J.rational D hH J.analytic J.det J.analytic_p J.center
    J.analytic_S J.formula J.invertible J.polarized.basis J.flag hD J.maximal v hv (fun i => J.horizontal _ (hz i)) hf
  have hdim : finrank ℂ (lieSpace J.rational) ≤ m := by
    rcases hj with h | ⟨l,n,hn,h⟩
    · simp only [h,Nat.zero_le]
    by_contra! he
    exact h.not_ge ((hm.weight_bound l n).trans (Nat.add_le_add_left (Nat.pow_le_pow_right hn he) _))
  have hr := J.rank
  have hd := J.dim
  omega

end SectorGerm
end
end ZilberPink.Coordinates.Jets

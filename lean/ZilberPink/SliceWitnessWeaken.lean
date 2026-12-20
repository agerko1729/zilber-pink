import ZilberPink.PrescribedSlice

/-!
# Return disks also serve all smaller positive exponents
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} {hG : G.Arithmetic} {x : X} {hx : M.AlgebraicPoint x}
open LevelReturn Precision Locus Separation Metric SheetReturns DiskMoments DiskMoments.FieldCover RealSampling

theorem ReturnDisk.weaken {k : ℕ} {ε δ τ : ℝ} {Q : Finset (JetRing ((n+1)+(n+1)))} {z : Vec (n+1)}
    (h : hG.ReturnDisk hx k ε τ Q z) (hk : 1 ≤ k) (hδ : 0 < δ) (hle : δ ≤ ε) : hG.ReturnDisk hx k δ τ Q z := by
  obtain ⟨d,hd,j,t,R,F,hR,hF,hl,ht,h⟩ := h
  have hr : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have h₁ := Real.rpow_le_rpow_of_exponent_le hr hle
  have h₂ : (k:ℝ)^ε⁻¹ ≤ (k:ℝ)^δ⁻¹ := by gcongr
  have h₃ : (k:ℝ)^(1-ε) ≤ (k:ℝ)^(1-δ) := by gcongr
  refine ⟨d,hd,j,t,R,F,hR,hF,hl,ht,?_⟩
  intro H _ _ _ _ ρ hc hb
  obtain ⟨K,J,hJ,f,hg,hk,hs,hf,hh⟩ := h H ρ hc (hb.trans h₁)
  exact ⟨K,J,hJ,f,hg,hk,hs.trans h₂,hf,fun p hp i => (hh p hp i).weaken h₁ h₃⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

open Precision Locus RealSampling Metric
variable [IrreducibleSpace X] {hM : M.StableOverAlgebraics} (hF : F.Arithmetic hM)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ}
local instance sliceWitnessWeakenSpace (w : A.offsets) : IrreducibleSpace (F.slice (A.line w)) := F.irreducible_slice _

variable (hs : M.Smooth)

theorem sliceDisk_weaken {a : A.offsets} {k : ℕ} {ε δ τ : ℝ} {Q : Finset (JetRing ((n+1)+(n+1)))} {z : Vec (n+1)}
    (h : D.SliceDisk hF hs a k ε τ Q z) (hk : 1 ≤ k) (hδ : 0 < δ) (hle : δ ≤ ε) :
    D.SliceDisk hF hs a k δ τ Q z := by
  obtain ⟨B,b,hb,hc,hsize,hdeg,hpath,hret,_⟩ := h
  have ht := hret.weaken hk hδ hle
  exact ⟨B,b,hb,hc,hsize,hdeg,hpath,ht,(B.arithmetic_curve hF hs).changedBandDisk_of_returnDisk hs hk ht⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

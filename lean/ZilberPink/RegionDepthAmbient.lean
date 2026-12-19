import ZilberPink.RegionDepthUniform
import ZilberPink.RegionDepthRestriction

/-!
# Uniform arithmetic packets reading the monodromy of a smooth base

The regions and algebraic test points are on one surjective curve.
All dyadic band actions in the statement are for the original base.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Function Module Filter Trace DyadicOrbit.MatrixRows
open Precision Locus Separation Metric SheetReturns DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (hs : M.Smooth) (hM : M.StableOverAlgebraics)

local instance (C : M.SurjectiveCurve) : PathConnectedSpace C.proj.planeModel.Ω := C.C.M.pathConnected_points

namespace SurjectiveCurve.Arithmetic
variable {C : M.SurjectiveCurve} (hC : C.Arithmetic hM)

def BandDisk (k : ℕ) (ε τ : ℝ) (Q : Finset (JetRing ((C.C.n+1)+(C.C.n+1)))) (z : Vec (C.C.n+1)) : Prop :=
  let x := C.C.M.value C.w
  ∃ (D : ℕ) (_ : D = 1) (j : Fin D ↪ Fin (C.C.n+1)) (t₀ : Vec D) (R : ℝ)
    (F : Vec D → Vec (C.C.n+1)), R = Real.exp (-(k:ℝ)*Real.log k) ∧
    let U := ball t₀ R
    AnalyticOnNhd ℂ F U ∧ (∀ s ∈ U, ∀ t ∈ U, dist (F s) (F t) ≤ 2 * dist s t) ∧
    (∀ t ∈ U, F t ∘ j = t ∧ JoinedIn (C.proj.planeModel.F.affine ∩ Locus.positive Q) z (F t) ∧
      closedBall (F t) (Real.exp (-((k:ℝ)^τ))) ⊆ Locus.positive Q) ∧
    ∀ (r : ℕ) (V : Variation M r) (d m : ℕ), ((m+1)*ShortBand.exponent r d : ℕ)*Real.log 2 ≤ ε*Real.log k →
      ∀ S : (action (V.dyadicMatrices hs (C.f x)) d).Translates,
        ∃ (L : V.BandLevel hs (C.f x) S m) (K : hC.proj.KernelAt hC.marked (C.pulledBand x L))
          (J : CoeffField) (_ : NumberField J) (f : C(U,K.cover.base)),
          Gaussian.field ≤ J ∧ K.field ≤ J ∧ (finrank ℚ J : ℝ) ≤ (k:ℝ)^ε⁻¹ ∧ (∀ t, (f t).val = F t.val) ∧
          (∀ (p : DiskObstruction.ZPoly D), p ≠ 0 → ∀ i : K.cover.Labels f,
            K.PacketBound f i J (U ∩ principal p) ((k:ℝ)^ε) ((k:ℝ)^(1-ε))) ∧
          ∀ g : V.dyadicGroup hs (C.f x), ∃ w, (g = 1 → w = 1) ∧ C.ReadsBand x L K w g

variable {hM}
theorem bandDisk_of_returnDisk {k : ℕ} {ε τ : ℝ} {Q : Finset (JetRing ((C.C.n+1)+(C.C.n+1)))} {z : Vec (C.C.n+1)}
    (hk : 1 ≤ k) (h : hC.proj.ReturnDisk hC.marked k ε τ Q z) : BandDisk hs hM hC k ε τ Q z := by
  obtain ⟨D,hd,j,t,R,F,hR,ha,hl,hf,h⟩ := h
  refine ⟨D,hd,j,t,R,F,hR,ha,hl,hf,?_⟩
  intro r V d m hm S
  let x := C.C.M.value C.w
  obtain ⟨L⟩ := V.exists_bandLevel hs (C.f x) S m
  have hb : (Nat.card (C.pulledBand x L).range:ℝ) ≤ (k:ℝ)^ε := by
    rw [C.pulledBand_range]
    exact (Nat.cast_le.mpr L.size).trans (ShortBand.cost_le hk hm)
  obtain ⟨K,J,hJ,f,h₁,h₂,h₃,h₄,h₅⟩ := h L.H _ (C.pulledBand_continuous x L) hb
  refine ⟨L,K,J,hJ,f,h₁,h₂,h₃,h₄,h₅,fun g => ?_⟩
  obtain ⟨w,hw,h,_⟩ := C.readsBand x L K g
  exact ⟨w,hw,h⟩

end SurjectiveCurve.Arithmetic

theorem StableOverAlgebraics.exists_uniform_bandDisks :
    ∃ (C : M.SurjectiveCurve) (hC : C.Arithmetic hM), M.AlgebraicPoint (C.f (C.C.M.value C.w)) ∧
      ∀ τ : ℝ, 0 < τ → ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
        ∀ Q : Finset (JetRing ((C.C.n+1)+(C.C.n+1))), (∀ f ∈ Q, f ∈ tests (Fin ((C.C.n+1)+(C.C.n+1))) b) →
          ∀ z ∈ C.proj.planeModel.F.affine ∩ Locus.positive Q, SurjectiveCurve.Arithmetic.BandDisk hs hM hC k ε τ Q z := by
  obtain ⟨C,hC⟩ := hM.exists_surjective_curve hs
  refine ⟨C,hC,hC.algebraic_image hC.marked,fun τ hτ => ?_⟩
  obtain ⟨ε,k₀,hε,hk,h⟩ := hC.proj.uniform_returnDisk hC.marked hτ
  exact ⟨ε,k₀,hε,hk,fun k h₀ b hb Q hQ z hz => hC.bandDisk_of_returnDisk hs (hk.trans h₀) (h k h₀ b hb Q hQ z hz)⟩

end
end ZilberPink.Coordinates.ProjectiveModel

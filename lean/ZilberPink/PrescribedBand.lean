import ZilberPink.PrescribedUniform
import ZilberPink.PrescribedVisibility

/-!
# Arithmetic disks reading the visible ambient monodromy on a prescribed curve
-/

namespace ZilberPink.Coordinates

open Set Function Filter Module PathCover ProjectiveModel PrimeChart
open RiemannCover GaloisPacket LevelReturn Precision Locus Separation
open scoped Topology
noncomputable section

namespace PrescribedCurve

open Metric SheetReturns DiskMoments DiskMoments.FieldCover Trace DyadicOrbit.MatrixRows
variable {n : ℕ} {C : PrescribedCurve n}

def Mark.BandDisk (B : C.Mark) (k : ℕ) (ε τ : ℝ) (Q : Finset (JetRing ((n+1)+(n+1)))) : Prop :=
  ∃ (D : ℕ) (_ : D = 1) (j : Fin D ↪ Fin (n+1)) (t₀ : Vec D) (R : ℝ)
    (F : Vec D → Vec (n+1)), R = Real.exp (-(k:ℝ)*Real.log k) ∧
    let U := ball t₀ R
    AnalyticOnNhd ℂ F U ∧ (∀ s ∈ U, ∀ t ∈ U, dist (F s) (F t) ≤ 2 * dist s t) ∧
    (∀ t ∈ U, F t ∘ j = t ∧ JoinedIn (C.base ∩ Locus.positive Q) B.center (F t) ∧
      closedBall (F t) (Real.exp (-((k:ℝ)^τ))) ⊆ Locus.positive Q) ∧
    ∀ (A : ModelObj) (y : A.X) (φ : C.M.Loops B.x →* A.M.Loops y)
      (r : ℕ) (V : Variation A.M r) (d m : ℕ), ((m+1)*ShortBand.exponent r d : ℕ)*Real.log 2 ≤ ε*Real.log k →
      ∀ S : (action (V.dyadicMatrices A.smooth y) d).Translates,
        ∃ (L : V.BandLevel A.smooth y S m) (K : C.arithmetic.KernelAt B.algebraic (B.restrictBand φ L))
          (J : CoeffField) (_ : NumberField J) (f : C(U,K.cover.base)),
          Gaussian.field ≤ J ∧ K.field ≤ J ∧ (finrank ℚ J : ℝ) ≤ (k:ℝ)^ε⁻¹ ∧ (∀ t, (f t).val = F t.val) ∧
          (∀ (p : DiskObstruction.ZPoly D), p ≠ 0 → ∀ i : K.cover.Labels f,
            K.PacketBound f i J (U ∩ principal p) ((k:ℝ)^ε) ((k:ℝ)^(1-ε))) ∧
          ∀ g : V.dyadicGroup A.smooth y, B.Visible φ S m g ↔ B.Realizes φ L K g

theorem HasDisk.reads {k : ℕ} {ε τ : ℝ} {Q : Finset (JetRing ((n+1)+(n+1)))} {z : Vec (n+1)}
    (h : C.HasDisk k ε τ Q z) (hk : 1 ≤ k) :
    ∃ (B : C.Mark) (b : ℕ), ArithmeticCost B.center b b ∧ (b:ℝ) ≤ (k:ℝ)^τ ∧ (finrank ℚ B.J:ℝ) ≤ (k:ℝ)^τ ∧
      JoinedIn (C.base ∩ Locus.positive Q) z B.center ∧ B.BandDisk k ε τ Q := by
  obtain ⟨B,b,hsize,hb,hdeg,hjump,D,hd,j,t,R,F,hR,ha,hl,hf,h⟩ := h
  refine ⟨B,b,hsize,hb,hdeg,hjump,D,hd,j,t,R,F,hR,ha,hl,hf,?_⟩
  intro A y φ r V d m hm S
  obtain ⟨L⟩ := V.exists_bandLevel A.smooth y S m
  have hb : (Nat.card (B.restrictBand φ L).range:ℝ) ≤ (k:ℝ)^ε :=
    (Nat.cast_le.mpr ((B.restrictBand_size φ L).trans L.size)).trans (ShortBand.cost_le hk hm)
  obtain ⟨K,J,hJ,f,h₁,h₂,h₃,h₄,h₅⟩ := h L.H _ (B.continuous_restrictBand φ L) hb
  exact ⟨L,K,J,hJ,f,h₁,h₂,h₃,h₄,h₅,B.visible_iff φ L K⟩

end PrescribedCurve
end
end ZilberPink.Coordinates

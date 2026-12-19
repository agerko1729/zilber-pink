import ZilberPink.ParallelRegion
import ZilberPink.RegionDepthDisk

/-!
# A return disk in a moving arithmetic slice
-/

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
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec (n+1)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))}
open DiskMoments DiskMoments.FieldCover SheetReturns
variable [IrreducibleSpace X] {hM : M.StableOverAlgebraics} (hF : F.Arithmetic hM)
    {y : ℕ → Vec (n+1)}
local instance (w : A.offsets) : IrreducibleSpace (F.slice (A.line w)) := F.irreducible_slice _

def HasDisk (k : ℕ) (ε τ : ℝ) (Q : Finset (JetRing ((n+1)+(n+1)))) (z : Vec (n+1)) : Prop :=
  ∃ (B : D.Mark) (b : ℕ), ArithmeticCost B.center b b ∧ (b:ℝ) ≤ (k:ℝ)^τ ∧ (finrank ℚ B.J:ℝ) ≤ (k:ℝ)^τ ∧
    JoinedIn (range (F.position A) ∩ Locus.positive Q) z B.center ∧
      (B.arithmetic hF).ReturnDisk B.point_arithmetic k ε τ Q B.center

theorem eventually_disk (hu : Tendsto u (I : Filter ℕ) atTop)
    (hQ : LowHeightList I u Q) (hy : ∀ᶠ a in (I : Filter ℕ), y a ∈ range (F.position A) ∩ Locus.positive (Q a))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in (I : Filter ℕ), ∀ ξ : ℝ, 0 < ξ → ξ ≤ ε → D.HasDisk hF (u a) ξ τ (Q a) (y a) := by
  obtain ⟨B,hdeg,⟨d,hs,hsize⟩,hjump,z,N,c,_,_,hd,hc,j,_,h⟩ := D.region_packets hF hu hQ hy
  obtain ⟨ε,η,δ,he,hh,hδ,h⟩ := h 1 zero_lt_one
  refine ⟨min ε (min η δ⁻¹),lt_min he (lt_min hh (inv_pos.mpr hδ)),?_⟩
  filter_upwards [h,hu.eventually (eventually_ge_atTop 1),(subpower_iff_rpow hu).mp hc τ hτ,
    (subpower_iff_rpow hu).mp hdeg τ hτ,(subpower_iff_rpow hu).mp hs τ hτ,hsize,hjump] with a h h₁ hc hdeg hs hsize hjump ξ hξ hb
  obtain ⟨T⟩ := h.1
  let U := ball (z a ∘ j) (fineRadius u 1 a)
  have hu' : (1:ℝ) ≤ u a := Nat.one_le_cast.mpr h₁
  have hR : fineRadius u 1 a = Real.exp (-(u a:ℝ)*Real.log (u a)) := by
    simp only [fineRadius,fineScale,Real.rpow_one]
  obtain ⟨hξε,hξη,hξδ⟩ : ξ ≤ ε ∧ ξ ≤ η ∧ ξ ≤ δ⁻¹ := by simpa only [le_min_iff] using hb
  refine ⟨B a,d a,hsize,hs,hdeg,hjump,?_⟩
  refine ⟨_,hd,j,_,_,T.lift,hR,T.analytic,?_,?_,?_⟩
  · intro s hs t ht
    have h : (dimension N.s:ℝ) = 1 := by rw [hd,Nat.cast_one]
    simpa only [h,mul_one] using T.lipschitz s hs t ht
  · intro t ht
    obtain ⟨hp,hr⟩ := h.2.1 T ht
    rw [← F.affine_eq_plate A (B a).a] at hp
    exact ⟨T.projects t ht,hp,(closedBall_subset_closedBall (Real.exp_le_exp.mpr (neg_le_neg hc))).trans hr⟩
  intro H _ _ _ _ ρ hρ hb
  obtain ⟨K,J,hJ,h₁,_,h₂,h₃,h⟩ := h.2.2 H ρ hρ (hb.trans (Real.rpow_le_rpow_of_exponent_le hu' hξη))
  obtain ⟨hv,h⟩ := h T
  have hδξ : δ ≤ ξ⁻¹ := by
    rw [← inv_inv δ]
    exact inv_anti₀ hξ hξδ
  refine ⟨K,J,hJ,T.chart K.cover hv,h₁,h₂,h₃.trans (Real.rpow_le_rpow_of_exponent_le hu' hδξ),fun _ => rfl,?_⟩
  intro p hp i
  have h' : K.PacketBound (T.chart K.cover hv) i J (U ∩ principal p) (fineScale u ε a) ((fineScale u 1 a)^(1-ε)) :=
    h p hp i
  refine h'.weaken (Real.rpow_le_rpow_of_exponent_le hu' hξε) ?_
  rw [fineScale,Real.rpow_one]
  exact Real.rpow_le_rpow_of_exponent_le hu' (sub_le_sub_left hξε 1)

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

import ZilberPink.SliceWitnessBudget
import ZilberPink.SliceWitnessWeaken

/-!
# Full arithmetic returns on a varying locus containing an admissible slice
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
variable [IrreducibleSpace X] {hM : M.StableOverAlgebraics} (hF : F.Arithmetic hM)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ}
local instance sliceWitnessDiskSpace (w : A.offsets) : IrreducibleSpace (F.slice (A.line w)) := F.irreducible_slice _

open Constrained

/-- The witness offset can be arbitrary complex. The new slice and its entire disk
stay in the equations, and the new mark is reached without leaving the strict tests. -/
theorem uniform_componentDisk (hs : M.Smooth) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
      ∀ Q : Finset (JetRing ((n+1)+(n+1))), (∀ f ∈ Q, f ∈ tests (Fin ((n+1)+(n+1))) b) →
      ∀ T : Finset (JetRing (n+1)), (∀ f ∈ T, f ∈ tests (Fin (n+1)) b) →
      ∀ (B : Finset (JetRing (n+1))) (z : Vec (n+1)) (a : A.offsets), F.plate A a ⊆ zeros T →
      (∃ w ∈ F.plate A a, CutsOut F A T B w ∧ JoinedIn (Constrained.region F A Q B) z w) →
      ∃ (c : A.offsets) (s : ℕ) (v : Vec (n+1)), ArithmeticCost c.val s s ∧ (s:ℝ) ≤ (k:ℝ)^τ ∧
        F.plate A c ⊆ zeros B ∧ JoinedIn (Constrained.region F A Q B) z v ∧ D.SliceDisk hF hs c k ε τ Q v := by
  obtain ⟨η,k₁,hη,h₁,hd⟩ := D.uniform_sliceDisk hF hs hτ
  obtain ⟨δ,k₂,hδ,_,hr⟩ := uniform_replacement D (lt_min hη hτ)
  refine ⟨min η δ,max k₁ k₂,lt_min hη hδ,h₁.trans (le_max_left ..),?_⟩
  rintro k hk b hb Q hQ T hT B z a ht ⟨w,hw,hB,hj⟩
  have hk' := (le_max_left k₁ k₂).trans hk
  have hk₀ := h₁.trans hk'
  have hm {x y : ℝ} (h : x ≤ y) : (k:ℝ)^x ≤ (k:ℝ)^y :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk₀) h
  obtain ⟨s,hs',c,v,hc,hpath,hv,hsub⟩ := hr k ((le_max_right ..).trans hk) b
    (hb.trans (hm (min_le_right ..))) Q hQ T hT a ht w ⟨hw,hj.target_mem.1.2⟩ B hB
  have he : (max b s : ℕ) ≤ (k:ℝ)^η := by
    rw [Nat.cast_max]
    exact max_le (hb.trans (hm (min_le_left ..))) (hs'.trans (hm (min_le_left ..)))
  have h := hd k hk' (max b s) he c (hc.mono (le_max_right ..) (le_max_right ..)) Q
    (fun p hp => tests_mono _ (le_max_left ..) (hQ p hp)) v ⟨hv,hpath.target_mem.1.2⟩
  exact ⟨c,s,v,hc,hs'.trans (hm (min_le_right ..)),hsub,hj.trans hpath,
    D.sliceDisk_weaken hF hs h hk₀ (lt_min hη hδ) (min_le_left ..)⟩

theorem uniform_constrainedDisk (hs : M.Smooth) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
      ∀ Q : Finset (JetRing ((n+1)+(n+1))), (∀ f ∈ Q, f ∈ tests (Fin ((n+1)+(n+1))) b) →
      ∀ T : Finset (JetRing (n+1)), (∀ f ∈ T, f ∈ tests (Fin (n+1)) b) →
      ∀ (z : Vec (n+1)) (a : A.offsets), F.plate A a ⊆ zeros T →
      (∃ w ∈ F.plate A a, JoinedIn (Constrained.region F A Q T) z w) →
      ∃ (c : A.offsets) (s : ℕ) (v : Vec (n+1)), ArithmeticCost c.val s s ∧ (s:ℝ) ≤ (k:ℝ)^τ ∧
        F.plate A c ⊆ zeros T ∧ JoinedIn (Constrained.region F A Q T) z v ∧ D.SliceDisk hF hs c k ε τ Q v := by
  obtain ⟨ε,k₀,he,hk,h⟩ := D.uniform_componentDisk hF hs hτ
  refine ⟨ε,k₀,he,hk,?_⟩
  rintro k hk b hb Q hQ T hT z a ht ⟨w,hw,hj⟩
  exact h k hk b hb Q hQ T hT T z a ht ⟨w,hw,.of_forall fun _ _ hv => hv,hj⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

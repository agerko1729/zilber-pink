import ZilberPink.SliceWitnessBudget
import ZilberPink.SliceWitnessWeaken

/-!
# Recovering the cost of a slice from equations isolating its germ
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
local instance sliceWitnessFixedSpace (w : A.offsets) : IrreducibleSpace (F.slice (A.line w)) := F.irreducible_slice _

open Constrained

def IsolatedPlate (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p)
    (a : A.offsets) (T : Finset (JetRing (n+1))) : Prop :=
  F.plate A a ⊆ zeros T ∧ ∃ w ∈ F.plate A a,
    ∀ᶠ v in 𝓝 w, v ∈ range (F.position A) → v ∈ zeros T → F.offsetMap A v = a.val

include D in
theorem uniform_plateCost {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
      ∀ T : Finset (JetRing (n+1)), (∀ f ∈ T, f ∈ tests (Fin (n+1)) b) →
        ∀ a : A.offsets, IsolatedPlate F A a T → ∃ s : ℕ, ArithmeticCost a.val s s ∧ (s:ℝ) ≤ (k:ℝ)^τ := by
  classical
  obtain ⟨ε,k₀,he,hk,h⟩ := uniform_replacement D hτ
  refine ⟨ε,k₀,he,hk,?_⟩
  rintro k hk b hb T hT a ⟨ht,w,hw,hnear⟩
  let B := Finset.univ.image (fun i : Fin d => F.shift A i.succ - C (a.val i))
  have heq (v : Vec (n+1)) : v ∈ zeros B ↔ F.offsetMap A v = a.val := by
    simp only [Constrained.zeros,mem_setOf_eq,B,Finset.forall_mem_image,Finset.mem_univ,true_implies,map_sub,eval_C,sub_eq_zero]
    exact funext_iff.symm
  have hB : CutsOut F A T B w := hnear.mono fun v h hv ht => (heq v).mpr (h hv ht)
  obtain ⟨s,hs,c,v,hc,_,hv,hsub⟩ := h k hk b hb ∅ (by simp) T hT a ht w ⟨hw,by simp [Locus.positive]⟩ B hB
  exact ⟨s,((hv.2).symm.trans ((heq v).mp (hsub hv))) ▸ hc,hs⟩

/-- When the local equations isolate one slice, no change of slice is needed.
The isolating germ may be outside the prescribed region. -/
theorem uniform_isolatedDisk (hs : M.Smooth) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
      ∀ Q : Finset (JetRing ((n+1)+(n+1))), (∀ f ∈ Q, f ∈ tests (Fin ((n+1)+(n+1))) b) →
      ∀ T : Finset (JetRing (n+1)), (∀ f ∈ T, f ∈ tests (Fin (n+1)) b) →
      ∀ a : A.offsets, IsolatedPlate F A a T → ∀ z ∈ F.plate A a ∩ Locus.positive Q,
        D.SliceDisk hF hs a k ε τ Q z := by
  obtain ⟨η,k₁,hη,h₁,hd⟩ := D.uniform_sliceDisk hF hs hτ
  obtain ⟨δ,k₂,hδ,_,hr⟩ := D.uniform_plateCost hη
  refine ⟨min η δ,max k₁ k₂,lt_min hη hδ,h₁.trans (le_max_left ..),?_⟩
  intro k hk b hb Q hQ T hT a ht z hz
  have hk' := (le_max_left k₁ k₂).trans hk
  have hk₀ := h₁.trans hk'
  have hm {x y : ℝ} (h : x ≤ y) : (k:ℝ)^x ≤ (k:ℝ)^y :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk₀) h
  obtain ⟨s,hc,hs'⟩ := hr k ((le_max_right ..).trans hk) b (hb.trans (hm (min_le_right ..))) T hT a ht
  have he : (max b s : ℕ) ≤ (k:ℝ)^η := by
    rw [Nat.cast_max]
    exact max_le (hb.trans (hm (min_le_left ..))) hs'
  have h := hd k hk' (max b s) he a (hc.mono (le_max_right ..) (le_max_right ..)) Q
    (fun p hp => tests_mono _ (le_max_left ..) (hQ p hp)) z hz
  exact D.sliceDisk_weaken hF hs h hk₀ (lt_min hη hδ) (min_le_left ..)

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

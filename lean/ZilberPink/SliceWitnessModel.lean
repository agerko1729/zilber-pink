import ZilberPink.SliceWitnessClosed
import ZilberPink.SliceWitnessDisk
import ZilberPink.ParallelChart

/-!
# Arithmetic return disks in prescribed closed subsets of the base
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
local instance sliceWitnessModelSpace (w : A.offsets) : IrreducibleSpace (F.slice (A.line w)) := F.irreducible_slice _

open Constrained

def onSet (F : M.CoverProjection (d+1)) (Y : Set X) (Q : Finset (JetRing (n+n))) :=
  F.chartRegion (Locus.positive Q) ∩ M.value ⁻¹' Y

/-- The cost of the local equations and the strict tests is bounded.
Neither the height of the initial slice nor a global presentation of the
closed subset enters this bound. -/
theorem uniform_on_closed (hs : M.Smooth) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
      ∀ Q : Finset (JetRing (n+n)), (∀ f ∈ Q, f ∈ tests (Fin (n+n)) b) →
      ∀ T : Finset (JetRing n), (∀ f ∈ T, f ∈ tests (Fin n) b) →
      ∀ Y : Set X, IsClosed Y → ∀ (x : X) (a : A.offsets) (w : Vec (n+1)), w ∈ F.plate A a →
      JoinedIn (onSet F Y Q) (M.point x) (F.ambient A w) →
      M.Near (M.value (F.ambient A w)) (fun y => (∀ p ∈ T, eval (M.chart F.j y) p = 0) → y ∈ Y) →
      (∃ᶠ v in 𝓝 w, v ∈ F.plate A a ∧ v ≠ w ∧ ∀ p ∈ T, eval (Fin.tail v) p = 0) →
      ∃ (B : D.Mark) (s : ℕ), ArithmeticCost B.center s s ∧ (s:ℝ) ≤ (k:ℝ)^τ ∧ (finrank ℚ B.J:ℝ) ≤ (k:ℝ)^τ ∧
        MapsTo (M.value ∘ F.ambient A) (F.plate A B.a) Y ∧
        JoinedIn (onSet F Y Q) (M.point x) (M.point B.x.val) ∧
        let P := projectTests (Fin.succEmb n) Q
        (∀ v, JoinedIn (B.G.planeModel.F.affine ∩ Locus.positive P) B.center v →
          JoinedIn (onSet F Y Q) (M.point x) (F.ambient A v)) ∧
        (B.arithmetic hF).ReturnDisk B.point_arithmetic k ε τ P B.center ∧
        SurjectiveCurve.Arithmetic.ChangedBandDisk hs hM (B.arithmetic_curve hF hs) k ε τ P B.center := by
  obtain ⟨ε,k₀,hε,hk,h⟩ := D.uniform_componentDisk hF hs hτ
  refine ⟨ε,k₀,hε,hk,?_⟩
  intro k hk b hb Q hQ T hT Y hY x a w hw hjoin hnear hacc
  obtain ⟨G,hG⟩ := closed_tests F A hY
  let P := projectTests (Fin.succEmb n) Q
  let U := Constrained.region F A P G
  have hp : ∀ p ∈ liftTests T, p ∈ tests _ b := by
    intro p hp
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hp
    exact tests_rename (Fin.succEmb n) (hT f hf)
  have hm (y) (hy : y ∈ range (F.position A)) : y ∈ U ↔ F.ambient A y ∈ onSet F Y Q := by
    obtain ⟨hj,he⟩ := F.ambient_mem A y hy
    constructor
    · rintro ⟨⟨_,hh⟩,hz⟩
      have htail : Fin.tail y ∈ Locus.positive Q := (positive_projectTests (Fin.succEmb n) Q y).mp hh
      exact ⟨⟨hj,he.symm ▸ htail⟩,(hG y hy).mp hz⟩
    rintro ⟨⟨_,hh⟩,hz⟩
    rw [he] at hh
    exact ⟨⟨hy,(positive_projectTests (Fin.succEmb n) Q y).mpr hh⟩,(hG y hy).mpr hz⟩
  have huse := h k hk b hb P (projectTests_cost _ hQ) (liftTests T) hp G w a
    (plate_of_local_equations F A T a hw hacc)
    ⟨w,hw,cutsOut_of_near F A T hG hw.1 hnear,JoinedIn.refl ((hm _ hw.1).mpr hjoin.target_mem)⟩
  obtain ⟨c,_,v,_,_,hsub,hpath,B,s,hc,hs',hsize,hdeg,hreach,hret,hband⟩ := huse
  subst c
  have hb := plate_subset B.a P hsub
  have hpath' : JoinedIn U w B.center := hpath.trans (hreach.mono hb)
  have hu : U ⊆ range (F.position A) := fun _ h => h.1.1
  have hgo {v} (h : JoinedIn U w v) : JoinedIn (onSet F Y Q) (M.point x) (F.ambient A v) := by
    refine hjoin.trans ((h.map_continuousOn ((F.ambient_continuous A).mono hu)).mono ?_)
    rintro _ ⟨t,ht,rfl⟩
    exact (hm t (hu ht)).mp ht
  refine ⟨B,s,hs',hsize,hdeg,fun t ht => (hG t ht.1).mp (hsub ht),B.ambient_center ▸ hgo hpath',?_,hret,hband⟩
  intro t ht
  have he : B.G.planeModel.F.affine = F.plate A B.a := F.affine_eq_plate A B.a
  rw [he] at ht
  exact hgo (hpath'.trans (ht.mono hb))

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

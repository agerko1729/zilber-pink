import ZilberPink.SliceWitnessBranch
import ZilberPink.SliceWitnessPersist
import ZilberPink.ParallelPaths
import ZilberPink.SliceWitnessBudget
import ZilberPink.SliceWitnessWeaken
import ZilberPink.ParallelChart

/-!
# Arithmetic return disks in prescribed closed subsets of the base
-/

/-!
## Prescribing a closed subset of the projective base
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
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ}
namespace Constrained

variable {t : ℕ → Vec ((n+1)+d)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))} {T : ℕ → Finset (JetRing (n+1))}

variable (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p) {Y : Set X}

def liftTests (T : Finset (Pol n)) : Finset (Pol (n+1)) := T.image (MvPolynomial.rename Fin.succ)

theorem liftTests_iff (T : Finset (Pol n)) (v : Vec (n+1)) :
    v ∈ zeros (liftTests T) ↔ ∀ p ∈ T, eval (Fin.tail v) p = 0 := by
  simp only [zeros,mem_setOf_eq,liftTests,Finset.forall_mem_image,eval_rename]
  rfl

theorem closed_tests (hY : IsClosed Y) :
    ∃ B : Finset (Pol (n+1)), ∀ v ∈ range (F.position A), v ∈ zeros B ↔ M.value (F.ambient A v) ∈ Y := by
  obtain ⟨K,hK,rfl⟩ := (M.closed_iff Y).mp hY
  obtain ⟨E,hE⟩ := hK.1
  obtain ⟨T,hT,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp
    (IsNoetherian.noetherian (Ideal.span E))
  refine ⟨liftTests T,fun v hv => ?_⟩
  obtain ⟨h,hv⟩ := F.ambient_mem A v hv
  rw [liftTests_iff,mem_preimage,M.cone_chart h hK,hv,hE]
  refine ⟨fun ht => ?_,fun h p hp => h p (hT hp)⟩
  have hh : E ⊆ RingHom.ker (MvPolynomial.eval (Fin.tail v)) := by
    rw [← Submodule.span_le,he,Submodule.span_le]
    exact ht
  exact hh

theorem cutsOut_of_near (T : Finset (Pol n)) {B : Finset (Pol (n+1))}
    (hB : ∀ v ∈ range (F.position A), v ∈ zeros B ↔ M.value (F.ambient A v) ∈ Y)
    {v : Vec (n+1)} (hv : v ∈ range (F.position A))
    (hh : M.Near (M.value (F.ambient A v)) (fun x => (∀ p ∈ T, eval (M.chart F.j x) p = 0) → x ∈ Y)) :
    CutsOut F A (liftTests T) B v := by
  have ht : ∀ᶠ y in 𝓝 (F.ambient A v), (∀ p ∈ T, eval (M.chart F.j (M.value y)) p = 0) → M.value y ∈ Y :=
    (M.eventually_point_iff _ _).mpr hh
  filter_upwards [eventually_nhdsWithin_iff.mp ((F.ambient_continuous A v hv).eventually ht)] with w h hw hz
  apply (hB w hw).mpr
  apply h hw
  rw [(F.ambient_mem A w hw).2]
  exact (liftTests_iff T w).mp hz

theorem plate_of_local_equations [IrreducibleSpace X] (T : Finset (Pol n)) (a : A.offsets) {v : Vec (n+1)}
    (hv : v ∈ F.plate A a)
    (hz : ∃ᶠ y in 𝓝 v, y ∈ F.plate A a ∧ y ≠ v ∧ ∀ p ∈ T, eval (Fin.tail y) p = 0) :
    F.plate A a ⊆ zeros (liftTests T) := by
  let G := (F.curve (A.line a)).planeModel
  have he : G.F.affine = F.plate A a := F.affine_eq_plate A a
  rw [← he] at hv hz ⊢
  intro z h p hp
  have hh := hz.mono fun y hy => (liftTests_iff T y).mpr hy.2.2 p hp
  have hc : eval v p = 0 := (isClosed_eq (continuous_eval p) continuous_const).closure_subset
    (mem_closure_iff_frequently.mpr hh)
  exact G.polynomial_zero_of_accumulation p hv hc
    (hz.mono fun y hy => ⟨hy.1,hy.2.1,(liftTests_iff T y).mpr hy.2.2 p hp⟩) z h

end Constrained
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

/-!
## Full arithmetic returns on a varying locus containing an admissible slice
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

/-! ## Return disks on the base -/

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

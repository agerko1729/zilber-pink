import ZilberPink.ParallelMark
import ZilberPink.ParallelSample

/-!
# Reaching moving marked curves with subpower field and coordinate costs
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

theorem exists_mark (v : Vec (n+1)) (hv : v ∈ range (F.position A)) (ht : F.offsetMap A v ∈ A.offsets)
    {J : CoeffField} [NumberField J] (hJ : ∀ i, v i ∈ J) :
    ∃ B : D.Mark, B.center = v ∧ finrank ℚ B.J ≤ finrank ℚ D.E * finrank ℚ J := by
  let a : A.offsets := ⟨_,ht⟩
  let L := A.line a
  obtain ⟨w,hw⟩ := (F.range_slice A a v).mpr ⟨hv,rfl⟩
  let T := D.E ⊔ J
  letI : NumberField T := NumberField.of_module_finite ℚ _
  have hT : ∀ i, (F.curve L).planeModel.F.pos w i ∈ T := fun i =>
    (le_sup_right : J ≤ T) (hw.symm ▸ hJ i)
  exact ⟨⟨a,(F.model L).value w,T,le_sup_left,hT⟩,hw,IntermediateField.finrank_sup_le ..⟩

theorem exists_marks (hu : Tendsto u (I : Filter ℕ) atTop)
    (hQ : LowHeightList I u Q) (hz : ∀ᶠ a in (I : Filter ℕ), z a ∈ range (F.position A) ∩ Locus.positive (Q a)) :
    ∃ (B : ℕ → D.Mark), Subpower I (fun a => finrank ℚ (B a).J) u ∧ Small I u (fun a => (B a).center) ∧
      ∀ᶠ a in (I : Filter ℕ), JoinedIn (range (F.position A) ∩ Locus.positive (Q a)) (z a) (B a).center := by
  classical
  obtain ⟨b,⟨c,hc,hs⟩,h⟩ := D.exists_parallel_sample hu hQ hz
  have hm : ∀ᶠ a in (I : Filter ℕ), ∃ B : D.Mark, B.center = b a ∧ finrank ℚ B.J ≤ finrank ℚ D.E * c a := by
    filter_upwards [h,hs] with a ha hs
    obtain ⟨J,hJ,_,hv,hdeg,_⟩ := hs
    letI := hJ
    obtain ⟨B,h₁,h₂⟩ := D.exists_mark _ ha.1.target_mem.1 ha.2 hv
    exact ⟨B,h₁,h₂.trans (Nat.mul_le_mul_left _ hdeg)⟩
  obtain ⟨_,B₀,_⟩ := hm.exists
  let B := fun a => if h : ∃ B : D.Mark, B.center = b a ∧ finrank ℚ B.J ≤ finrank ℚ D.E * c a then h.choose else B₀
  have he : ∀ᶠ a in (I : Filter ℕ), (B a).center = b a ∧ finrank ℚ (B a).J ≤ finrank ℚ D.E * c a := by
    filter_upwards [hm] with a h
    rw [show B a = h.choose from dif_pos h]
    exact h.choose_spec
  refine ⟨B,?_,⟨c,hc,?_⟩,?_⟩
  · intro k
    filter_upwards [he,((subpower_const hu (finrank ℚ D.E)).mul hc) k] with a he hk
    exact (Nat.pow_le_pow_left he.2 k).trans hk
  · filter_upwards [hs,he] with a hs he
    rwa [he.1]
  filter_upwards [h,he] with a h he
  rw [he.1]
  exact h.1

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

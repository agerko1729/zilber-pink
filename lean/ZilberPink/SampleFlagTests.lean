import ZilberPink.PrecisionFlagTests
import ZilberPink.SampleOrbitRank

/-!
# Precision flag tests for samples transported from a subvariety

The sample can have extra Hodge tensors. Use a path in the
subvariety to a point of maximal group dimension and carry
both flags onward into the same marking. The height bound
concerns the generic tensors in that marking.
-/

namespace ZilberPink.Coordinates

open Filter Precision Set Tensor
open scoped Topology

variable {r : ℕ} {Q Q' : Matrix (Fin r) (Fin r) ℚ} {A B C : Mat r}

/-- A polarized splitting at the sample and a group bound suffice
for the filtered line test. The rank test uses the reference group
acting at the sample flag. -/
theorem Tensor.FlagSystem.vanishes_of_group_rank {w n : ℤ} {a : Fin r → ℤ}
    {hB : Polarized w a Q B} (F : FlagSystem hB n) (hC : Polarized w a Q' C)
    (hg : pointGroup w a C ⊆ pointGroup w a B)
    (hr : Filtered.rank (parabolicSpace a C) (lieSpace (rational_pointGroup w a B hB.basis)) ≤ n)
    (hA : A.det ≠ 0) (he : ∀ p, step a A p = step a C p) :
    ∀ p ∈ F.E, MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij => A ij.1 ij.2) p = 0 := by
  have hv := F.D.balanced_of_torus hC ((torus_le_pointGroup _ _ _).trans hg)
  apply (F.test A hA).mp
  refine ⟨vanishing_below_of_step_le hC.basis hA (fun p => (he p).ge) (fun s hs => hv s hs.ne), ?_⟩
  rwa [parabolicSpace_eq_of_step_eq he]

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {Z : Subvariety X} {x y z : X}

/-- A common marking for the sample and the reference group.
The reference frame may be replaced by any polarized splitting
defining the same point group. The sample frame need only
represent the transported filtration. -/
def SampleFlag (Z : Subvariety X) (B A : Mat r) : Prop :=
  A.det ≠ 0 ∧ ∃ (x y z : X) (γ : Path (M.point x) (M.point y)) (η : Path (M.point y) (M.point z)),
    V.SamplePath Z γ ∧
    pointGroup V.weight V.label B = pointGroup V.weight V.label (V.transportedFrame η).val ∧
    ∀ p, step V.label A p = step V.label (V.transportedFrame (γ.trans η)).val p

variable {V}

theorem SamplePath.sampleFlag {γ : Path (M.point x) (M.point y)} (h : V.SamplePath Z γ)
    (η : Path (M.point y) (M.point z)) (hA : A.det ≠ 0)
    (he : ∀ p, step V.label A p = step V.label (V.transportedFrame (γ.trans η)).val p) :
    V.SampleFlag Z (V.transportedFrame η).val A :=
  ⟨hA, x, y, z, γ, η, h, rfl, he⟩

theorem SamplePath.sampleFlag_at_target {γ : Path (M.point x) (M.point y)} (h : V.SamplePath Z γ)
    (hA : A.det ≠ 0) (he : ∀ p, step V.label A p = step V.label (V.transportedFrame γ).val p) :
    V.SampleFlag Z (V.H y y) A := by
  refine ⟨hA, x, y, y, γ, .refl _, h, ?_, fun p => ?_⟩
  · simp only [transportedFrame, transportChange_refl_l, one_mul]
  · rw [he, V.step_transportedFrame, V.step_transportedFrame, V.transportChange_trans,
      RationalChange.comp_image, transportChange_refl_l,
      show (1 : Mat r).mulVec = id from funext Matrix.one_mulVec, image_id]

theorem SampleFlag.vanishes (h : V.SampleFlag Z B A) (hs : M.Smooth)
    {hB : Polarized V.weight V.label Q B} (F : FlagSystem hB (V.data.a Z)) :
    ∀ p ∈ F.E, MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij => A ij.1 ij.2) p = 0 := by
  obtain ⟨hA, x, y, z, γ, η, hγ, hg, hf⟩ := h
  obtain ⟨hle, hr⟩ := hγ.group_rank_trans hs η
  have hl : lieSpace (rational_pointGroup V.weight V.label _ hB.basis) =
      lieSpace (rational_pointGroup V.weight V.label _ (V.polarized_transportedFrame η).basis) :=
    SetLike.coe_injective (congrArg lie hg)
  apply F.vanishes_of_group_rank (V.polarized_transportedFrame (γ.trans η)) (hle.trans hg.ge) _ hA hf
  rw [hl, hr]

variable (V)

/-- Keep the sample and its transport fixed. The reference
transport is chosen compatibly and its height must be bounded
in the resulting marking. -/
theorem exists_sampleFlag_of_transport (hs : M.Smooth) (hx : x ∈ (Z : Set X))
    (hy : y ∈ (Z : Set X)) (hm : V.dimPointLie y = V.data.g Z)
    (δ : Path (M.point x) (M.point z)) (hA : A.det ≠ 0)
    (he : ∀ p, step V.label A p = step V.label (V.transportedFrame δ).val p) :
    ∃ η : Path (M.point y) (M.point z), V.SampleFlag Z (V.transportedFrame η).val A := by
  obtain ⟨γ, hγ⟩ := V.exists_samplePath hs hx hy hm
  refine ⟨γ.symm.trans δ, hγ.sampleFlag _ hA fun p => ?_⟩
  rw [he, V.step_transportedFrame, V.step_transportedFrame, V.transportChange_trans,
    RationalChange.comp_image, V.transportChange_trans, RationalChange.comp_image,
    V.transportChange_symm_l]
  exact congrArg ((V.transportChange δ).l.mulVec '' ·) ((V.transportChange γ).reverse_image rfl).symm

/-- Construct the flag-test fields without assuming orbit
membership or a rank test at the sample. -/
theorem precision_tests_of_sampleFlags (hs : M.Smooth)
    {Q : ℕ → Matrix (Fin r) (Fin r) ℚ} {B : ℕ → Mat r}
    (hB : ∀ i, Polarized V.weight V.label (Q i) (B i))
    {l : Filter ℕ} {u : ℕ → ℕ} {Y Z : ℕ → Subvariety X}
    (q : ∀ i, V.MarkedGraph (Y i)) (I : Type)
    (c : ∀ i, Vec (q i).t → I → ℂ) (S : Fin r × Fin r → MvPolynomial I ℤ) (x : ℕ → I → ℂ)
    (hu : Tendsto u l atTop) (hb : ∀ᶠ i in l, pointBasisHeight V.weight V.label (B i) ≤ u i)
    (hx : ∀ᶠ i in l, V.SampleFlag (Z i) (B i) (frameValue S (x i)))
    (he : ∀ᶠ i in l, ∀ᶠ t in 𝓝 0, frameValue S (c i t) = (q i).flagFrame t) :
    ∃ E : ℕ → Finset (MvPolynomial I ℂ), LowHeightList l u E ∧
      (∀ᶠ i in l, ∀ e ∈ E i, MvPolynomial.eval (x i) e = 0) ∧
      ∀ᶠ i in l, (q i).DetectsFlag (Z i) (c i) (E i) := by
  obtain ⟨F, hF⟩ := low_flagSystems V.weight V.label hB (fun i => V.data.a (Z i)) hu hb
  refine ⟨fun i => (F i).pullback S, hF I S, ?_, ?_⟩
  · exact hx.mono fun i hi => ((F i).eval_pullback S (x i)).mpr (hi.vanishes hs (F i))
  · exact he.mono fun i hi => (q i).detectsFlag_of_system (c i) S (F i) hi

end Variation
end ZilberPink.Coordinates

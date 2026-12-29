import ZilberPink.PureVariations.Lattices
import ZilberPink.StalkVariationCharts
import ZilberPink.CornerStepMatch
import ZilberPink.EllipticModularColumns

/-!
# Holomorphic generation and transversality in arbitrary flat markings

On an overlap, the change of complex coordinates is locally constant:
its columns are the coordinates of integral basis sections. Hence a
horizontal frame along a plot gives such a frame in any flat marking.
-/

namespace ZilberPink.Coordinates.PureVariations
open Function Set Filter TopologicalSpace CategoryTheory LatticeSheaf
open scoped Topology TensorProduct
noncomputable section

variable {B : TopCat.{0}} {S : B.Presheaf AddCommGrpCat.{0}}
    {U V : Opens B} {r : ℕ}

/-- Express a filtration step in the coordinates of the given marking. -/
def markedStep (F : StalkSteps S) (P : Marking S r U) (x : B) (p : ℤ) : Set (Vec r) := by
  classical
  exact if h : x ∈ U then P.complexCoordinates h '' (F x p : Set _) else ∅

theorem markedStep_eq (F : StalkSteps S) (P : Marking S r U) {x : B} (h : x ∈ U) (p : ℤ) :
    markedStep F P x p = P.complexCoordinates h '' (F x p : Set _) := by
  simp only [markedStep, dif_pos h]

theorem markedStep_frames (F : StalkSteps S) (A : Frames S r) (i x : B) (p : ℤ) :
    markedStep F (A.marking i) x p = A.chartStep F i x p := rfl

private def change (P : Marking S r U) (L : Marking S r V) {x : B} (hx : x ∈ U) (kx : x ∈ V) :
    Vec r ≃ₗ[ℂ] Vec r := (P.complexCoordinates hx).symm.trans (L.complexCoordinates kx)

private theorem change_single (P : Marking S r U) (L : Marking S r V)
    {x : B} (hx : x ∈ U) (kx : x ∈ V) (i j : Fin r) :
    change P L hx kx (Pi.single i 1) j =
      ((L.fiber kx).symm (S.germ U x hx (P.basisSections (Pi.single i 1))) j : ℂ) := by
  rw [← coords_single P hx i, change, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    Marking.complexCoordinates_tmul, mul_one]
  rfl

/-- A single invertible matrix relates all steps on a neighborhood of the center. -/
theorem markedStep_change (F : StalkSteps S) (P : Marking S r U) (L : Marking S r V)
    {x : B} (hx : x ∈ U) (kx : x ∈ V) :
    ∃ T : Mat r, T.det ≠ 0 ∧ ∀ᶠ y in 𝓝 x, ∀ p, T.mulVec '' markedStep F P y p = markedStep F L y p := by
  let e := change P L hx kx
  let T := LinearMap.toMatrix' e.toLinearMap
  have ht : T.mulVec = e := funext (LinearMap.toMatrix'_mulVec e.toLinearMap)
  have hd := ((Matrix.isUnit_iff_isUnit_det T).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (ht ▸ e.injective))).ne_zero
  refine ⟨T, hd, ?_⟩
  have hs (i : Fin r) := L.locally_constant kx hx (P.basisSections (Pi.single i 1))
  filter_upwards [U.isOpen.mem_nhds hx, V.isOpen.mem_nhds kx, eventually_all.mpr hs] with y hy ky h p
  have he : e = change P L hy ky := by
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun ℂ (Fin r)).ext
    intro i
    ext j
    rw [Pi.basisFun_apply]
    change change P L hx kx (Pi.single i 1) j = change P L hy ky (Pi.single i 1) j
    rw [change_single, change_single, h i ky hy]
  rw [markedStep_eq F P hy, markedStep_eq F L ky, ht, he, ← image_comp]
  have hf : change P L hy ky ∘ P.complexCoordinates hy = L.complexCoordinates ky :=
    funext fun v => by simp [change]
  rw [hf]

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (D : StalkVariation M r) {W : Opens M.analyticBase} {g : Vec d → X}

/-- A simultaneous holomorphic frame for all the filtration steps in the given
marking, with Griffiths transversality at the center. -/
theorem exists_horizontal_frame (P : Marking D.lattice.presheaf r W)
    (hg : M.Plot g) (h : M.point (g 0) ∈ W) :
    ∃ A : Vec d → Mat r, HorizontalFrame D.label A A ∧
      ∀ᶠ t in 𝓝 0, ∀ p, step D.label (A t) p = markedStep D.F P (M.point (g t)) p := by
  let x := M.point (g 0)
  let L := D.frames.marking x
  obtain ⟨T, hd, ht⟩ := markedStep_change D.F L P (D.frames.covers x) h
  obtain ⟨H, hH⟩ := D.exists_splitting
  obtain ⟨A, ha⟩ := (D.charts hH).preferred hg
  change HorizontalFrame D.label (H (g 0) ∘ g) A at ha
  refine ⟨fun t => T * A t, ha.of_change T hd ?_, ?_⟩
  · filter_upwards [ha.flags] with t he p
    rw [← he.2 p]
    exact (columnSpace_mul T (A t) _).symm
  have hf : Tendsto (M.point ∘ g) (𝓝 0) (𝓝 x) := hg.continuousAt_point.tendsto
  filter_upwards [ha.flags, hf.eventually ((D.frames.U x).isOpen.mem_nhds (D.frames.covers x)),
    hf.eventually ht] with t he hy hc p
  calc
    step D.label (T * A t) p = T.mulVec '' step D.label (A t) p := columnSpace_mul _ _ _
    _ = T.mulVec '' markedStep D.F L (M.point (g t)) p :=
      congrArg (T.mulVec '' ·) ((he.2 p).trans ((hH (g 0) (g t) hy).2 p))
    _ = markedStep D.F P (M.point (g t)) p := hc p

/-- The two conditions on holomorphic section germs hold in every marking and
along every plot. The rank of the marking is automatically the rank of the lattice. -/
theorem horizontal_steps {s : ℕ} (P : Marking D.lattice.presheaf s W)
    (hg : M.Plot g) (h : M.point (g 0) ∈ W) :
    HorizontalSteps (fun t => markedStep D.F P (M.point (g t))) := by
  have he : s = r := (marking_rank P h).symm.trans
    (marking_rank (D.frames.marking _) (D.frames.covers _))
  subst s
  obtain ⟨A, ha, hs⟩ := exists_horizontal_frame D P hg h
  exact (horizontalSteps_iff.mpr ⟨ha.generated, ha.sections⟩).congr (hs.mono fun _ he => funext he)

end
end ZilberPink.Coordinates.PureVariations

/-!
## Constancy of the Hodge numbers

Holomorphic sections extending a basis stay independent near the center.
Applying this to two opposite steps whose dimensions sum to the rank
gives local constancy. On an irreducible base we can then use one list
of Hodge indices in every marking.
-/

namespace ZilberPink.Coordinates.PureVariations

open Set Filter Module LatticeSheaf
open scoped Topology
noncomputable section

variable {d r : ℕ}

private theorem eventually_rank_le {U : Vec d → ℤ → Set (Vec r)}
    (h : HorizontalSteps U) (p : ℤ) (S : Submodule ℂ (Vec r)) (he : (S : Set _) = U 0 p) :
    ∀ᶠ t in 𝓝 0, ∀ T : Submodule ℂ (Vec r), (T : Set _) = U t p →
      finrank ℂ S ≤ finrank ℂ T := by
  let b := finBasis ℂ S
  choose g ha hg hm using fun i => h.generated p (b i).val (he ▸ (b i).property)
  have hi : LinearIndependent ℂ (fun i => g i 0) := by
    simp only [hg]
    exact b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hc : ContinuousAt (fun t i => g i t) 0 :=
    continuousAt_pi.mpr fun i => (ha i).continuousAt
  filter_upwards [hc.tendsto.eventually (isOpen_setOf_linearIndependent.mem_nhds hi),
    eventually_all.mpr hm] with t ht hm'
  intro T hT
  rw [← hT] at hm'
  have hl : LinearIndependent ℂ (fun i => (⟨g i t, hm' i⟩ : T)) :=
    LinearIndependent.of_comp T.subtype ht
  simpa only [Fintype.card_fin] using hl.fintype_card_le_finrank

private theorem perm_of_step_ranks {a b : Fin r → ℤ} {B C : Mat r}
    (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (h : ∀ p, finrank ℂ (stepSpace a B p) = finrank ℂ (stepSpace b C p)) :
    ∃ s : Equiv.Perm (Fin r), b ∘ s = a := by
  let upper (c : Fin r → ℤ) (p : ℤ) := Finset.univ.filter (fun j => p ≤ c j)
  have hu (p) : (upper a p).card = (upper b p).card := by
    simpa only [JointCusp.Corner.step_rank a p hB, JointCusp.Corner.step_rank b p hC] using h p
  have hc (c : Fin r → ℤ) (p : ℤ) :
      Fintype.card {j // c j = p} = (upper c p).card - (upper c (p+1)).card := by
    have hi : upper c (p+1) ⊆ upper c p := by
      intro j hj
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    have he : Finset.univ.filter (fun j => c j = p) = upper c p \ upper c (p+1) := by
      ext j
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      omega
    rw [Fintype.card_subtype, he, Finset.card_sdiff_of_subset hi]
  let e (p : ℤ) : {j // a j = p} ≃ {j // b j = p} :=
    Fintype.equivOfCardEq (by rw [hc, hc, hu, hu])
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

private theorem rank_in_chart {A : M.analyticBase.Sheaf AddCommGrpCat.{0}}
    (e : Frames A.presheaf r) (F : StalkSteps A.presheaf) {i x : X}
    (hi : M.point x ∈ e.U (M.point i)) {a : Fin r → ℤ} {B : Mat r}
    (he : ∀ p, step a B p = e.chartStep F (M.point i) (M.point x) p) (p : ℤ) :
    finrank ℂ (stepSpace a B p) = finrank ℂ (F (M.point x) p) := by
  let f := (e.marking (M.point i)).complexCoordinates hi
  have h : stepSpace a B p = (F (M.point x) p).map f.toLinearMap := by
    apply SetLike.coe_injective
    exact (he p).trans (e.chartStep_eq F hi p)
  rw [h, f.finrank_map_eq]

/-- Local generation and pointwise polarized splittings give a common
list of first Hodge indices. No continuity of the chosen splittings is needed. -/
theorem exists_common_label [IrreducibleSpace X] (_hs : M.Smooth)
    (A : M.analyticBase.Sheaf AddCommGrpCat.{0}) (e : Frames A.presheaf r)
    (F : StalkSteps A.presheaf) (w : ℤ) (Q : X → Matrix (Fin r) (Fin r) ℚ)
    (hp : ∀ (i x : X), M.point x ∈ e.U (M.point i) → ∃ (a : Fin r → ℤ) (B : Mat r),
      Polarized w a (Q i) B ∧ ∀ p, step a B p = e.chartStep F (M.point i) (M.point x) p)
    (hh : ∀ x, ∃ (d : ℕ) (P : M.LocalPlot univ x d),
      HorizontalSteps (fun t => e.chartStep F (M.point x) (M.point (P.g t)))) :
    ∃ a : Fin r → ℤ, ∀ (i x : X), M.point x ∈ e.U (M.point i) → ∃ B : Mat r,
      Polarized w a (Q i) B ∧ ∀ p, step a B p = e.chartStep F (M.point i) (M.point x) p := by
  let D (p : ℤ) (z : M.Points) := finrank ℂ (F z p)
  have hd (x : X) (p : ℤ) : D p (M.point x) + D (w+1-p) (M.point x) = finrank ℂ (Vec r) := by
    obtain ⟨a, B, hB, he⟩ := hp x x (e.covers _)
    simpa only [rank_in_chart e F (e.covers _) he] using WeightEstimate.finrank_steps hB.basis hB p
  have hl (x : X) (p : ℤ) : ∀ᶠ z in 𝓝 (M.point x), D p (M.point x) ≤ D p z := by
    obtain ⟨a, B, hB, he⟩ := hp x x (e.covers _)
    obtain ⟨d, P, hP⟩ := hh x
    apply (M.eventually_point_iff x _).mpr
    apply P.near_of_eventually
    have hu : ∀ᶠ t in 𝓝 0, M.point (P.g t) ∈ e.U (M.point x) :=
      P.plot.continuousAt_point.tendsto.eventually
        ((e.U (M.point x)).isOpen.mem_nhds (by simpa [P.center] using e.covers (M.point x)))
    have ht := eventually_rank_le hP p (stepSpace a B p) (by rw [P.center]; exact he p)
    filter_upwards [hu, ht] with t hui hti
    obtain ⟨b, C, hC, hf⟩ := hp x (P.g t) hui
    have h := hti (stepSpace b C p) (hf p)
    rwa [rank_in_chart e F (e.covers _) he, rank_in_chart e F hui hf] at h
  have hc (p : ℤ) : IsLocallyConstant (D p) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
    filter_upwards [hl (M.value z) p, hl (M.value z) (w+1-p)] with y hy hy'
    have h₁ := hd (M.value z) p
    have h₂ := hd (M.value y) p
    simp only [M.point_value] at hy hy' h₁ h₂
    omega
  letI := M.pathConnected_points
  let y := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨a, B, hB, he⟩ := hp y y (e.covers _)
  refine ⟨a, fun i x hi => ?_⟩
  obtain ⟨b, C, hC, hf⟩ := hp i x hi
  have h (p) : finrank ℂ (stepSpace a B p) = finrank ℂ (stepSpace b C p) := by
    rw [rank_in_chart e F (e.covers _) he, rank_in_chart e F hi hf]
    exact (hc p).apply_eq_of_preconnectedSpace (M.point y) (M.point x)
  obtain ⟨s, hs⟩ := perm_of_step_ranks hB.basis hC.basis h
  exact ⟨ColumnOrder.reorder s C, ColumnOrder.polarized s C hs hC,
    fun p => (ColumnOrder.steps s C hs p).trans (hf p)⟩

end
end ZilberPink.Coordinates.PureVariations

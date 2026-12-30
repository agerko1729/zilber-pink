import ZilberPink.PureVariations.Fibers
import ZilberPink.StalkVariationCharts
import ZilberPink.IntegralChange

/-!
# Polarizable integral variations and their flat coordinates

The lattice, weight and filtration are the input. A polarization
and the markings used to check holomorphy and transversality are
auxiliary. A framed variation also gives an action of a matrix
level on a reference stalk.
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
## The filtered lattice
-/

namespace ZilberPink.Coordinates.PureVariations

open Function Set Filter TopologicalSpace CategoryTheory Opposite LatticeSheaf
open scoped Topology TensorProduct
noncomputable section

/-- The topological space and the germs of analytic parametrizations used
in the local section test. Plots are tested only at the origin. -/
structure PlotSpace where
  space : TopCat.{0}
  plot : ∀ {d : ℕ}, (Vec d → space) → Prop

/-- A filtration on a sheaf, before imposing any Hodge conditions. -/
structure FilteredLattice (T : PlotSpace) where
  lattice : T.space.Sheaf AddCommGrpCat.{0}
  weight : ℤ
  F : StalkSteps lattice.presheaf

variable {T : PlotSpace} (D : FilteredLattice T)

/-- A locally constant sheaf of finite free integral lattices, endowed
with a holomorphic horizontal filtration of pure weight and admitting
a flat rational polarization. No uniform rank or Hodge numbers are supplied. -/
structure IsVariation : Prop where
  locallyFree : ∀ x : T.space, ∃ (r : ℕ) (U : Opens T.space),
    x ∈ U ∧ Nonempty (ConstantOn D.lattice.presheaf r U)
  polarizable : ∃ b : Forms D.lattice.presheaf,
    Flat b ∧ ∀ x, Polarizes D.weight (D.F x) (b x)
  horizontal : ∀ {U : Opens T.space} {r : ℕ} (P : Marking D.lattice.presheaf r U)
    {d : ℕ} {g : Vec d → T.space}, T.plot g → g 0 ∈ U →
    HorizontalSteps (fun t => markedStep D.F P (g t))

theorem IsVariation.exists_rank [PreconnectedSpace T.space] [Nonempty T.space]
    (h : IsVariation D) : ∃ r, LocalSystem D.lattice.presheaf r := by
  have hk : ∀ x : T.space, ∃ (r : ℕ) (U : Opens T.space),
      x ∈ U ∧ Nonempty (Marking D.lattice.presheaf r U) := by
    intro x
    obtain ⟨r, U, hx, ⟨P⟩⟩ := h.locallyFree x
    exact ⟨r, U, hx, ⟨P.marking⟩⟩
  let w := Classical.choice (inferInstance : Nonempty T.space)
  refine ⟨Module.finrank ℂ (ComplexStalk D.lattice.presheaf w), fun x => ?_⟩
  obtain ⟨r, U, hx, ⟨P⟩⟩ := h.locallyFree x
  rw [rank_constant hk w x, marking_rank P.marking hx]
  exact ⟨U, hx, ⟨P⟩⟩

variable {B : TopCat.{0}} {S : B.Presheaf AddCommGrpCat.{0}} {b : Forms S} {r : ℕ}

theorem Flat.frames (hb : Flat b) (h : LocalSystem S r) :
    ∃ (e : Frames S r) (Q : B → Matrix (Fin r) (Fin r) ℚ),
      ∀ (i x : B) (hx : x ∈ e.U i), Represents b (e.marking i) hx (Q i) := by
  classical
  have h' (x : B) : ∃ (U : Opens B) (_ : x ∈ U) (P : Marking S r U)
      (q : Matrix (Fin r) (Fin r) ℚ), ∀ (y : B) (hy : y ∈ U), Represents b P hy q := by
    obtain ⟨V, hx, ⟨P⟩⟩ := h x
    obtain ⟨q, hq⟩ := hb.near P.marking hx
    obtain ⟨W, hw, ho, hx'⟩ := mem_nhds_iff.mp (hq.and (V.isOpen.mem_nhds hx))
    let U : Opens B := ⟨W, ho⟩
    have hu : U ≤ V := fun _ hy => (hw hy).2
    refine ⟨U, hx', restrictMarking P.marking hu, q, fun y hy v u => ?_⟩
    rw [coords_restrict]
    exact (hw hy).1 (hu hy) v u
  choose U hU P Q hQ using h'
  let C := fun i j x => if hx : x ∈ U i ∧ x ∈ U j then
    LinearMap.toMatrix' (((P j).fiber hx.2).trans ((P i).fiber hx.1).symm).toLinearMap else 0
  refine ⟨⟨U, hU, P, C, ?_⟩, Q, hQ⟩
  intro i j x hi hj v
  simp only [C, dif_pos (And.intro hi hj), LinearMap.toMatrix'_mulVec]
  exact ((P i).fiber hi).apply_symm_apply _

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

def modelSpace (M : ProjectiveModel X n) : PlotSpace where
  space := M.analyticBase
  plot g := M.Plot (M.value ∘ g)

def unmark (E : StalkVariation M r) : FilteredLattice (modelSpace M) :=
  ⟨E.lattice, E.weight, E.F⟩

def stalkForm (E : StalkVariation M r) : Forms E.lattice.presheaf := fun x =>
  let e := (E.frames.marking x).complexCoordinates (E.frames.covers x)
  (matrixForm (E.Q (M.value x))).comp e.toLinearMap e.toLinearMap

theorem stalkForm_apply (E : StalkVariation M r) (x : M.analyticBase)
    (v u : ComplexStalk E.lattice.presheaf x) :
    stalkForm E x v u = E.form x v u := by
  change matrixForm _ _ _ = _
  rw [matrixForm_apply]
  exact E.flat (M.value x) (M.value x) (E.frames.covers x) v u

theorem unmark_variation (E : StalkVariation M r) : IsVariation (unmark E) := by
  have hk (i x : M.analyticBase) (h : x ∈ E.frames.U i) :
      Represents (stalkForm E) (E.frames.marking i) h (E.Q (M.value i)) := by
    intro v u
    rw [matrixForm_apply, stalkForm_apply]
    exact E.flat (M.value i) (M.value x) h v u
  refine ⟨fun x => ⟨r, E.frames.localSystem x⟩, ⟨stalkForm E, ?_, ?_⟩, ?_⟩
  · exact flat_of_local fun x =>
      ⟨E.frames.U x, E.frames.covers x, r, E.frames.marking x, E.Q (M.value x), hk x⟩
  · intro x
    let h := E.frames.covers x
    apply (polarizes_iff _ _ (hk x x h) (E.F x) E.weight).mpr
    obtain ⟨A, ha, hf⟩ := E.pure (M.value x) (M.value x) h
    apply isPolarized_of_frame ha
    intro p
    exact (hf p).trans (E.frames.chartStep_eq E.F h p)
  intro U s P d g hg h
  exact horizontal_steps E P (g := M.value ∘ g) hg h

end
end ZilberPink.Coordinates.PureVariations

/-!
## Markings and the action of a level
-/

namespace ZilberPink.Coordinates.PureVariations

open Function Set Filter TopologicalSpace CategoryTheory Opposite LatticeSheaf
open scoped Topology TensorProduct
noncomputable section

variable {T U : PlotSpace} {r : ℕ}

/-- Auxiliary choices on the intrinsic space. These supplement the
original filtration, never replace its lattice. -/
structure Framed (T : PlotSpace) (r : ℕ) where
  D : FilteredLattice T
  valid : IsVariation D
  e : Frames D.lattice.presheaf r
  label : Fin r → ℤ
  Q : T.space → Matrix (Fin r) (Fin r) ℚ
  form : ∀ x, ComplexStalk D.lattice.presheaf x → ComplexStalk D.lattice.presheaf x → ℂ
  flat : ∀ (i x : T.space) (h : x ∈ e.U i) u v,
    pairing (Q i) ((e.marking i).complexCoordinates h u)
      ((e.marking i).complexCoordinates h v) = form x u v
  pure : ∀ (i x : T.space), x ∈ e.U i → ∃ A : Mat r,
    Polarized D.weight label (Q i) A ∧ ∀ p, step label A p = e.chartStep D.F i x p

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

def framed (E : StalkVariation M r) : Framed (modelSpace M) r :=
  ⟨unmark E, unmark_variation E, E.frames, E.label, E.Q, E.form, E.flat, E.pure⟩

def Framed.stalk [IrreducibleSpace X] (L : Framed (modelSpace M) r)
    (hs : M.Smooth) : StalkVariation M r where
  lattice := L.D.lattice
  frames := L.e
  weight := L.D.weight
  label := L.label
  F := L.D.F
  form := L.form
  Q := L.Q
  flat := L.flat
  pure := L.pure
  horizontal x := by
    obtain ⟨A⟩ := hs.2.exists_local_plot x
    have hi : M.point (A.g 0) ∈ L.e.U (M.point x) := by rw [A.center]; exact L.e.covers _
    exact ⟨_, A, L.valid.horizontal (L.e.marking _) (g := M.point ∘ A.g) A.plot hi⟩

theorem stalk_framed [IrreducibleSpace X] (hs : M.Smooth) (E : StalkVariation M r) :
    (framed E).stalk hs = E := rfl

namespace Framed

def transport (L : Framed T r) (h : T = U) : Framed U r := h ▸ L

theorem transport_back (L : Framed T r) (h : T = U) :
    (L.transport h).transport h.symm = L := by cases h; rfl

end Framed

private def operator {U : Type} (e : U ≃ Vec r) (g : RationalChange r) : U → U :=
  fun v => e.symm (g.l.mulVec (e v))

private theorem operator_injective {U : Type} (e : U ≃ Vec r) : Function.Injective (operator e) := by
  intro g h he
  apply RationalChange.eq_of_left_eq
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  exact e.symm.injective (congrFun he v)

/-- The level as a set of transformations on the unmarked complex stalk. -/
def Framed.action (L : Framed T r) (z : T.space) (Γ : Subgroup (RationalChange r)) :
    Set (ComplexStalk L.D.lattice.presheaf z → ComplexStalk L.D.lattice.presheaf z) :=
  operator ((L.e.marking z).complexCoordinates (L.e.covers z)).toEquiv '' (Γ : Set _)

theorem Framed.action_injective (L : Framed T r) (z : T.space) : Function.Injective (L.action z) := by
  let e := ((L.e.marking z).complexCoordinates (L.e.covers z)).toEquiv
  intro Γ Δ h
  ext g
  have he := Set.ext_iff.mp h (operator e g)
  change operator e g ∈ operator e '' (Γ : Set _) ↔ operator e g ∈ operator e '' (Δ : Set _) at he
  simpa only [(operator_injective e).mem_set_image] using he

end
end ZilberPink.Coordinates.PureVariations

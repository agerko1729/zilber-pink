import ZilberPink.PureVariations.Fibers
import ZilberPink.PureVariations.Holomorphic

/-!
# Polarizable integral variations without chosen frames

Use a sheaf of abelian groups, an integer weight and subspaces of the
complexified stalks. Being a variation is a property of these data.
The tests for holomorphic sections and Griffiths transversality can
be made in every flat marking along every holomorphic plot.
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

variable [IrreducibleSpace X] (hs : M.Smooth) (D : FilteredLattice (modelSpace M))

include hs in
/-- Existence of a presentation without changing the sheaf or any filtration step. -/
theorem isVariation_iff : IsVariation D ↔ ∃ (r : ℕ) (E : StalkVariation M r), unmark E = D := by
  constructor
  · intro h
    letI : PathConnectedSpace (modelSpace M).space := M.pathConnected_points
    obtain ⟨r, hr⟩ := h.exists_rank
    obtain ⟨b, hb, hp⟩ := h.polarizable
    obtain ⟨e, Q, hQ⟩ := hb.frames hr
    let q := Q ∘ M.point
    have ht (i x : X) (hi : M.point x ∈ e.U (M.point i)) :
        ∃ (a : Fin r → ℤ) (A : Mat r), Polarized D.weight a (q i) A ∧
          ∀ p, step a A p = e.chartStep D.F (M.point i) (M.point x) p := by
      have k := (polarizes_iff _ _ (hQ _ _ hi) (D.F (M.point x)) D.weight).mp (hp (M.point x))
      obtain ⟨a, A, hA, hf⟩ := k.exists_frame
      exact ⟨a, A, hA, fun p => (hf p).trans (e.chartStep_eq D.F hi p).symm⟩
    have hh (x : X) : ∃ (d : ℕ) (P : M.LocalPlot univ x d),
        HorizontalSteps (fun t => e.chartStep D.F (M.point x) (M.point (P.g t))) := by
      obtain ⟨P⟩ := hs.2.exists_local_plot x
      have hi : M.point (P.g 0) ∈ e.U (M.point x) := by rw [P.center]; exact e.covers _
      exact ⟨_, P, h.horizontal (e.marking _) (g := M.point ∘ P.g) P.plot hi⟩
    obtain ⟨a, ha⟩ := exists_common_label hs D.lattice e D.F D.weight q ht hh
    let E : StalkVariation M r :=
      { lattice := D.lattice, frames := e, weight := D.weight, label := a, F := D.F
        form := fun x v u => b x v u, Q := q
        flat := fun i x hi v u => (matrixForm_apply _ _ _).symm.trans (hQ _ _ hi v u)
        pure := ha, horizontal := hh }
    exact ⟨r, E, rfl⟩
  rintro ⟨r, E, rfl⟩
  exact unmark_variation E

end
end ZilberPink.Coordinates.PureVariations

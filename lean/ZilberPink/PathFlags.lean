import ZilberPink.GenericMarking
import ZilberPink.ChosenPolarization
import ZilberPink.GermAnalytic

/-!
# Flags along a path in a fixed marking

Transport along the initial segment agrees with the matrix
obtained by lifting the lattice basis. Read the moving flag
in the initial marking. It admits continuous local frames,
even though the chosen splitting columns need not be continuous.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {x y : M.Points}

/-- The initial segment, parametrized on the full unit interval. -/
def initialPath (γ : Path x y) (t : I) : Path x (γ t) where
  toFun u := γ (t * u)
  continuous_toFun := γ.continuous.comp (continuous_const.mul continuous_id)
  source' := by simp
  target' := by simp

theorem transportChange_initialPath (γ : Path x y) (t : I) :
    V.transportChange (initialPath γ t) = V.transportAlong γ t := by
  let η := initialPath γ t
  have h (v : Fin r → ℤ) : V.lifted η v 1 = V.lifted γ v t := by
    have he : (fun u => V.latticeLift γ v (t * u)) = ⇑(V.latticeLift η v) := by
      apply (V.lattice_isCoveringMap.eq_liftPath_iff η.source).mpr
      refine ⟨(V.latticeLift γ v).continuous.comp (continuous_const.mul continuous_id),
        funext (fun u => V.latticeLift_proj γ v (t * u)), ?_⟩
      simp only [mul_zero]
      exact V.lattice_isCoveringMap.liftPath_zero γ ⟨x, v⟩ γ.source
    have hh : V.latticeLift η v 1 = V.latticeLift γ v t := by
      simpa only [mul_one] using (congrFun he 1).symm
    exact congrArg (fun p : V.latticeCore.TotalSpace => (show Fin r → ℤ from p.2)) hh
  have hm : V.liftMatrix η 1 = V.liftMatrix γ t := Matrix.ext fun i j => congrFun (h (Pi.single j 1)) i
  change V.transportChange η = _
  rw [← V.transportAlong_one η]
  apply RationalChange.eq_of_left_eq
  rw [V.transportAlong_l, V.transportAlong_l, hm]

variable {z w : X}

/-- The splitting at time `t`, transported back to the initial marking. -/
noncomputable def returningFrame (γ : Path (M.point z) (M.point w)) (t : I) : Mat r :=
  (V.transportAlong γ t).v * V.H (M.value (γ t)) (M.value (γ t))

theorem returningFrame_eq (γ : Path (M.point z) (M.point w)) (t : I) :
    V.returningFrame γ t = (V.transportedFrame (x := M.value (γ t)) (initialPath γ t).symm).val := by
  have h := V.transportChange_symm_l (initialPath γ t)
  rw [V.transportChange_initialPath] at h
  exact congrArg (· * V.H (M.value (γ t)) (M.value (γ t))) h.symm

@[simp] theorem returningFrame_zero (γ : Path (M.point z) (M.point w)) :
    V.returningFrame γ 0 = V.H z z := by
  simp [returningFrame, RationalChange.ofLattice, LinearMap.toMatrix'_id]

@[simp] theorem returningFrame_one (γ : Path (M.point z) (M.point w)) :
    V.returningFrame γ 1 = (V.transportedFrame γ.symm).val := by
  simp only [returningFrame, transportedFrame, transportAlong_one, Path.target,
    ProjectiveModel.value_point, transportChange_symm_l]

theorem polarized_returningFrame (γ : Path (M.point z) (M.point w)) (t : I) :
    Polarized V.weight V.label (V.Q z) (V.returningFrame γ t) := by
  rw [V.returningFrame_eq]
  exact V.polarized_transportedFrame _

theorem torus_returningFrame (γ : Path (M.point z) (M.point w)) (t : I) :
    hodgeTorus V.weight V.label (V.returningFrame γ t) ⊆ V.genericGroup z := by
  let y := M.value (γ t)
  let η : Path (M.point y) (M.point z) := (initialPath γ t).symm
  rw [V.returningFrame_eq]
  apply (torus_le_pointGroup _ _ _).trans
  have he : (V.transportChange η).act '' V.markedGroup y y =
      pointGroup V.weight V.label (V.transportedFrame η).val :=
    (V.transportChange η).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
  exact he.ge.trans (fun _ h => ⟨y, η, h⟩)

variable [IrreducibleSpace X]

theorem exists_continuousAt_flagFrame (hs : M.Smooth) {i : X} (hi : z ∈ V.patch i) :
    ∃ C : M.Points → Mat r, ContinuousAt C (M.point z) ∧
      ∀ᶠ y in 𝓝 (M.point z), (C y).det ≠ 0 ∧ ∀ p, step V.label (C y) p = step V.label (V.H i (M.value y)) p := by
  obtain ⟨P⟩ := hs.2.exists_local_plot z
  have hpi : P.g 0 ∈ V.patch i := P.center.symm ▸ hi
  obtain ⟨F, hF⟩ := V.transversality i _ _ P.plot (P.plot.eventually_of_near (V.openPatch _ _ hpi))
  let f := P.q ∘ M.chart P.j ∘ M.value
  have hf : ContinuousAt f (M.point z) := P.germAnalytic_parameters.continuousAt
  have he : f (M.point z) = 0 := P.origin
  have hc : ContinuousAt F 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hF.analytic i j).continuousAt
  refine ⟨F ∘ f, hc.comp_of_eq hf he, ?_⟩
  have hr : ∀ᶠ y in 𝓝 (M.point z), P.g (f y) = M.value y :=
    (M.eventually_point_iff _ _).mpr (P.recovers.mono fun _ h => (h (mem_univ _)).2)
  have ht : Tendsto f (𝓝 (M.point z)) (𝓝 0) := he ▸ hf.tendsto
  filter_upwards [hr, ht.eventually hF.flags] with y hy hh
  simpa only [Function.comp_apply, hy] using hh

theorem returningFrame_local (hs : M.Smooth) (γ : Path (M.point z) (M.point w)) (t : I) :
    ∃ C : I → Mat r, ContinuousAt C t ∧
      ∀ᶠ s in 𝓝 t, (C s).det ≠ 0 ∧ ∀ p, step V.label (C s) p = step V.label (V.returningFrame γ s) p := by
  let i := M.value (γ t)
  let e := V.transportAlong γ t
  obtain ⟨F, hc, hf⟩ := V.exists_continuousAt_flagFrame hs (V.covers i)
  have hF : ContinuousAt (F ∘ γ) t := hc.comp_of_eq γ.continuous.continuousAt rfl
  refine ⟨fun s => e.v * F (γ s), continuousAt_const.mul hF, ?_⟩
  filter_upwards [V.transportAlong_near γ t, (γ.continuous.tendsto t).eventually hf] with s hh hs'
  obtain ⟨hi, he⟩ := hh
  let j := M.value (γ s)
  let f := V.transition hi (V.covers j)
  have hm : e.v * f.l = (V.transportAlong γ s).v := by
    have h : (V.transportAlong γ s).v * f.v = e.v := congrArg RationalChange.v he
    rw [← h, mul_assoc, f.vl, mul_one]
  have hstep := f.step_image (V.polarized j j (V.covers j)).basis (V.polarized i j hi).basis
    (V.compatibility i j j hi (V.covers j))
  refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero e.reverse.det_left_ne_zero hs'.1, fun p => ?_⟩
  rw [show step V.label (e.v * F (γ s)) p = e.v.mulVec '' step V.label (F (γ s)) p from columnSpace_mul ..,
    hs'.2 p, ← hstep, image_image]
  simp only [Matrix.mulVec_mulVec, hm]
  exact (columnSpace_mul ..).symm

end ZilberPink.Coordinates.Variation

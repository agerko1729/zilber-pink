import ZilberPink.ABSBranches

/-!
# A sufficient criterion using fixed tensors and uniform bounds

The filtration in a common lattice has an analytic frame after
untwisting. A fixed set of vectors is left invariant pointwise
by every twist. Balanced integral copies on nearby fibers must
lie in that set, with uniformly bounded coordinates.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Tensor
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r m k : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (i : X) (v : Word r m k → ℂ)

/-- Bounds are required only for this orbit, in one common lattice.
There is no regularity or boundedness requirement on the twists. -/
def InvariantTensorFrameAt (b : Vec n) : Prop :=
  ∃ (Q : Matrix (Fin r) (Fin r) ℚ) (F : Vec n → Mat r) (W : Set (Word r m k → ℂ)) (C : ℝ),
    (∀ s t, AnalyticAt ℂ (fun z => F z s t) b) ∧
    ∀ᶠ z in 𝓝 b, ∀ (x : X) (a : ℂ), a ≠ 0 → z = a • M.rep x →
      (F z).det ≠ 0 ∧ ∃ T : Mat r, T.det ≠ 0 ∧
        ∃ e ∈ integralFlagTransports V.label (V.Q x) Q (V.H x x) (T * F z),
          (∀ u ∈ W, (rho m k T).mulVec u = u) ∧
          (∀ u ∈ copies (V.Q i) Q v, Balanced V.weight V.label (e.l * V.H x x) u →
            u ∈ W ∧ ‖u‖ ≤ C)

variable {V i v} {b : Vec n}

theorem InvariantTensorFrameAt.branches (h : V.InvariantTensorFrameAt i v b) (hv : IntegralVec v) :
    V.TensorBranchesAt i v b := by
  classical
  obtain ⟨Q,F,W,C,ha,h⟩ := h
  let J := {u ∈ copies (V.Q i) Q v | u ∈ W ∧ ‖u‖ ≤ C}
  have hj : J.Finite := (MetricCompact.finite_integral_norm_le (I := Word r m k) C).subset
    fun _ hu => ⟨integral_of_copy hv hu.1,hu.2.2⟩
  let g := fun (u : Word r m k → ℂ) (_ : Vec n) => u
  refine ⟨F,hj.toFinset.image g,ha,?_,?_⟩
  · intro p hp s
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    exact analyticAt_const
  filter_upwards [h] with z hz x a ha he
  obtain ⟨hd,T,ht,e,⟨hi,hQ,hstep⟩,hfix,hbd⟩ := hz x a ha he
  have hh (u) (hu : u ∈ W) : (rho m k (e.v * T)).mulVec (g u z) = (rho m k e.v).mulVec u := by
    rw [rho_mul,← Matrix.mulVec_mulVec,show g u z = u from rfl,hfix u hu]
  refine ⟨hd,e.v * T,by rw [Matrix.det_mul]; exact mul_ne_zero e.reverse.det_left_ne_zero ht,?_,?_,?_⟩
  · intro p
    rw [mul_assoc]
    exact (columnSpace_mul ..).trans (e.reverse_image (hstep p))
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    have hu' := hj.mem_toFinset.mp hu
    refine ⟨(rho m k e.v).mulVec u,copy_trans hu'.1 ⟨e,hi,hQ,rfl⟩,1,one_ne_zero,?_⟩
    rw [one_smul,hh u hu'.2.1]
  intro u hu hb
  let t := (rho m k e.l).mulVec u
  have hr : u = (rho m k e.v).mulVec t := by
    rw [show t = (rho m k e.l).mulVec u from rfl,Matrix.mulVec_mulVec,← rho_mul,e.vl,rho_one,Matrix.one_mulVec]
  have hc : t ∈ copies (V.Q i) Q v := copy_trans hu (copy_symm ⟨e,hi,hQ,hr⟩)
  have hB := (V.polarized x x (V.covers x)).basis
  have hD : (e.l * V.H x x).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero hB
  have ht' := hbd t hc (hb.change e hB hD (fun _ => (columnSpace_mul ..).symm))
  refine ⟨g t,Finset.mem_image_of_mem _ (hj.mem_toFinset.mpr ⟨hc,ht'⟩),1,one_ne_zero,?_⟩
  rw [one_smul,hh t ht'.1]
  exact hr

end ZilberPink.Coordinates.Variation

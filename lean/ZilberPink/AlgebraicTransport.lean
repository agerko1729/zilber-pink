import ZilberPink.BoundedClasses
import ZilberPink.TensorOrbit
import ZilberPink.TwistBalanced
import ZilberPink.TwistVariation

/-!
# Reduction to bounded classes of weight zero

In the variation constructed on even-weight tensors, select the
classes coming from a single integral isometry orbit. Only changes
from the *original* lattice are used in selecting classes. The
selection survives a change of marking of the tensor variation.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor Twist

variable {X : Type} [TopologicalSpace X] {n r m k : ℕ} {M : ProjectiveModel X n}
variable (V : Variation M r) {i j x : X} {v u : Word r m k → ℂ}

/-- The bilinear self-pairing in the twisted variation is constant
on projections of copies, whether or not they are Hodge classes. -/
private theorem copy_pairing (hu : u ∈ copies (V.Q i) (V.Q j) v) :
    pairing (liftRep m k V.weight (V.Q j)) (proj m k V.weight u) (proj m k V.weight u) =
      pairing (liftRep m k V.weight (V.Q i)) (proj m k V.weight v) (proj m k V.weight v) := by
  obtain ⟨e, _, he, rfl⟩ := hu
  rw [← rep_isometry m k V.weight he, rep_mulVec, Matrix.mulVec_mulVec,
    ← rho_mul, e.lv, rho_one, Matrix.one_mulVec]

private theorem copy_supported (hv : Supported V.weight v) (hu : u ∈ copies (V.Q i) (V.Q j) v) :
    Supported V.weight u := by
  obtain ⟨e, _, _, rfl⟩ := hu
  exact supported_mulVec e.v hv

private theorem transition_copy {l : X} (hj : x ∈ V.patch j) (hl : x ∈ V.patch l)
    (hu : u ∈ copies (V.Q i) (V.Q j) v) :
    (rho m k ((V.change l j x).map (Int.castRingHom ℂ))).mulVec u ∈
      copies (V.Q i) (V.Q l) v := by
  obtain ⟨e, he, hp, rfl⟩ := hu
  let f := V.transition hj hl
  refine ⟨e.comp f, RationalChange.integral_comp he (V.transition_integral hj hl), ?_, ?_⟩
  · intro a b
    change pairing (V.Q i) ((e.l * f.l).mulVec a) ((e.l * f.l).mulVec b) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hp]
    exact V.isometry j l x hj hl a b
  · change (rho m k f.v).mulVec ((rho m k e.v).mulVec v) = (rho m k (f.v * e.v)).mulVec v
    rw [rho_mul, Matrix.mulVec_mulVec]

/-- Select the projected orbit in the space of marked bounded classes. -/
def selected (K : ℕ) (i : X) (v : Word r m k → ℂ) :
    Set ((V.tensorVariation m k).BoundedClass K) :=
  {p | ∃ u ∈ copies (V.Q i) (V.Q p.chart) v, proj m k V.weight u = p.v}

/-- Orbit selection is preserved by each step in the tensor variation. -/
theorem step_selected {K : ℕ} (p q : (V.tensorVariation m k).BoundedClass K)
    (h : (V.tensorVariation m k).ClassStep K p q) (hp : p ∈ V.selected K i v) :
    q ∈ V.selected K i v := by
  obtain ⟨u, hu, he⟩ := hp
  rcases h with ⟨hj, hv⟩ | ⟨hx, hv⟩
  · exact ⟨u, hj ▸ hu, he.trans hv⟩
  · have hq : p.x ∈ V.patch q.chart := hx.symm ▸ q.mem
    refine ⟨_, transition_copy V p.mem hq hu, ?_⟩
    rw [← rep_mulVec, he, ← map_liftRep]
    exact hv

/-- The space of marked classes has exactly the desired image after
orbit selection. The bound is uniform over all markings. -/
theorem orbitLocus_eq_image {K : ℕ} (hv : IntegralVec v) (hs : Supported V.weight v)
    (hK : (pairing (liftRep m k V.weight (V.Q i)) (proj m k V.weight v)
      (proj m k V.weight v)).re ≤ (K : ℝ)) :
    V.orbitLocus i v = BoundedClass.x '' V.selected K i v := by
  ext y
  constructor
  · rintro ⟨j, hj, u, hu, hb⟩
    have hP := (balanced_iff_piece (V.polarized j y hj).basis (copy_supported V hs hu)).mp hb
    let p : (V.tensorVariation m k).BoundedClass K :=
      { x := y
        chart := j
        mem := hj
        v := proj m k V.weight u
        integral := fun t => integral_of_copy hv hu (idx r m k V.weight t)
        hodge := hP
        bound := (le_of_eq (congrArg Complex.re (copy_pairing V hu))).trans hK }
    exact ⟨p, ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨u, hu, he⟩, rfl⟩
    refine ⟨p.chart, p.mem, u, hu, ?_⟩
    apply (balanced_iff_piece (V.polarized _ _ p.mem).basis (copy_supported V hs hu)).mpr
    rw [he]
    exact p.hodge

theorem closedTensorOrbits_of_boundedComponents
    (h : ∀ m k : ℕ, (V.tensorVariation m k).HasBoundedComponents) : V.ClosedTensorOrbits := by
  intro i x hx m k v hv _ hb
  obtain ⟨K, hK⟩ := exists_nat_ge
    (pairing (liftRep m k V.weight (V.Q i)) (proj m k V.weight v) (proj m k V.weight v)).re
  rw [V.orbitLocus_eq_image hv (supported_of_balanced (V.polarized i x hx).basis hb) hK]
  exact (h m k).isClosed_image _ (step_selected V)

/-- For this deduction only weight-zero variations on the *same*
base are needed. The assertion on bounded classes is an input. -/
theorem closedTransported_of_weight_zero
    (h : ∀ s : ℕ, ∀ W : Variation M s, W.weight = 0 → W.HasBoundedComponents) :
    V.ClosedTransported :=
  V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_boundedComponents
    (fun m k => h _ (V.tensorVariation m k) rfl))

end ZilberPink.Coordinates.Variation

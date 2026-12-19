import ZilberPink.JointDominanceOrbits
import ZilberPink.TensorMarkedDescent

/-!
# Commutators of different monodromy closures

A commutator inclusion for two rational matrix subgroups
extends in both variables to their algebraic closures.
-/

namespace ZilberPink.Coordinates

open Set MatrixWords Filter
open scoped Topology

variable {r : ℕ} {Γ K Δ : Subgroup (RationalChange r)} {G H : Set (Mat r)}

theorem RationalGroup.lieSpace_inter (hG : RationalGroup G) (hH : RationalGroup H) :
    lieSpace (hG.inter hH) = lieSpace hG ⊓ lieSpace hH := by
  let L := hG.inter hH
  refine le_antisymm (le_inf (lieSpace_mono _ _ inter_subset_left) (lieSpace_mono _ _ inter_subset_right)) ?_
  intro X hx
  have h := L.real_deriv_mem_lie (expFlow_zero X)
    (Eventually.of_forall fun t => ⟨hG.expFlow_mem hx.1 t,hH.expFlow_mem hx.2 t⟩) (expFlow_analytic X)
  have he : (fun i j => deriv (fun u => expFlow X u i j) 0) = X :=
    Matrix.ext fun i j => (expFlow_deriv X i j).deriv
  rwa [he] at h

private theorem regular_product {F G : Mat r → Mat r}
    (hF : ∀ i j, FrameRegular (fun T => F T i j))
    (hG : ∀ i j, FrameRegular (fun T => G T i j)) (i j : Fin r) :
    FrameRegular (fun T => (F T * G T) i j) :=
  FrameRegular.sum Finset.univ fun k => (hF i k).mul (hG k j)

private theorem extend_commutator {F : Mat r → Mat r}
    (hr : ∀ i j, FrameRegular (fun T => F T i j))
    (hd : ∀ T, T.det ≠ 0 → (F T).det ≠ 0)
    (h : ∀ e ∈ Γ, F e.l ∈ matrixClosure Δ) :
    MapsTo F (matrixClosure Γ) (matrixClosure Δ) := by
  refine (rational_matrixClosure Δ).mapsTo_frameClosure hr ?_ (fun T hT => hd T hT.1) ?_
  · rintro _ ⟨e, _, rfl⟩
    exact e.det_left_ne_zero
  rintro _ ⟨e, he, rfl⟩
  exact h e he

theorem mixed_commutator_mem_matrixClosure
    (h : ∀ e ∈ Γ, ∀ f ∈ K, e * f * e⁻¹ * f⁻¹ ∈ Δ)
    {A B : Mat r} (ha : A ∈ matrixClosure Γ) (hb : B ∈ matrixClosure K) :
    A * B * A⁻¹ * B⁻¹ ∈ matrixClosure Δ := by
  have hc (T : Mat r) : ∀ i j, FrameRegular (fun _ : Mat r => T i j) :=
    fun i j => FrameRegular.const (T i j)
  have he : ∀ i j, FrameRegular (fun T : Mat r => T i j) := FrameRegular.entry
  have hi : ∀ i j, FrameRegular (fun T : Mat r => T⁻¹ i j) := FrameRegular.inv_entry
  have hd (X Y : Mat r) (hx : X.det ≠ 0) (hy : Y.det ≠ 0) : (X * Y * X⁻¹ * Y⁻¹).det ≠ 0 := by
    rw [Matrix.det_mul, det_conjugate hx, ← Matrix.det_mul, Y.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hy)]
    simp
  refine extend_commutator (F := fun T => T * B * T⁻¹ * B⁻¹)
    (regular_product (regular_product (regular_product he (hc B)) hi) (hc B⁻¹))
    (fun T ht => hd T B ht hb.1) ?_ ha
  intro e he'
  refine extend_commutator (F := fun T => e.l * T * e.l⁻¹ * T⁻¹)
    (regular_product (regular_product (regular_product (hc e.l) he) (hc e.l⁻¹)) hi)
    (fun T ht => hd e.l T e.det_left_ne_zero ht) ?_ hb
  intro f hf
  simpa only [RationalChange.mul_l, RationalChange.inv_l, Matrix.inv_eq_right_inv e.lv,Matrix.inv_eq_right_inv f.lv] using
    mem_matrixClosure Δ (h e he' f hf)

theorem mixed_bracket_mem_matrixClosure (h : ∀ e ∈ Γ, ∀ f ∈ K, e * f * e⁻¹ * f⁻¹ ∈ Δ)
    {X Y : Mat r} (hx : X ∈ lieSpace (rational_matrixClosure Γ) ⊓ lieSpace (rational_matrixClosure K))
    (hy : Y ∈ lieSpace (rational_matrixClosure Γ) ⊓ lieSpace (rational_matrixClosure K)) :
    X*Y-Y*X ∈ lieSpace (rational_matrixClosure Δ) := by
  let hG := (rational_matrixClosure Γ).inter (rational_matrixClosure K)
  have hf := hG.derivedSpan_le_of_commutator (rational_matrixClosure Δ)
    (fun _ h₁ _ h₂ => mixed_commutator_mem_matrixClosure h h₁.1 h₂.2)
  rw [← RationalGroup.lieSpace_inter] at hx hy
  exact hf (bracket_mem_derivedSpan hx hy)

end ZilberPink.Coordinates

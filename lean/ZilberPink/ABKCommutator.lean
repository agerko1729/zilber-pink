import ZilberPink.MONormalizer
import ZilberPink.ChosenQuotient

/-!
# Algebraic closure and group commutators

Regularity in each matrix extends a commutator inclusion from a
rational subgroup to its full complex algebraic closure.
-/

namespace ZilberPink.Coordinates

open Set MatrixWords

variable {r : ℕ} {Γ Δ : Subgroup (RationalChange r)}

private theorem regular_product {F G : Mat r → Mat r}
    (hF : ∀ i j, FrameRegular (fun T => F T i j))
    (hG : ∀ i j, FrameRegular (fun T => G T i j)) (i j : Fin r) :
    FrameRegular (fun T => (F T * G T) i j) :=
  FrameRegular.sum Finset.univ fun k => (hF i k).mul (hG k j)

private theorem inv_left (e : RationalChange r) : e.l⁻¹ = e.v := by
  conv_rhs => rw [← one_mul e.v, ← e.l.nonsing_inv_mul (isUnit_iff_ne_zero.mpr e.det_left_ne_zero),
    mul_assoc, e.lv, mul_one]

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

theorem commutator_mem_matrixClosure
    (h : ∀ e ∈ Γ, ∀ f ∈ Γ, e * f * e⁻¹ * f⁻¹ ∈ Δ)
    {A B : Mat r} (ha : A ∈ matrixClosure Γ) (hb : B ∈ matrixClosure Γ) :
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
  simpa only [RationalChange.mul_l, RationalChange.inv_l, inv_left] using
    mem_matrixClosure Δ (h e he' f hf)

end ZilberPink.Coordinates

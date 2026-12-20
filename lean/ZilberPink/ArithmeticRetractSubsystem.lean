import ZilberPink.ArithmeticRetractBetti
import ZilberPink.ArithmeticRetractDescent
import ZilberPink.FlatFormVariation

/-!
# Unfiltered arithmetic descent to a subsystem

The adjoint of the inclusion for the two polarizations is
flat and splits the inclusion in complex coordinates.
-/

namespace ZilberPink.Fuchsian.Retract

open Matrix Coordinates AffineLine FlatForm
noncomputable section

variable {r s : ℕ} {P : Finset ℂ} {B : ℂ → Mat r}
    {V : Variation (model P) r} {W : Variation (model P) s}
    {T : Space P → Rect r s} {S : Space P → Rect s r}

theorem of_flat (C : Realization V B) (hl : LogarithmicEnds P B) (hb : Equivariant P B)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ht : Flat W V T) (hs : Flat V W S)
    (hi : ∀ x, S x * T x = 1) : ArithmeticConnection W := by
  obtain ⟨A,E,_,ha,_⟩ := W.exists_regular_realization
  exact of_logarithmic E ha hl hb hp (gauge_horizontal E C T ht) (gauge_horizontal C E S hs)
    (gauge_retract E C T S hi)

def adjoint (V : Variation (model P) r) (W : Variation (model P) s) (T : Space P → Rect r s) (x : Space P) :=
  (Q W x)⁻¹ * (T x).transpose * Q V x

private theorem form_unit (V : Variation (model P) r) (x : Space P) : IsUnit (Q V x).det :=
  (V.polarized _ _ (V.covers x)).form_unit

private theorem adjoint_mul (x : Space P) : Q W x * adjoint V W T x = (T x).transpose * Q V x := by
  simp only [adjoint,Matrix.mul_assoc,mul_nonsing_inv_cancel_left _ _ (form_unit W x)]

theorem Flat.adjoint (h : Flat W V T) : Flat V W (Retract.adjoint V W T) := by
  intro x
  refine (h x).mono fun y ⟨hw,hv,he⟩ => ⟨hv,hw,?_⟩
  let A := (V.transition (V.covers y) hv).l
  let B := (W.transition (W.covers y) hw).l
  have hA : A.transpose * Q V y * A = Q V x :=
    (pairing_isometry_iff _ _ _).mp (V.isometry y x y (V.covers y) hv)
  have hB : B.transpose * Q W y * B = Q W x :=
    (pairing_isometry_iff _ _ _).mp (W.isometry y x y (W.covers y) hw)
  have hk : B.transpose * (T y).transpose = (T x).transpose * A.transpose :=
    (transpose_mul _ _).symm.trans ((congrArg transpose he).trans (transpose_mul _ _))
  let Z := B.transpose * Q W y
  have hZ : IsUnit Z.det := by
    rw [show Z = _ from rfl,det_mul,det_transpose]
    exact (isUnit_iff_ne_zero.mpr (W.transition (W.covers y) hw).det_left_ne_zero).mul (form_unit W y)
  have hh : Z * (Retract.adjoint V W T y * A) = Z * (B * Retract.adjoint V W T x) := by
    unfold Z
    simp only [← Matrix.mul_assoc,hB,adjoint_mul]
    rw [Matrix.mul_assoc B.transpose (Q W y),adjoint_mul,← Matrix.mul_assoc B.transpose,hk,
      Matrix.mul_assoc (T x).transpose,Matrix.mul_assoc (T x).transpose,hA]
  simpa only [nonsing_inv_mul_cancel_left _ _ hZ] using congrArg (fun X : Rect s r => Z⁻¹ * X) hh

variable {E : IntegralEmbedding r s} (D : V.Subsystem E)

theorem inclusion : Flat D.variation V (fun _ => E.A) := fun x =>
  (V.openPatch _ _ (V.covers x)).mono fun y hy => ⟨hy,hy,D.intertwine_change (V.covers y) hy⟩

theorem projection (x : Space P) : adjoint V D.variation (fun _ => E.A) x * E.A = 1 := by
  have h : E.A.transpose * Q V x * E.A = Q D.variation x := (E.form_map _).symm
  rw [adjoint,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc E.A.transpose,h,
    nonsing_inv_mul _ (form_unit D.variation x)]

theorem of_subsystem (C : Realization V B) (hl : LogarithmicEnds P B) (hb : Equivariant P B)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) : ArithmeticConnection D.variation :=
  of_flat C hl hb hp (inclusion D) (inclusion D).adjoint (projection D)

end
end ZilberPink.Fuchsian.Retract

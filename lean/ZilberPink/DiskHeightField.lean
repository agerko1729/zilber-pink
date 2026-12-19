import ZilberPink.DiskHeightForms

/-!
# Joint heights in a lifted distribution
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

open MeasureTheory Filter FunctionField
variable [CommRing R] {n : ℕ} {L : Type} [Field L] [Algebra (K n) L]
    {P : Distribution n} (A : System P L) (φ : R →+* L)

def archPart (t : Form R) (z : Vec n) := ∑ i, t.value (fun x => ‖A.σ z i (φ x)‖)
def finitePart (t : Form R) (v : Option (ZPoly n)) := ∑ i, t.value (fun x => (A.val v).value i (φ x))

def height (t : Form R) : ℝ :=
  ((∫ z, archPart A φ t z ∂P.μ) + P.infinity * finitePart A φ t none +
    ∑ᶠ p : ZPoly n, P.weight p * finitePart A φ t (some p)) / Module.finrank (K n) L

variable [FiniteDimensional (K n) L]

theorem arch_integrable (t : Form R) : Integrable (archPart A φ t) P.μ := by
  apply integrable_finsetSum
  intro i _
  induction t with
  | atom x =>
    simp only [Form.value,← Real.posLog_eq_log_max_one (norm_nonneg _),Real.posLog_def]
    exact (integrable_const 0).sup (A.log_integrable i (φ x))
  | join _ _ h₁ h₂ => exact h₁.sup h₂
  | tensor _ _ h₁ h₂ => exact h₁.add h₂

theorem finite_support (t : Form R) : ∀ᶠ p : ZPoly n in cofinite, finitePart A φ t (some p) = 0 := by
  have h : ∀ᶠ p : ZPoly n in cofinite, ∀ i, t.value (fun x => (A.val (some p)).value i (φ x)) = 0 := by
    induction t with
    | atom x =>
      filter_upwards [eventually_integral A.val (φ x)] with p hp i
      simp only [Form.value,max_eq_left (hp i),Real.log_one]
    | join _ _ h₁ h₂ =>
      filter_upwards [h₁,h₂] with p hp hp' i
      simp only [Form.value,hp i,hp' i,max_self]
    | tensor _ _ h₁ h₂ =>
      filter_upwards [h₁,h₂] with p hp hp' i
      simp only [Form.value,hp i,hp' i,add_zero]
  exact h.mono fun p hp => Finset.sum_eq_zero fun i _ => hp i

theorem height_coordinate {x : R} {i : Fin n} (h : φ x = algebraMap (K n) L (coordinate i)) :
    height A φ (.atom x) ≤ P.cost := by
  let d := Module.finrank (K n) L
  have hc : (0:ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have ha := coordinate_height P
  have he : (∫ z, archPart A φ (.atom x) z ∂P.μ) ≤ (d:ℝ)*(∫ z, archHeight z ∂P.μ) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (arch_integrable A φ _) (ha.1.const_mul _) ?_
    filter_upwards [A.lists,coordinate_eq P] with z hz hz'
    have hx j : A.σ z j (φ x) = z i := by simp only [h,(hz.1 j).2.2.2.2,hz']
    unfold archPart
    simp only [Form.value,hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (max_le_max_left _ (norm_le_pi_norm _ _))) hc.le
  have hv (v : Option (ZPoly n)) :
      finitePart A φ (.atom x) v = (d:ℝ)* max 0 (Real.log (atPlace v (coordinate i))) := by
    unfold finitePart
    simp only [Form.value,h,Lift.restricts,← Real.posLog_eq_log_max_one ((atPlace v).nonneg _),Real.posLog_def,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  have hv' p : finitePart A φ (.atom x) (some p) = 0 := by rw [hv,max_eq_left (coordinate_finite i p),mul_zero]
  unfold height
  simp only [hv',mul_zero,finsum_zero,add_zero]
  rw [hv,coordinate_infinity,max_eq_right zero_le_one,mul_one]
  apply (div_le_iff₀ hc).mpr
  linarith only [he,mul_le_mul_of_nonneg_left ha.2 hc.le]

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments

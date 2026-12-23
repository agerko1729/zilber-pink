import ZilberPink.ComparisonLatticeSum
import ZilberPink.BKUFieldProjector
import ZilberPink.DriftLieProjection
import ZilberPink.RationalAdvanceMax

/-!
# Transport and the denominator of a Lie projector
-/

/-!
## Clearing both directions of a rational change of basis

If an integer clears both matrices, its square clears the induced
change of endomorphism coordinates.
-/

namespace ZilberPink.Coordinates.RationalChange
open FixedSpan HodgeSum EndHodge
noncomputable section
variable {r s b c : ℕ} {e f : RationalChange r}

def Cleared (e : RationalChange r) (b : ℕ) : Prop :=
  Integral ((b : ℂ) • e.l) ∧ Integral ((b : ℂ) • e.v)

theorem Cleared.of_integral (h : e.integral) : e.Cleared 1 := by
  simpa only [Cleared, Nat.cast_one, one_smul] using (show Integral e.l ∧ Integral e.v from h)

theorem Cleared.inv (h : e.Cleared b) : e⁻¹.Cleared b := ⟨h.2, h.1⟩

private theorem raises {A : Mat r} (h : Integral ((b : ℂ) • A)) (hd : b ∣ c) :
    Integral ((c : ℂ) • A) := by
  obtain ⟨k, rfl⟩ := hd
  intro i j
  obtain ⟨t, ht⟩ := h i j
  refine ⟨k * t, ?_⟩
  simp only [Int.cast_mul, Int.cast_natCast, ht, Nat.cast_mul, Matrix.smul_apply, smul_eq_mul]
  ring

theorem Cleared.dvd (h : e.Cleared b) (hd : b ∣ c) : e.Cleared c :=
  ⟨raises h.1 hd, raises h.2 hd⟩

private theorem exists_natClear {A : Mat r} (h : ∀ i j, ∃ t : ℚ, (t : ℂ) = A i j) :
    ∃ b : ℕ, 0 < b ∧ Integral ((b : ℂ) • A) := by
  choose q hq using h
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun z : Fin r × Fin r => q z.1 z.2)
  let n : ℤ := d
  refine ⟨n.natAbs, Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero d.property), fun i j => ?_⟩
  obtain ⟨k, hk⟩ := hd (i, j)
  have he : (k : ℚ) = n * q i j := by simpa [zsmul_eq_mul, n] using hk
  change ∃ t : ℤ, (t : ℂ) = (n.natAbs : ℂ) * A i j
  rw [← hq]
  rcases le_total 0 n with hn | hn
  · refine ⟨k, ?_⟩
    rw [← Int.natAbs_of_nonneg hn, Int.cast_natCast] at he
    exact_mod_cast he
  refine ⟨-k, ?_⟩
  have hf : ((-k : ℤ) : ℚ) = (-n : ℤ) * q i j := by rw [Int.cast_neg, Int.cast_neg, neg_mul, he]
  rw [← Int.natAbs_of_nonneg (neg_nonneg.mpr hn), Int.natAbs_neg, Int.cast_natCast] at hf
  exact_mod_cast hf

theorem exists_cleared (e : RationalChange r) : ∃ b : ℕ, 0 < b ∧ e.Cleared b := by
  obtain ⟨a, ha, h⟩ := exists_natClear e.l_rat
  obtain ⟨b, hb, g⟩ := exists_natClear e.v_rat
  exact ⟨a*b, mul_pos ha hb, raises h (dvd_mul_right a b), raises g (dvd_mul_left b a)⟩

theorem integral_scaled_mul {A B : Mat r} {u v : ℂ}
    (h : Integral (u • A)) (g : Integral (v • B)) : Integral ((u*v) • (A*B)) := by
  rw [mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
  choose a ha using h
  choose b hb using g
  intro i j
  exact ⟨∑ k, a i k * b k j, by simp only [Int.cast_sum, Int.cast_mul, ha, hb, Matrix.mul_apply]⟩

theorem Cleared.mul (h : e.Cleared b) (g : f.Cleared c) : (e*f).Cleared (b*c) := by
  change Integral (((b*c : ℕ) : ℂ) • (e.l*f.l)) ∧ Integral (((b*c : ℕ) : ℂ) • (f.v*e.v))
  rw [Nat.cast_mul]
  exact ⟨integral_scaled_mul h.1 g.1, by rw [mul_comm (b : ℂ)]; exact integral_scaled_mul g.2 h.2⟩

private theorem scaled_end (h : e.Cleared b) : Integral (((b^2 : ℕ) : ℂ) • action e.l) := by
  intro i j
  obtain ⟨x, y, rfl⟩ := exists_index i
  obtain ⟨m, n, rfl⟩ := exists_index j
  obtain ⟨u, hu⟩ := h.1 x m
  obtain ⟨v, hv⟩ := h.2 n y
  refine ⟨u*v, ?_⟩
  rw [Int.cast_mul, hu, hv]
  simp only [Nat.cast_pow, Matrix.smul_apply, smul_eq_mul, action_index, Matrix.inv_eq_right_inv e.lv]
  ring

theorem Cleared.endChange (h : e.Cleared b) : e.endChange.Cleared (b^2) :=
  ⟨scaled_end h, scaled_end h.inv⟩

end
end ZilberPink.Coordinates.RationalChange

/-!
## Comparing full Lie projectors under rational Hodge isomorphisms

Orthogonality for the trace pairing suffices. The polarizations
need not be similar under the intertwiner.
-/

namespace ZilberPink.Coordinates
open Matrix EndHodge GradingProjector
noncomputable section
namespace RationalChange
variable {r : ℕ} {w u : ℤ} {a b : Fin r → ℤ} {Q S : Matrix (Fin r) (Fin r) ℚ} {A B : Mat r}
    {e : RationalChange r}

private theorem trace_act (e : RationalChange r) (X Y : Mat r) :
    (e.act X * Y).trace = (X * e⁻¹.act Y).trace := by
  change (e.l * X * e.v * Y).trace = (X * (e.v * Y * e.l)).trace
  rw [mul_assoc e.l X, mul_assoc e.l, trace_mul_comm e.l]
  simp only [mul_assoc]

private theorem end_pack (e : RationalChange r) (X : Mat r) :
    e.endChange.l.mulVec (pack X) = pack (e.act X) := by
  apply (unpackEquiv r).injective
  change unpack ((action e.l).mulVec (pack X)) = unpack (pack (e.l*X*e.v))
  rw [action, unpack_mulVec, unpack_pack, unpack_pack, Matrix.inv_eq_right_inv e.lv]

theorem TorusMatch.projector (h : e.TorusMatch w a A u b B) (hw : w = u)
    (ha : Polarized w a Q A) (hb : Polarized u b S B)
    (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a A ha.basis))))
    (T : Projector (form S) (subspace (lieSpace (rational_pointGroup u b B hb.basis)))) :
    T.val = e.endChange.act P.val := by
  have ht (X : Mat r) : projectLie hb T (e.act X) = e.act (projectLie ha P X) := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro Y
    have hy : e⁻¹.act (projectLie hb T Y) ∈ lieSpace (rational_pointGroup w a A ha.basis) := by
      rw [← h.inv.map_lie hw.symm hb.basis ha.basis]
      exact ⟨_, projectLie_mem hb T Y, rfl⟩
    have hx : e.act (projectLie ha P X) ∈ lieSpace (rational_pointGroup u b B hb.basis) := by
      rw [← h.map_lie hw ha.basis hb.basis]
      exact ⟨_, projectLie_mem ha P X, rfl⟩
    rw [projectLie_selfAdjoint, trace_act, ← projectLie_trace ha P X hy, ← trace_act,
      ← projectLie_selfAdjoint, projectLie_fixes hb T hx]
  have he : T.val * e.endChange.l = e.endChange.l * P.val := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    let X := unpack v
    rw [show v = pack X from (pack_unpack _).symm, ← mulVec_mulVec, ← mulVec_mulVec, end_pack]
    rw [show P.val.mulVec (pack X) = pack (projectLie ha P X) from (pack_unpack _).symm, end_pack, ← ht]
    exact (pack_unpack _).symm
  rw [act, ← he, mul_assoc, e.endChange.lv, mul_one]

end RationalChange

namespace RationalAdvance
variable {A B : ModelObj} {r b : ℕ} (V : Variation A.M r) (W : Variation B.M r)
    {Y : Subvariety A.X} {Z : Subvariety B.X} {x : A.X} {y : B.X} {e : RationalChange r}

/-- A two-way denominator for the change of basis costs its fourth
power on a projector acting on endomorphisms. -/
theorem denominator_of_match (hx : x ∈ (Y : Set A.X)) (hg : V.dimPointLie x = V.data.g Y)
    (hy : y ∈ (Z : Set B.X)) (hk : W.dimPointLie y = W.data.g Z)
    (h : e.TorusMatch V.weight V.label (V.H x x) W.weight W.label (W.H y y))
    (hw : V.weight = W.weight) (hc : e.Cleared b) (hb : 0 < b) :
    lieDenominator W Z ≤ b^4 * lieDenominator V Y := by
  let P := V.gradingProjector x
  let T := W.gradingProjector y
  have he := h.projector hw (V.polarized x x (V.covers x)) (W.polarized y y (W.covers y)) P T
  obtain ⟨d, hd, hi, hn⟩ := (least_at_max V hx hg P).1
  apply (least_at_max W hy hk T).2
  refine ⟨(b : ℤ)^4*d, mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hb.ne')) hd, ?_, ?_⟩
  · change FixedSpan.Integral (_ • T.val)
    rw [he, RationalChange.act]
    have hh := RationalChange.integral_scaled_mul
      (RationalChange.integral_scaled_mul hc.endChange.1 hi) hc.endChange.2
    rw [show (((b : ℤ)^4*d : ℤ) : ℂ) = ((b^2 : ℕ) : ℂ)*(d : ℂ)*((b^2 : ℕ) : ℂ) by push_cast; ring]
    exact hh
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, hn]

end RationalAdvance
end
end ZilberPink.Coordinates

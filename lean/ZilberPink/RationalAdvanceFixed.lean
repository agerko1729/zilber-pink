import ZilberPink.RationalAdvanceColumn
import ZilberPink.RationalAdvanceMark

/-!
# The subpower test in the prescribed marking

There is no change of marking. The metric bound is tested at a
possibly smaller point group, in the same marking as the projectors.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter GradingProjector
open scoped Topology
noncomputable section

open EndHodge Tensor
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {D : ℕ → Mat r} (hD : ∀ i, Polarized w a Q (D i))
    (P : ∀ i, Projector (form Q) (subspace (lieSpace (rational_pointGroup w a _ (hD i).basis))))
    {l : Filter ℕ} {u : ℕ → ℕ}

theorem fixed_marking_iff (hu : Tendsto u l atTop) {U : ℕ → ℕ} (hU : Subpower l U u)
    (hs : ∀ᶠ i in l, 1 ≤ U i ∧ ∃ B : Mat r, Polarized w a Q B ∧
      grade w a B ∈ lieSpace (rational_pointGroup w a _ (hD i).basis) ∧
      ∀ j, (weilForm 0 (label (label a)) (form (form Q)) (action (action B)) j j).re ≤ U i) :
    (∃ H : ℕ → ℕ, Subpower l H u ∧ ∀ᶠ i in l, ∃ d : ℤ, d ≠ 0 ∧
      FixedSpan.Integral ((d:ℂ) • (P i).val) ∧ d.natAbs ≤ H i) ↔
      ∀ m k, Subpower l (fun i => basisHeight w a (D i) m k) u := by
  constructor
  · rintro ⟨H,hH,hh⟩
    obtain ⟨C,hC⟩ := column_bound w a Q
    let t := fun i => C*U i*H i
    have ht : Subpower l t u := ((subpower_const hu C).mul hU).mul hH
    apply subpower_basisHeight_of_lie_span hD hu ht
    filter_upwards [hs,hh] with i hi hh
    obtain ⟨hv,B,hB,hg,hb⟩ := hi
    obtain ⟨d,hd,he,hn⟩ := hh
    let hG := rational_pointGroup w a _ (hD i).basis
    obtain ⟨T,hT,hm⟩ := hC B (U i) hB hv hb _ (P i)
      (GradingLie.rational_lie hG) (GradingLie.closed_lie hG) hg d hd he
    exact ⟨_,T,hT,fun i j k => (hm i j k).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hn))⟩
  intro hb
  have ht := (subpower_pointBasisHeight_iff_forall hD hu).mpr hb
  obtain ⟨C,N,h⟩ := denominator_of_hodge_height w a Q
  exact ⟨_,(subpower_const hu C).mul (((subpower_const hu 1).add hu ht).pow N),
    .of_forall fun i => h (D i) (hD i) (P i)⟩


end
end ZilberPink.Coordinates.RationalAdvance

import ZilberPink.GradingProjectorAction
import ZilberPink.GradingProjectorTensor
import ZilberPink.ABNTensor

/-!
# Generators from one Hodge projector

The columns of the cleared projector give integral spanning matrices.
Their entries are controlled by its denominator and diagonal values of
the Weil metric on the second endomorphism variation.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter GradingProjector
open scoped Topology
noncomputable section

open Module EndHodge

variable {r : ℕ} {R : Submodule ℂ (Mat r)} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem scaled_range {n : ℕ} {q : Matrix (Fin n) (Fin n) ℚ}
    {U : Submodule ℂ (Vec n)} (P : Projector q U) {c : ℂ} (hc : c ≠ 0) :
    (c • P.val).mulVecLin.range = U := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    change (c • P.val).mulVec v ∈ U
    rw [smul_mulVec]
    exact U.smul_mem _ (P.lands v)
  intro v hv
  refine ⟨c⁻¹ • v,?_⟩
  change (c • P.val).mulVec (c⁻¹ • v) = v
  rw [smul_mulVec,mulVec_smul,P.fixes v hv,smul_smul,mul_inv_cancel₀ hc,one_smul]

theorem span_of_cleared_columns (P : Projector (form Q) (subspace R))
    {d : ℤ} (hd : d ≠ 0) (hi : FixedSpan.Integral ((d:ℂ) • P.val))
    {H : ℕ} (hh : ∀ i j, ‖((d:ℂ) • P.val) i j‖ ≤ H) :
    ∃ T : Fin (r*r) → Matrix (Fin r) (Fin r) ℤ,
      Submodule.span ℂ (range (fun i => (T i).map (Int.castRingHom ℂ))) = R ∧
      ∀ i j k, ‖(T i j k:ℂ)‖ ≤ H := by
  choose t ht using hi
  let T : Fin (r*r) → Matrix (Fin r) (Fin r) ℤ := fun i j k => t (Segre.index j k) i
  let f := (unpackEquiv r).toLinearMap
  have he : (fun i => (T i).map (Int.castRingHom ℂ)) = f ∘ ((d:ℂ) • P.val).col := by
    ext i j k
    exact ht _ _
  refine ⟨T,?_,fun i j k => ?_⟩
  · rw [he,range_comp,←Submodule.map_span,←range_mulVecLin,scaled_range P (by exact_mod_cast hd)]
    exact Submodule.map_comap_eq_of_surjective (unpackEquiv r).surjective R
  change ‖(t (Segre.index j k) i:ℂ)‖ ≤ H
  rw [ht]
  exact hh _ _

theorem projector_norm {w : ℤ} {a : Fin r → ℤ} {B : Mat r} (hB : Polarized w a Q B)
    (P : Projector (form Q) (subspace R)) (d : ℤ) :
    (Tensor.pair 1 1 (form (form Q)) (vector (d:ℂ) P.val) (vector (d:ℂ) P.val)).re ≤
      ((d.natAbs*r:ℕ):ℝ)^2 := by
  rw [show vector (d:ℂ) P.val = Tensor.singleWord (pack ((d:ℂ) • P.val)) from rfl,
    Tensor.pair_singleWord,P.pairing (EndHodge.polarized hB)]
  have hd : (d:ℂ)^2 = (d.natAbs:ℂ)^2 := by
    have hf : d^2 = (d.natAbs:ℤ)^2 := by rw [Int.natCast_natAbs,sq_abs]
    simpa only [Int.cast_pow,Int.cast_natCast] using congrArg (fun v : ℤ => (v:ℂ)) hf
  have hk : finrank ℂ (subspace R) ≤ r*r := by simpa [Vec] using (subspace R).finrank_le
  rw [hd,←Nat.cast_pow,←Nat.cast_mul,Complex.natCast_re,←Nat.cast_pow,Nat.cast_le,mul_pow]
  exact Nat.mul_le_mul_left _ (by simpa only [pow_two] using hk)

theorem column_bound (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C : ℕ, ∀ (B : Mat r) (U : ℕ), Polarized w a Q B → 1 ≤ U →
      (∀ i, (weilForm 0 (label (label a)) (form (form Q)) (action (action B)) i i).re ≤ U) →
      ∀ (R : Submodule ℂ (Mat r)) (P : Projector (form Q) (subspace R)),
        RationalSpace R → GradingLie.Closed R → grade w a B ∈ R →
        ∀ d : ℤ, d ≠ 0 → FixedSpan.Integral ((d:ℂ) • P.val) →
          ∃ T : Fin (r*r) → Matrix (Fin r) (Fin r) ℤ,
            Submodule.span ℂ (range (fun i => (T i).map (Int.castRingHom ℂ))) = R ∧
            ∀ i j k, ‖(T i j k:ℂ)‖ ≤ (C*U*d.natAbs:ℕ) := by
  obtain ⟨C,_,h⟩ := Tensor.polynomial_pair_bound 1 1 0 (label (label a)) (form (form Q))
  refine ⟨C*r,fun B U hB hU hb R P hr hc ha d hd hi => ?_⟩
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  have hm := (balanced_vector (EndHodge.polarized hB) hn P.val).mpr (P.commute hB hr hc ha)
  have he := h _ U (EndHodge.polarized (EndHodge.polarized hB)) hU hb _ (integral_vector hi) hm
    (d.natAbs*r) (projector_norm hB P d)
  rw [show C*U^(1*1)*(d.natAbs*r) = C*r*U*d.natAbs by ring] at he
  refine span_of_cleared_columns P hd hi fun i j => ?_
  have hh := (norm_le_pi_norm (vector (d:ℂ) P.val) (Tensor.singleIndex (Segre.index i j))).trans he
  simpa only [vector,Tensor.singleWord_index,pack_index] using hh


end
end ZilberPink.Coordinates.RationalAdvance

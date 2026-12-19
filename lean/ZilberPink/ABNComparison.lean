import ZilberPink.ABNTensor
import ZilberPink.AATComparison

/-!
# Polynomial comparison of marked and intrinsic heights

The point used to bound the Weil form need only have point
group contained in the marked generic group. It need not
itself be generic.
-/

namespace ZilberPink.Coordinates

open Tensor
noncomputable section

variable {r : ℕ}

theorem polynomial_basisHeight (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ C N : ℕ, ∀ (B : Mat r) (U : ℕ), Polarized w a Q B → 1 ≤ U →
      (∀ i, (weilForm w a Q B i i).re ≤ (U : ℝ)) → ∀ D, Polarized w a Q D →
      pointGroup w a B ⊆ pointGroup w a D → ∀ H, LengthBound w a Q D H →
        pointBasisHeight w a D ≤ C * U^N * H := by
  let f := basisFormats r (MatrixWords.characterDegree w a)
  choose c hc hb using fun j => polynomial_pair_bound f.1 j w a Q
  let C := (Finset.range (f.2+1)).sup c
  have hle (j) (hj : j ≤ f.2) : c j ≤ C := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hC : 1 ≤ C := (hc 0).trans (hle 0 (Nat.zero_le _))
  refine ⟨C,f.1*f.2,fun B U hB hU hD D hD' hg H hH => ?_⟩
  have hC' : 1 ≤ C * U^(f.1*f.2) := hC.trans (le_mul_of_one_le_right' (one_le_pow₀ hU))
  apply basisHeight_le
  refine ⟨hH.1.trans (le_mul_of_one_le_left' hC'),fun j hj p => ?_⟩
  obtain ⟨k,b,hind,hv,he,hspan⟩ := hH.2 j hj p
  refine ⟨k,b,hind,hv,fun l s => ?_,hspan⟩
  have hv' := hodgeVectors_antitone hB hD' hg f.1 j p (hv l)
  have hn := hb j B U hB hU hD (b l) hv'.1 hv'.2.1 H (he l)
  have hh : c j * U^(f.1*j) * H ≤ C * U^(f.1*f.2) * H :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (hle j hj) (Nat.pow_le_pow_right hU (Nat.mul_le_mul_left _ hj)))
  exact (norm_le_pi_norm _ _).trans (hn.trans (Nat.cast_le.mpr hh))

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

theorem polynomial_intrinsicHeight (hs : M.Smooth) (x : X) :
    ∃ C N : ℕ, ∀ (B : Mat r) (U : ℕ), Polarized V.weight V.label (V.Q x) B → 1 ≤ U →
      (∀ i, (weilForm V.weight V.label (V.Q x) B i i).re ≤ (U : ℝ)) →
      ∀ (Z : Subvariety X) (v : X), v ∈ (Z : Set X) → V.dimPointLie v = V.data.g Z →
      ∀ e : RationalChange r, e.integral →
      (∀ s t, pairing (V.Q x) (e.l.mulVec s) (e.l.mulVec t) = pairing (V.Q v) s t) →
      pointGroup V.weight V.label B ⊆ e.act '' V.markedGroup v v →
      let b := pointBasisHeight V.weight V.label (e.l * V.H v v)
      b ≤ C * U^N * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * b := by
  obtain ⟨c,N,hc⟩ := polynomial_basisHeight V.weight V.label (V.Q x)
  obtain ⟨d,_,hd⟩ := lengthBound_of_pointBasisHeight V.weight V.label (V.Q x)
  refine ⟨max c d,N,fun B U hB hU hb Z v hv hm e he hp hg => ?_⟩
  have hD := (V.polarized v v (V.covers v)).of_rational_isometry hB e hp
  have heq : e.act '' V.markedGroup v v = pointGroup V.weight V.label (e.l * V.H v v) :=
    e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
  rw [heq] at hg
  have hh := V.intrinsicBound_transport_iff hs hv hm e he hp
  exact ⟨(hc B U hB hU hb _ hD hg _ ((hh _).mp (V.intrinsicHeight_spec Z))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))),
    (V.intrinsicHeight_le Z ((hh _).mpr (hd _))).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

end Variation
end
end ZilberPink.Coordinates

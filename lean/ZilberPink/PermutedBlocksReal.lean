import ZilberPink.PermutedBlocksRational
import ZilberPink.TransportAdjointSkew

/-!
# Complex conjugation preserves every simple moving ideal
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

theorem br_disjoint {K : LieIdeal ℂ (D.movingLie ℂ)} (hd : Disjoint J K)
    {u v : Vec D.s} (hu : u ∈ D.idealCoordinates J) (hv : v ∈ D.idealCoordinates K) :
    D.E.br ℂ u v = 0 := by
  let f := D.movingLieEquiv ℂ
  have he : ⁅f u,f v⁆ ∈ J ⊓ K := ⟨lie_mem_left ℂ _ J _ _ hu,K.lie_mem hv⟩
  rw [hd.eq_bot,LieSubmodule.mem_bot] at he
  exact f.injective ((D.movingLieEquiv_br ℂ _ _).trans (he.trans (map_zero _).symm))

theorem pair_br_zero {u v w : Vec D.s} (h : D.E.br ℂ u v = 0) :
    pairing (D.moving.variation.Q z) v (D.E.br ℂ u w) = 0 := by
  let W := D.moving.variation
  let Q := (W.Q z).map (algebraMap ℚ ℂ)
  let A := D.E.adjointMap ℂ u
  have hs : A.transpose * Q = -(Q * A) :=
    W.genericLie_skew z rfl (W.lie_algebraicMonodromy_le (smooth P) z (D.adjointMap_mem_monodromyLie u))
  have hq : Q * A = -(A.transpose * Q) := by rw [hs,neg_neg]
  have hz : A.mulVec v = 0 := (D.E.adjoint_mulVec ℂ _ _).trans h
  rw [pairing_eq_dotProduct,←D.E.adjoint_mulVec]
  change v ⬝ᵥ Q.mulVec (A.mulVec w) = 0
  rw [mulVec_mulVec,hq,neg_mulVec,dotProduct_neg,←mulVec_mulVec,dotProduct_transpose_mulVec,hz,
    dotProduct_zero,neg_zero]

open scoped ComplexOrder in
theorem atom_real (hJ : IsAtom J) {v : Vec D.s} (hv : v ∈ D.idealCoordinates J) :
    star v ∈ D.idealCoordinates J := by
  let σ := starRingAut (R := ℂ)
  let K := D.pullIdeal J σ
  have hm (x : Vec D.s) : x ∈ D.idealCoordinates K ↔ star x ∈ D.idealCoordinates J :=
    D.mem_pullIdeal J σ x
  by_contra hn
  have hd : Disjoint J K := hJ.not_le_iff_disjoint.mp (fun e => hn ((hm v).mp (e hv)))
  have hv' : star v ∈ D.idealCoordinates K := (hm _).mpr (by rwa [star_star])
  let W := D.moving.variation
  let H := torusOperator 0 W.label (W.H z z) Complex.I
  have hz (w : Vec D.s) : D.E.br ℂ v w = 0 := by
    let u := D.E.br ℂ v w
    have hu : u ∈ D.idealCoordinates J := by
      change D.movingLieEquiv ℂ (D.E.br ℂ v w) ∈ J
      rw [D.movingLieEquiv_br]
      exact lie_mem_left ℂ _ J _ _ hv
    have ht : H.mulVec u ∈ D.idealCoordinates J := preserves_ideal D J hJ (W.covers z) Complex.I_ne_zero hu
    have hc : star u = D.E.br ℂ (star v) (star w) := D.conjugate_br σ v w
    have hq : pairing (W.Q z) (H.mulVec u) (star u) = 0 := by
      rw [hc]
      exact pair_br_zero D (br_disjoint D K hd.symm hv' ht)
    by_contra hh
    have he := (weil_posDef (W.polarized z z (W.covers z))).dotProduct_mulVec_pos (show u ≠ 0 from hh)
    rw [←mulVec_mulVec,dotProduct_transpose_mulVec,←pairing_eq_dotProduct] at he
    exact (ne_of_gt he) hq
  have hr : D.E.adjointMap ℂ v = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun w => ?_
    rw [D.E.adjoint_mulVec,hz,zero_mulVec]
  have he := D.adjointMap_injective ℂ (hr.trans (map_zero _).symm)
  exact hn (by rw [he,star_zero]; exact (D.idealCoordinates J).zero_mem)

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

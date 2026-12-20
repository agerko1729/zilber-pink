import ZilberPink.PermutedCentroidRoot

/-!
# Nonscalar rational elements of the centroid in moving rank six
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

variable {D J} {A : Mat D.s}

theorem Signs.nonscalar (h : Signs D J A) (hs : D.s = 6) (hJ : IsAtom J) (c : ℂ) :
    A ≠ c • 1 := by
  intro he
  obtain ⟨u,hu,hu'⟩ := atom_nonzero hJ
  obtain ⟨v,hv,hv'⟩ := atom_nonzero (compl_atom D J hs hJ)
  have ha := h.1 _ hu
  have hb := h.2 _ hv
  rw [he,smul_mulVec,one_mulVec] at ha hb
  have ha' : c = 1 := smul_left_injective ℂ hu' (ha.trans (one_smul ℂ u).symm)
  have hb' : c = -1 := smul_left_injective ℂ hv' (hb.trans (neg_one_smul ℂ v).symm)
  rw [ha'] at hb'
  norm_num at hb'

theorem Signs.rat (h : Signs D J A) (hr : Defined (D.idealCoordinates J)) : RatMat A := by
  intro σ
  have he (v : Vec D.s) : (A.map σ).mulVec v = σ ∘ A.mulVec (σ.symm ∘ v) := by
    have hh := map_apply_vec σ A (σ.symm ∘ v)
    rwa [show σ ∘ (σ.symm ∘ v) = v from funext fun k => σ.apply_symm_apply _] at hh
  apply ext_ideal D J
  · intro v hv
    rw [he,h.1 _ (hr σ.symm _ hv),h.1 _ hv]
    ext; simp
  intro v hv
  rw [he,h.2 _ (compl_defined D J hr σ.symm _ hv),h.2 _ hv]
  ext; simp

theorem Multiplier.separator (M : Multiplier D) (hs : 0 < D.s) : Separator D M.B := by
  refine ⟨M.rat,M.centroid,fun c he => ?_⟩
  let i : Fin D.s := ⟨0,hs⟩
  obtain ⟨q,hq⟩ := M.rational i i
  have hc : (q:ℂ) = c := by simpa [he] using hq
  obtain ⟨J,hJ⟩ := exists_atom D hs
  obtain ⟨v,_,hv⟩ := atom_nonzero hJ
  exact M.no_eigen hv q (by rw [he,smul_mulVec,one_mulVec,hc])

variable (D) in
theorem exists_separator (hs : D.s = 6) : ∃ A, Separator D A := by
  rcases split_or_multiplier D hs with ⟨J,hJ,hr⟩|hm
  · obtain ⟨A,ha⟩ := exists_signs D J
    exact ⟨A,ha.rat hr,ha.commute_bracket,ha.nonscalar hs hJ⟩
  obtain ⟨M⟩ := hm
  exact ⟨M.B,M.separator (by omega)⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

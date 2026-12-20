import ZilberPink.PermutedCentroid
import ZilberPink.PermutedBlocksQuadratic

/-!
# Galois invariance of the eigenvalue on a rational simple ideal
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

def RatMat (B : Mat r) : Prop := ∀ σ : ℂ ≃+* ℂ, B.map σ = B

variable {D J} {B : Mat D.s}

theorem RatMat.act {A : Mat r} (hr : RatMat A) {v : Vec r} {c : ℂ} (hv : A.mulVec v = c • v)
    (σ : ℂ ≃+* ℂ) : A.mulVec (σ ∘ v) = (σ c) • (σ ∘ v) := by
  rw [←hr σ,map_apply_vec,hv]
  funext i
  exact map_mul σ _ _

theorem Centroid.rat_scalar (hB : Centroid D B) (hr : RatMat B)
    (hJ : IsAtom J) (h : Defined (D.idealCoordinates J)) :
    ∃ c : ℚ, ∀ u ∈ D.idealCoordinates J, B.mulVec u = (c:ℂ) • u := by
  obtain ⟨c,hc⟩ := hB.scalar_on_atom hJ
  obtain ⟨v,hv,hn⟩ := atom_nonzero hJ
  have he (σ : ℂ ≃+* ℂ) : σ c = c := by
    have hk : σ ∘ v ≠ 0 := by
      intro hh
      exact hn (funext fun i => σ.injective ((congrFun hh i).trans (map_zero σ).symm))
    exact smul_left_injective ℂ hk ((hr.act (hc _ hv) σ).symm.trans (hc _ (h σ _ hv)))
  obtain ⟨q,rfl⟩ := rational_of_fixed he
  exact ⟨q,hc⟩

theorem Multiplier.rat (M : Multiplier D) : RatMat M.B := by
  intro σ
  ext i j
  obtain ⟨q,hq⟩ := M.rational i j
  change σ (M.B i j) = M.B i j
  rw [←hq,map_ratCast]

theorem Multiplier.no_eigen (M : Multiplier D) {u : Vec D.s} (hu : u ≠ 0) (q : ℚ) :
    M.B.mulVec u ≠ (q:ℂ) • u := by
  intro he
  have hp : (q:ℂ)^2 • u = (M.d:ℂ) • u := by
    rw [pow_two,←smul_smul,←he,←mulVec_smul,←he,mulVec_mulVec,M.sq,smul_mulVec,one_mulVec]
  have ht := smul_left_injective ℂ hu hp
  exact M.nonsquare q (by exact_mod_cast ht)

theorem Multiplier.not_defined (M : Multiplier D) (hJ : IsAtom J) : ¬ Defined (D.idealCoordinates J) := by
  intro h
  obtain ⟨c,hc⟩ := (show Centroid D M.B from M.centroid).rat_scalar M.rat hJ h
  obtain ⟨v,hv,hn⟩ := atom_nonzero hJ
  exact M.no_eigen hn c (hc _ hv)

variable (D) in
theorem no_multiplier_iff (hs : D.s = 6) :
    ¬ Nonempty (Multiplier D) ↔ ∃ K, IsAtom K ∧ Defined (D.idealCoordinates K) := by
  refine ⟨(split_or_multiplier D hs).resolve_right,?_⟩
  rintro ⟨J,hJ,h⟩ ⟨M⟩
  exact M.not_defined hJ h

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

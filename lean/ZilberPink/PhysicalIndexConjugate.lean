import ZilberPink.PhysicalIndexValues

/-!
# Invariance of the local residue data

All finite poles are fixed by the arithmetic automorphism.
The normalizations at infinity and at the finite punctures
therefore retain their similarity classes.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates PlaneFlag Infinitesimal LogDegree FilteredLine
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {d : Fin r → ℤ} {A : ℂ → Mat r} {N : PolMat r}

theorem profile_map (hn : Profile d (P.card-1) N) (σ : ArithmeticAut) : Profile d (P.card-1) (mapPol σ N) := by
  intro i j h
  rw [mapPol,Polynomial.natDegree_map]
  exact hn i j fun ht => h (by rw [mapPol,ht,Polynomial.map_zero])

theorem clears_map (ha : Clears P 1 N A) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) :
    Clears P 1 (mapPol σ N) (conjugate σ A) := by
  intro z hz
  obtain ⟨t,rfl⟩ := σ.surjective z
  have ht : t ∉ P := by simpa using off_arithmetic hp σ.symm hz
  rw [eval_mapPol,conjugate_apply,conjugate_apply,ha t ht,pow_one,pow_one,← arithmetic_poles hp]
  exact Matrix.ext fun i j => map_mul σ _ _

theorem residue_map (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) (t : Points P) :
    residues P d (mapPol σ N) t = (residues P d N t).map σ := by
  cases t with
  | some z =>
    change evaluate (mapPol σ N) z.val = (evaluate N z.val).map σ
    rw [eval_mapPol]
    have h := conjugate_apply σ (evaluate N) z.val
    rwa [σ.fix (hp _ z.property)] at h
  | none =>
    ext i j
    change ((N i j).map σ.toRingHom).coeff _ - indices d i j = σ ((N i j).coeff _ - indices d i j)
    rw [map_sub,Polynomial.coeff_map]
    simp only [indices,diagonal_apply]
    split_ifs <;> simp

private theorem similar_multiple {T : Mat r} (h : UnitSpectrum T) (σ : ArithmeticAut) {c : ℂ} (hc : σ c = c) :
    Similar (c • T) ((c • T).map σ) := by
  rw [show (c • T).map σ = c • (T.map σ) from Matrix.ext fun i j => by
    change σ (c*T i j) = c*σ (T i j)
    rw [map_mul,hc]]
  exact (similar_of_unitSpectrum h σ).smul c

theorem similar_map (h : NormalSplit P A d) (ha : Clears P 1 N A) (hn : Profile d (P.card-1) N)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) (t : Points P) :
    Similar (residues P d N t) (residues P d (mapPol σ N) t) := by
  rw [residue_map hp σ]
  cases t with
  | some z =>
    obtain ⟨U,hU,he⟩ := finite_residue ha z.property (h.finite _ z.property)
    have hf := arithmetic_poles (P := P.erase z.val) (fun t ht => hp t (Finset.mem_of_mem_erase ht)) σ z.val
    rw [σ.fix (hp _ z.property)] at hf
    rw [show residues P d N (some z) = _ from he]
    exact similar_multiple hU σ hf
  | none =>
    rw [show residues P d N none = (-1:ℂ) • (indices d - top d (P.card-1) N) by
      rw [neg_one_smul,neg_sub];rfl]
    exact similar_multiple (infinity_residue ha hn h) σ (by simp)

end
end ZilberPink.Fuchsian.Physical

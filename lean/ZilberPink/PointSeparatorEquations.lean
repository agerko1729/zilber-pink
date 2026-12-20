import ZilberPink.PointSeparatorHeights
import ZilberPink.HodgeBasisSemantics

/-!
# Finite linear tests in the point marking

Balance and a single total weight can be checked on the tensor
coordinates. The stabilizer dimension can be computed by linear
equations whose integer coefficients are quadratic in those coordinates.
-/

namespace ZilberPink.Coordinates.PointSeparator

open Set Tensor Module
noncomputable section
variable {r m k : ℕ} {v : Word r m k → ℂ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem torus_iff (hB : Polarized w a Q B) (hi : IntegralVec v) (hn : v ≠ 0) :
    hodgeTorus w a B ⊆ stabilizer v ↔ ∃ p, v ∈ hodgeVectors w a B m k p := by
  constructor
  · intro h
    let D := detector hi hn
    obtain ⟨p,hp⟩ := D.exists_homogeneousWeight hB.basis h
    exact ⟨p,hi,D.balanced_of_torus hB h,hp⟩
  rintro ⟨p,_,hb,hp⟩
  rw [hodgeTorus_eq_range w a B hB.basis]
  rintro _ ⟨⟨z,hz⟩,rfl⟩
  have he : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  exact ⟨torus_invertible w a B hB.basis (torusOperator_mem w a B hB.basis hz),
    _,zpow_ne_zero _ he,hb.torus_eigen hB.basis hp hz⟩

theorem separator_iff_hodgeVector {S : ModelObj} (V : Variation S.M r) (Y : Subvariety S.X) (H : ℝ) (x : S.X) :
    HasSeparator V Y H x ↔ ∃ (m k : ℕ) (p : ℤ) (v : Word r m k → ℂ), (m,k) ∈ V.detectorFormats ∧
      v ∈ hodgeVectors V.weight V.label (V.H x x) m k p ∧ v ≠ 0 ∧
      finrank ℂ (directions v) < V.data.g Y ∧ (pair m k (V.Q x) v v).re ≤ H := by
  have hB := V.polarized x x (V.covers x)
  constructor
  · rintro ⟨m,k,v,hf,hi,hn,ht,hl,h⟩
    obtain ⟨p,hp⟩ := (torus_iff hB hi hn).mp ht
    exact ⟨m,k,p,v,hf,hp,hn,hl,h⟩
  rintro ⟨m,k,p,v,hf,hp,hn,hl,h⟩
  exact ⟨m,k,v,hf,hp.1,hn,(torus_iff hB hp.1 hn).mpr ⟨p,hp⟩,hl,h⟩

theorem integral_equations (hi : IntegralVec v) (hn : v ≠ 0) {H : ℝ} (hH : 0 ≤ H) (hb : ∀ i, ‖v i‖ ≤ H) :
    ∃ A : Matrix (Word r m k × Word r m k) (Fin r × Fin r) ℤ,
      (∀ i j, ‖(A i j : ℂ)‖ ≤ 2 * Fintype.card (Word r m k) * (↑(k*m) : ℝ) * H^2) ∧
      ∀ T, T ∈ directions v ↔ (A.map (Int.castRingHom ℂ)).mulVec (Stack.flatten T) = 0 := by
  let D := detector hi hn
  let G := rational_stabilizer hi hn
  rw [show directions v = lieSpace G from directions_eq G D]
  exact D.exists_integral_lie_matrix G hH hb

end
end ZilberPink.Coordinates.PointSeparator

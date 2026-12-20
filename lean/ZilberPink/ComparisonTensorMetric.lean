import ZilberPink.ComparisonTensorTrace
import ZilberPink.AATPairing

/-!
# Polarization lengths under a fixed Hodge map

The trace bound is uniform through all splittings for which the
map intertwines the Weil operators. In particular the splittings
need not remain in a compact region.
-/

namespace ZilberPink.Coordinates.Tensor

open Matrix Set MetricCompact
open scoped ComplexOrder
noncomputable section

variable {r s m k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s}
    {Q : Matrix (Fin r) (Fin r) ℚ} {R : Matrix (Fin s) (Fin s) ℚ} {v : Word r m k → ℂ}

private theorem pair_eq_metric (hB : Polarized w a Q B) (hv : v ∈ hodgeVectors w a B m k p) :
    (pair m k Q v v).re = quadratic (rho m k (Q.map (algebraMap ℚ ℂ)).transpose *
      rho m k (torusOperator w a B Complex.I)) v := by
  rw [quadratic,← mulVec_mulVec,hv.2.1.weil_fixed hB.basis,hv.1.real,rho_transpose,dotProduct_transpose_mulVec]
  rfl

theorem uniform_pair_map (Q : Matrix (Fin r) (Fin r) ℚ) (R : Matrix (Fin s) (Fin s) ℚ)
    (L : Matrix (Word s m k) (Word r m k) ℂ) :
    ∃ d : ℕ, ∀ {w p : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s},
      Polarized w a Q B → Polarized w b R C →
      L * rho m k (torusOperator w a B Complex.I) = rho m k (torusOperator w b C Complex.I) * L →
      ∀ v ∈ hodgeVectors w a B m k p, L.mulVec v ∈ hodgeVectors w b C m k p →
        (pair m k R (L.mulVec v) (L.mulVec v)).re ≤ (d : ℝ)^2 * (pair m k Q v v).re := by
  let P := rho m k (Q.map (algebraMap ℚ ℂ)).transpose
  let S := rho m k (R.map (algebraMap ℚ ℂ)).transpose
  let x := (P⁻¹ * Lᴴ * S * L).trace.re
  obtain ⟨d,hd⟩ := exists_nat_ge (max 1 x)
  have h₁ : 1 ≤ (d : ℝ) := (le_max_left _ _).trans hd
  have hx : x ≤ (d : ℝ)^2 := ((le_max_right _ _).trans hd).trans (by nlinarith only [h₁])
  refine ⟨d,fun {w p a b B C} hB hC he v hv hu => ?_⟩
  have hb := rho_posDef m k (weil_posDef hB)
  have hc := rho_posDef m k (weil_posDef hC)
  rw [rho_mul] at hb hc
  rw [pair_eq_metric hB hv,pair_eq_metric hC hu]
  exact (quadratic_twist hb hc he v).trans
    (mul_le_mul_of_nonneg_right hx (hb.posSemidef.dotProduct_mulVec_nonneg v).1)

theorem PairBound.transfer {S : Set (Word r m k → ℂ)} {T : Set (Word s m k → ℂ)} {d H : ℕ}
    (h : PairBound Q S H) (L : (Word r m k → ℂ) →ₗ[ℂ] (Word s m k → ℂ)) (ht : MapsTo L S T)
    (hs : ∀ v ∈ T, ∃ u ∈ S, ∃ c : ℂ, c ≠ 0 ∧ L u = c • v)
    (hb : ∀ v ∈ S, (pair m k R (L v) (L v)).re ≤ (d : ℝ)^2 * (pair m k Q v v).re) :
    PairBound R T (d*H) := by
  obtain ⟨n,f,_,hf,hf',hS⟩ := h
  obtain ⟨b,hg,he,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (L '' range f)
  refine ⟨_,b,hi,fun j => ?_,fun j => ?_,?_⟩
  · obtain ⟨_,⟨t,rfl⟩,h⟩ := hg j
    rw [← h]
    exact ht (hf t)
  · obtain ⟨_,⟨t,rfl⟩,h⟩ := hg j
    rw [← h,Nat.cast_mul,mul_pow]
    exact (hb _ (hf t)).trans (mul_le_mul_of_nonneg_left (hf' t) (sq_nonneg _))
  intro v hv
  obtain ⟨u,hu,c,hc,he'⟩ := hs v hv
  have h : c • v ∈ Submodule.span ℂ (range b) := by
    rw [he,← Submodule.map_span,← he']
    exact ⟨u,hS hu,rfl⟩
  simpa [hc] using (Submodule.span ℂ (range b)).smul_mem c⁻¹ h

end
end ZilberPink.Coordinates.Tensor

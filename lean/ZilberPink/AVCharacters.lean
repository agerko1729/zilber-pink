import ZilberPink.AVFrame

/-!
# Recovering the weight-zero labels from the trace

Dedekind independence of characters recovers each multiplicity
of the Hodge index. Reordering the columns allows a common label
function in different markings.
-/

namespace ZilberPink.Coordinates

variable {r s : ℕ} {a b : Fin r → ℤ} {B C : Mat r}

private noncomputable def torusChar (p : ℤ) : ℂˣ →* ℂ where
  toFun u := ((u : ℂ) / star (u : ℂ)) ^ p
  map_one' := by simp
  map_mul' u v := by
    rw [Units.val_mul, star_mul', ← div_mul_div_comm, mul_zpow]

private theorem independent_chars : LinearIndependent ℂ (fun p => (torusChar p : ℂˣ → ℂ)) := by
  apply (linearIndependent_monoidHom ℂˣ ℂ).comp torusChar
  intro p q he
  apply torus_character_injective
  exact fun z hz => congrArg (fun f : ℂˣ →* ℂ => f (Units.mk0 z hz)) he

theorem trace_torus_zero (a : Fin r → ℤ) (hB : B.det ≠ 0) (z : ℂ) :
    (torusOperator 0 a B z).trace = ∑ j, (z / star z) ^ a j := by
  rw [torusOperator, Matrix.trace_mul_comm, ← mul_assoc,
    B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB), one_mul, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by rw [zero_sub, zpow_neg, div_zpow, div_eq_mul_inv]

theorem exists_perm_of_torus_trace (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (h : ∀ z : ℂ, z ≠ 0 → (torusOperator 0 a B z).trace = (torusOperator 0 b C z).trace) :
    ∃ e : Equiv.Perm (Fin r), ∀ i, b (e i) = a i := by
  have he : (∑ i, Finsupp.single (a i) (1 : ℂ)) = (∑ i, Finsupp.single (b i) (1 : ℂ)) := by
    apply independent_chars
    simp only [map_sum, Finsupp.linearCombination_single, one_smul]
    funext u
    simp only [Finset.sum_apply]
    have hh := h u u.ne_zero
    rw [trace_torus_zero a hB, trace_torus_zero b hC] at hh
    exact hh
  have hc (p : ℤ) : Fintype.card {i // a i = p} = Fintype.card {i // b i = p} := by
    have hh := congrArg (fun f : ℤ →₀ ℂ => f p) he
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole] at hh
    simp only [Fintype.card_subtype]
    exact Nat.cast_injective hh
  let e (p : ℤ) := Fintype.equivOfCardEq (hc p)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

theorem IntegralEmbedding.frame_of_trace (E : IntegralEmbedding s r) {c : Fin s → ℤ} {H : Mat s}
    (hH : H.det ≠ 0) (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hc : E.Compatible c H b C)
    (h : ∀ z : ℂ, z ≠ 0 → (torusOperator 0 a B z).trace = (torusOperator 0 b C z).trace) :
    ∃ D : Mat r, D.det ≠ 0 ∧ E.Compatible c H a D := by
  obtain ⟨e,he⟩ := exists_perm_of_torus_trace hB hC h
  let D := C.submatrix id e
  have hd : D.det ≠ 0 := by
    unfold D
    rw [Matrix.det_permute']
    exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign e).ne_zero) hC
  refine ⟨D, hd, WeightZeroMap.of_columns hd hH fun j => ?_⟩
  rw [← he j]
  exact WeightZeroMap.maps_piece hc hC hH _ (column_in_piece b C (e j))

end ZilberPink.Coordinates

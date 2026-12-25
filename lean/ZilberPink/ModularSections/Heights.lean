import ZilberPink.ModularIndices.Heights

/-!
# Powers of linear forms in modular coordinates

The coordinates are classical modular invariants. With positive integer exponents,
choose complex roots that satisfy the given rational linear relations. A pivot invariant is constant or related to another
slot by a Hecke correspondence. The sum of the exponent ratios on the
Hecke pairs is strictly less than one.
-/

namespace ZilberPink.Legendre.PowerSections
open Set Coordinates ConjugateCount
noncomputable section

structure Recurrence (k d : ℕ) where
  pivot : Fin d → Fin k
  coeff : Fin k → Fin d → ℚ
  exp : Fin k → ℕ
  exp_pos : ∀ i, 0 < exp i
  partner : Fin d → Option (Fin k)
  gain : ∑ i, (partner i).elim 0 (fun j => (exp j : ℝ) / (exp (pivot i) : ℝ)) < 1

namespace Recurrence
variable {k d : ℕ} (R : Recurrence k d)

def Fits (u : Vec k) : Prop :=
  ∃ z : Vec k, (∀ i, u i = z i ^ R.exp i) ∧
    ∀ i, z i = ∑ a, (R.coeff i a : ℂ) * z (R.pivot a)

def Fixed (b : Vec d) (N : Fin d → ℕ) (u : Vec k) : Prop :=
  ∀ i, (R.partner i).elim (u (R.pivot i) = b i)
    (fun j => 0 < N i ∧ CM.Correspondence (N i) (u (R.pivot i)) (u j))

def Flex (u : Vec k) : Prop :=
  ∀ i, (R.partner i).elim (u (R.pivot i) ∈ Andre.singular)
    (fun j => IncidenceCount.relatedJ (u (R.pivot i)) (u j))

end Recurrence
end
end ZilberPink.Legendre.PowerSections

/-!
## Height of the powers of a linear system

In logarithmic height a rational linear form costs at most the sum
of the input heights and a fixed constant. If the pivots satisfy
approximate height comparisons with their partners, division by
their exponents gives a strict contraction.
-/

namespace ZilberPink.Legendre.PowerSections.Recurrence
open Set Coordinates ConjugateCount Precision.LineApprox
open private CM.Node.ah_mul CM.Node.ah_add CM.Node.ah_nonneg CM.Node.ah_pow from ZilberPink.Elliptic.Model
noncomputable section

variable {k d : ℕ} (R : Recurrence k d)

private theorem linear_height {K : IntermediateField ℚ ℂ} [NumberField K] (c : Fin d → ℚ) (z : Fin d → K) :
    absoluteHeight (∑ i, (c i : K) * z i) ≤
      ∑ i, (1 + absoluteHeight (c i)) + ∑ i, absoluteHeight (z i) := by
  have h (S : Finset (Fin d)) :
      absoluteHeight (∑ i ∈ S, (c i : K) * z i) ≤
        ∑ i ∈ S, (1 + absoluteHeight (c i)) + ∑ i ∈ S, absoluteHeight (z i) := by
    induction S using Finset.induction_on with
    | empty => simp [absoluteHeight]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
      have ha := CM.Node.ah_add ((c i : K) * z i) (∑ j ∈ S, (c j : K) * z j)
      have hm := CM.Node.ah_mul (c i : K) (z i)
      have he : absoluteHeight (c i : K) = absoluteHeight (c i) := absoluteHeight_map (algebraMap ℚ K) _
      rw [he] at hm
      linarith only [ha, hm, ih]
  exact h _

private def ratio (a : Fin d) := (R.partner a).elim 0 (fun j => (R.exp j : ℝ) / R.exp (R.pivot a))

private theorem max_height {K : IntermediateField ℚ ℂ} [NumberField K] (z : Fin k → K)
    {H t : ℝ} (ht : 0 ≤ t) (hh : ∀ i, absoluteHeight (z i) ≤ H)
    (hc : ∀ a, absoluteHeight (z (R.pivot a) ^ R.exp (R.pivot a)) ≤
      (R.partner a).elim 0 (fun j => absoluteHeight (z j ^ R.exp j)) + t) :
    ∑ a, absoluteHeight (z (R.pivot a)) ≤ (∑ a, R.ratio a) * H + (d : ℝ) * t := by
  have h (a : Fin d) : absoluteHeight (z (R.pivot a)) ≤ R.ratio a * H + t := by
    have hq : 1 ≤ (R.exp (R.pivot a) : ℝ) := Nat.one_le_cast.mpr (R.exp_pos _)
    have hp : 0 < (R.exp (R.pivot a) : ℝ) := zero_lt_one.trans_le hq
    apply (mul_le_mul_iff_right₀ hp).mp
    have hv := hc a
    rw [CM.Node.ah_pow] at hv
    refine hv.trans ?_
    rw [mul_add]
    refine add_le_add ?_ (le_mul_of_one_le_left ht hq)
    unfold ratio
    cases R.partner a with
    | none => simp
    | some j =>
      change absoluteHeight (z j ^ R.exp j) ≤ (R.exp (R.pivot a) : ℝ) * ((R.exp j / (R.exp (R.pivot a) : ℝ)) * H)
      rw [CM.Node.ah_pow, ← mul_assoc, mul_div_cancel₀ _ hp.ne']
      exact mul_le_mul_of_nonneg_left (hh j) (Nat.cast_nonneg _)
  simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    using Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)

/-- It suffices to allow any small positive multiple of the largest
coordinate height in the error on each pivot. -/
theorem height_of_comparison (P : Vec k → Prop) (D : Vec k → ℝ) (hD : ∀ u, 1 ≤ D u)
    (hcmp : ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 ≤ B ∧ ∀ u, P u → (∀ i, IsAlgebraic ℚ (u i)) →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (v : Fin k → K), (∀ i, (v i : ℂ) = u i) →
        ∀ M : ℝ, 0 ≤ M → (∀ i, absoluteHeight (v i) ≤ M) → ∀ a,
          absoluteHeight (v (R.pivot a)) ≤ (R.partner a).elim 0 (fun j => absoluteHeight (v j)) +
            (B * D u + η * M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, R.Fits u → P u → (∀ i, IsAlgebraic ℚ (u i)) → coordinateHeights u (C * D u) := by
  classical
  let Q : ℝ := 1 + ∑ i, (R.exp i : ℝ)
  let L : Fin k → ℝ := fun i => ∑ a, (1 + absoluteHeight (R.coeff i a))
  let A := ∑ i, |L i|
  let g := ∑ a, R.ratio a
  have hQ : 0 < Q := by unfold Q; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hg : g < 1 := R.gain
  let η := (1 - g) / ((1 + d) * Q)
  have hη : 0 < η := by unfold η; positivity
  let p := 1 - g - d * η * Q
  have hp : 0 < p := by
    have he : η * ((1 + d) * Q) = 1 - g := div_mul_cancel₀ _ (by positivity)
    unfold p
    linarith only [he, mul_pos hη hQ]
  obtain ⟨B, hB, h⟩ := hcmp η hη
  refine ⟨Q * ((A + d * B) / p), by positivity, ?_⟩
  rintro u ⟨z, hz, hl⟩ hu halg i
  let K := IntermediateField.adjoin ℚ (range z)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨j, rfl⟩
    exact IsIntegral.of_pow (R.exp_pos j) ((hz j) ▸ (halg j).isIntegral))
  have : NumberField K := NumberField.of_module_finite ℚ K
  let w (j) : K := ⟨z j, IntermediateField.subset_adjoin ℚ _ (mem_range_self j)⟩
  let v (j) : K := w j ^ R.exp j
  have hv (j) : (v j : ℂ) = u j := (map_pow K.val _ _).trans (hz j).symm
  have he (j) : w j = ∑ a, (R.coeff j a : K) * w (R.pivot a) := by
    apply K.val.injective
    simp only [map_sum, map_mul, map_ratCast]
    exact hl j
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun j => absoluteHeight (w j)) ⟨i, Finset.mem_univ _⟩
  let H := absoluteHeight (w m)
  have hH : 0 ≤ H := CM.Node.ah_nonneg _
  have hh (j) : absoluteHeight (w j) ≤ H := hm j (Finset.mem_univ _)
  have hb (j) : absoluteHeight (v j) ≤ Q * H := by
    rw [show v j = w j ^ R.exp j from rfl, CM.Node.ah_pow]
    have he' : (R.exp j : ℝ) ≤ Q := (Finset.single_le_sum (f := fun a => (R.exp a : ℝ))
      (by intros; positivity) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
    exact mul_le_mul he' (hh j) (CM.Node.ah_nonneg _) hQ.le
  have hd := hD u
  have hs := R.max_height w (show 0 ≤ B * D u + η * (Q * H) by positivity) hh
    (h u hu halg K v hv (Q * H) (by positivity) hb)
  have hL : L m ≤ A := (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |L j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ m))
  have hsup : H ≤ A * D u + (g * H + d * (B * D u + η * (Q * H))) := by
    change absoluteHeight (w m) ≤ _
    rw [he m]
    exact (linear_height _ _).trans (add_le_add (hL.trans (le_mul_of_one_le_right hA hd)) hs)
  have hbound : H ≤ (A + d * B) / p * D u := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).mpr
    unfold p
    linarith only [hsup]
  refine ⟨halg i, K, inferInstance, inferInstance, v i, ?_, ?_⟩
  · rw [← hv i]
    exact isRoot_of_eval (v i) (minpoly.aeval ℚ (v i : ℂ))
  rw [mul_assoc]
  exact (hb i).trans (mul_le_mul_of_nonneg_left hbound hQ.le)

end
end ZilberPink.Legendre.PowerSections.Recurrence

/-!
## Weights and heights on modular correspondences

Prescribing the constants and Hecke determinants gives a uniform
height bound. When the constants are singular moduli and the
determinants vary, every positive power of the maximum individual
degree bounds the heights up to a constant.
-/

namespace ZilberPink.Legendre.PowerSections.Recurrence
open Set Coordinates ConjugateCount Precision.LineApprox HeckeExcess.Orbit
open private HeckeExcess.log_bound from ZilberPink.ModularOrbits.Counting
noncomputable section

variable {k d : ℕ} (R : Recurrence k d)

theorem fixed_height {b : Vec d} (hb : ∀ i, IsAlgebraic ℚ (b i)) (N : Fin d → ℕ) :
    ∃ C : ℝ, ∀ u, R.Fits u → R.Fixed b N u → (∀ i, IsAlgebraic ℚ (u i)) → coordinateHeights u C := by
  obtain ⟨H, hH⟩ := exists_coordinateHeights hb
  obtain ⟨L, _, hL⟩ := CM.Node.HeckeTarget.invariant_height_difference
  obtain ⟨B, hB⟩ := Finite.exists_le (fun a => L + 12 * Real.log (N a))
  obtain ⟨C, _, hC⟩ := R.height_of_comparison (R.Fixed b N) (fun _ => 1) (fun _ => le_rfl) (by
    intro η hη
    let D := max 0 (max H B)
    refine ⟨D, le_max_left .., ?_⟩
    intro u hu _ K _ v hv M hM _ a
    have hd : max H B ≤ D * 1 + η * M := by
      rw [mul_one]
      exact (le_max_right ..).trans (le_add_of_nonneg_right (mul_nonneg hη.le hM))
    have hh := hu a
    cases hj : R.partner a with
    | none =>
      rw [hj] at hh
      have he := (hv (R.pivot a)).trans hh
      have hz := (hH a).2.root (minpoly.irreducible (hb a).isIntegral)
        (isRoot_of_eval (v (R.pivot a)) (by rw [he]; exact minpoly.aeval ℚ _))
      exact hz.trans (by simpa using (le_max_left H B).trans hd)
    | some j =>
      rw [hj] at hh
      have h := hL K (v (R.pivot a)) (v j) _ hh.1 (by rw [hv, hv]; exact hh.2)
      have ht := (abs_le.mp (h.trans ((hB a).trans ((le_max_right H B).trans hd)))).1
      change absoluteHeight (v (R.pivot a)) ≤ absoluteHeight (v j) + (D * 1 + η * M)
      linarith only [ht])
  exact ⟨C, by simpa only [mul_one] using hC⟩

private theorem coord_le (u : Vec k) (i : Fin k) :
    ((minpoly ℚ (u i)).natDegree : ℝ) ≤ 1 + (maxDegree u : ℝ) := by
  have h : (minpoly ℚ (u i)).natDegree ≤ maxDegree u :=
    Finset.le_sup (f := fun j => (minpoly ℚ (u j)).natDegree) (Finset.mem_univ i)
  exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_left zero_le_one)

/-- The two invariants generate a field of degree at most the product
of their individual degrees. The comparison holds in any common field. -/
private theorem related_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec k), (∀ i, IsAlgebraic ℚ (u i)) →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (v : Fin k → K), (∀ i, (v i : ℂ) = u i) →
        ∀ M : ℝ, (∀ i, absoluteHeight (v i) ≤ M) → ∀ i j, IncidenceCount.relatedJ (u i) (u j) →
          absoluteHeight (v i) ≤ absoluteHeight (v j) +
            C * (1 + 2 * Real.log (1 + (maxDegree u : ℝ)) + Real.log (2 + 2 * M)) := by
  obtain ⟨C, hC, h⟩ := IncidenceCount.related_height_difference
  refine ⟨C, hC, ?_⟩
  intro u hu K _ v hv M hM i j hr
  let E := IntermediateField.adjoin ℚ {u i}
  let F := IntermediateField.adjoin ℚ {u j}
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional (hu i).isIntegral
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional (hu j).isIntegral
  let L := E ⊔ F
  have : NumberField L := NumberField.of_module_finite ℚ L
  let s : L := ⟨u i, (show E ≤ L from le_sup_left) (IntermediateField.subset_adjoin ℚ _ (mem_singleton _))⟩
  let t : L := ⟨u j, (show F ≤ L from le_sup_right) (IntermediateField.subset_adjoin ℚ _ (mem_singleton _))⟩
  have he (w : L) (a : Fin k) (hw : (w : ℂ) = u a) : absoluteHeight w = absoluteHeight (v a) :=
    LocalPacket.height_eq (minpoly.irreducible (hu a).isIntegral) (algebraMap ℚ L) (algebraMap ℚ K)
      (isRoot_of_eval w (by rw [hw]; exact minpoly.aeval ℚ _))
      (isRoot_of_eval (v a) (by rw [hv]; exact minpoly.aeval ℚ _))
  have hd : (Module.finrank ℚ L : ℝ) ≤ (minpoly ℚ (u i)).natDegree * (minpoly ℚ (u j)).natDegree := by
    have hh := IntermediateField.finrank_sup_le E F
    rw [IntermediateField.adjoin.finrank (hu i).isIntegral, IntermediateField.adjoin.finrank (hu j).isIntegral] at hh
    exact_mod_cast hh
  have hl : Real.log (Module.finrank ℚ L) ≤ 2 * Real.log (1 + (maxDegree u : ℝ)) := by
    have hb : (Module.finrank ℚ L : ℝ) ≤ (1 + (maxDegree u : ℝ)) ^ 2 := by
      rw [pow_two]
      exact hd.trans (mul_le_mul (coord_le u i) (coord_le u j) (by positivity) (by positivity))
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (Nat.cast_pos.mpr Module.finrank_pos) hb
  have hp : 0 < 2 + absoluteHeight (v i) + absoluteHeight (v j) := by unfold absoluteHeight; positivity
  have ht := Real.log_le_log hp (show 2 + absoluteHeight (v i) + absoluteHeight (v j) ≤ 2 + 2 * M by
    linarith only [hM i, hM j])
  have hh := h L s t hr
  rw [he s i rfl, he t j rfl] at hh
  linarith only [(abs_le.mp hh).1, mul_le_mul_of_nonneg_left hl hC, mul_le_mul_of_nonneg_left ht hC]

private theorem log_error {C ε η : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m M : ℝ, 1 ≤ m → 0 ≤ M →
      C * (1 + 2 * Real.log m + Real.log (2 + 2 * M)) ≤ B * m ^ ε + η * M := by
  let t := 2 * (1 + C) / η
  have ht : 0 < t := by unfold t; positivity
  have he : t * η = 2 * (1 + C) := div_mul_cancel₀ _ hη.ne'
  let A := C * |Real.log t| + η
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨2 * C * (1 + ε⁻¹) + A, by positivity, fun m M hm hM => ?_⟩
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 + 2 * M) / t by positivity)
  rw [Real.log_div (by positivity) ht.ne'] at h
  have hb : C * ((2 + 2 * M) / t) ≤ η * (1 + M) := by
    rw [← mul_div_assoc, div_le_iff₀ ht, show η * (1 + M) * t = t * η * (1 + M) by ring, he]
    linarith only [hM]
  have hv : C * Real.log (2 + 2 * M) ≤ A + η * M := by
    unfold A
    linarith only [hC, hb, mul_le_mul_of_nonneg_left h hC, mul_le_mul_of_nonneg_left (le_abs_self (Real.log t)) hC]
  linarith only [hC, hv, mul_le_mul_of_nonneg_left (HeckeExcess.log_bound hm hε) hC,
    le_mul_of_one_le_right hA (Real.one_le_rpow hm hε.le)]

/-- The constant may depend on the system and the positive exponent.
Hecke determinants and singular moduli may vary from point to point. -/
theorem flex_height (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, R.Fits u → R.Flex u → (∀ i, IsAlgebraic ℚ (u i)) →
      coordinateHeights u (C * (1 + (maxDegree u : ℝ)) ^ ε) := by
  have hm (u : Vec k) : 1 ≤ 1 + (maxDegree u : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  apply R.height_of_comparison R.Flex (fun u => (1 + (maxDegree u : ℝ)) ^ ε)
    (fun u => Real.one_le_rpow (hm u) hε.le)
  intro η hη
  obtain ⟨A, hA, ha⟩ := CM.singular_height_subpower ε hε
  obtain ⟨C, hC, hc⟩ := related_bound (k := k)
  obtain ⟨B, _, hb⟩ := log_error hC hε hη
  refine ⟨max A B, hA.trans (le_max_left ..), ?_⟩
  intro u hu halg K _ v hv M hM ht a
  let D := (1 + (maxDegree u : ℝ)) ^ ε
  have hD : 0 ≤ D := by unfold D; positivity
  have hh := hu a
  cases hj : R.partner a with
  | none =>
    rw [hj] at hh
    have hz := (ha _ hh).2.root (minpoly.irreducible (halg (R.pivot a)).isIntegral)
      (isRoot_of_eval (v (R.pivot a)) (by rw [hv]; exact minpoly.aeval ℚ _))
    have hk : absoluteHeight (v (R.pivot a)) ≤ A * D := hz.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (coord_le u (R.pivot a)) hε.le) hA)
    change absoluteHeight (v (R.pivot a)) ≤ 0 + (max A B * D + η * M)
    linarith only [hk, mul_le_mul_of_nonneg_right (le_max_left A B) hD, mul_nonneg hη.le hM]
  | some j =>
    rw [hj] at hh
    have h := hc u halg K v hv M ht (R.pivot a) j hh
    change absoluteHeight (v (R.pivot a)) ≤ absoluteHeight (v j) + (max A B * D + η * M)
    refine h.trans (add_le_add_right ((hb _ _ (hm u) hM).trans ?_) _)
    exact add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right A B) hD) _

end
end ZilberPink.Legendre.PowerSections.Recurrence

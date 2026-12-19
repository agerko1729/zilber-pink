import ZilberPink.Adjoint
import ZilberPink.MTQuotient

/-!
# Strictness of a quotient map on filtered Lie algebras

Interpolate the same cutoff in the adjoint weights of both
splittings. Conjugations by the source torus preserve its Lie
algebra. The intertwinings carry the cutoff to the target, so
a lift can be corrected by subtracting all weights below the
requested step without changing its image.
-/

namespace ZilberPink.Coordinates

open Set

variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {b : Fin s → ℤ} {C : Mat s}

/-- The Hodge filtration on endomorphisms. -/
def endFiltration (a : Fin r → ℤ) (B : Mat r) (m : ℤ) : Set (Mat r) :=
  {T | ∀ p, MapsTo T.mulVec (step a B p) (step a B (p + m))}

@[simp] theorem endFiltration_zero (a : Fin r → ℤ) (B : Mat r) :
    endFiltration a B 0 = parabolic a B := by
  simp only [endFiltration, add_zero]
  rfl

theorem mem_endFiltration_iff (hB : B.det ≠ 0) (m : ℤ) (T : Mat r) :
    T ∈ endFiltration a B m ↔ ∀ i j, a i < a j + m → sandwich B⁻¹ B T i j = 0 := by
  have hu := isUnit_iff_ne_zero.mpr hB
  constructor
  · intro h i j hij
    have hm := h (a j) (column_mem_step a B j)
    have hz := (mem_step_iff a B hu _ _).mp hm i (not_le_of_gt hij)
    rw [Matrix.mulVec_mulVec] at hz
    exact hz
  · rintro h p v ⟨u, hv, rfl⟩
    apply (mem_step_iff a B hu _ _).mpr
    intro i hi
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change ∑ j, sandwich B⁻¹ B T i j * u j = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : p ≤ a j
    · rw [h i j (by omega), zero_mul]
    · rw [hv j hj, mul_zero]

namespace MTQuotient

variable {P : MTQuotient r s} {G : Set (Mat r)} {H : Set (Mat s)}

theorem Compatible.l_adjointAction (h : P.Compatible w a B b C) {T : Mat r} (hT : P.Respects T)
    {z : ℂ} (hz : z ≠ 0) :
    P.l (adjointAction w a B z T) = adjointAction w b C z (P.l T) := by
  change P.l (torusOperator w a B z * T * torusOperator w a B z⁻¹) =
    torusOperator w b C z * P.l T * torusOperator w b C z⁻¹
  have ht := h.respects_torusOperator hz
  rw [P.l_mul (ht.mul hT), P.l_mul ht, h.l_torusOperator hz, h.l_torusOperator (inv_ne_zero hz)]

private def Cutoff {l : ℕ} (z c : Fin l → ℂ) (a : Fin r → ℤ) (m : ℤ) : Prop :=
  ∀ i j, ∑ t, c t * (z t / star (z t)) ^ (a i - a j) = if a i < a j + m then 1 else 0

private theorem exists_cutoff (a : Fin r → ℤ) (b : Fin s → ℤ) (m : ℤ) :
    ∃ (l : ℕ) (z c : Fin l → ℂ), (∀ t, z t ≠ 0) ∧ Cutoff z c a m ∧ Cutoff z c b m := by
  let d := Fin.append a b
  obtain ⟨W⟩ := exists_weights (Fin.append d (fun i => d i + m))
  let u := fun t => W.z t / star (W.z t)
  have hu (t) : u t ≠ 0 := div_ne_zero (W.valid _) (star_ne_zero.mpr (W.valid _))
  let c := fun t => W.c t * u t ^ (-m)
  have hc : Cutoff W.z c d m := by
    intro i j
    have h := W.cutoff (Fin.castAdd (r + s) i) (Fin.natAdd (r + s) j)
    simp only [Fin.append_left, Fin.append_right] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro t _
    change W.c t * u t ^ (-m) * u t ^ (d i - d j) = W.c t * u t ^ (d i - (d j + m))
    rw [mul_assoc, ← zpow_add₀ (hu t), show -m + (d i - d j) = d i - (d j + m) by omega]
  refine ⟨W.n, W.z, c, W.valid, fun i j => ?_, fun i j => ?_⟩
  · simpa only [d, Fin.append_left] using hc (Fin.castAdd s i) (Fin.castAdd s j)
  · simpa only [d, Fin.append_right] using hc (Fin.natAdd r i) (Fin.natAdd r j)

private noncomputable def keep {l : ℕ} (z c : Fin l → ℂ) (w : ℤ) (a : Fin r → ℤ) (B T : Mat r) : Mat r :=
  T - ∑ t, c t • adjointAction w a B (z t) T

private theorem keep_spec {l : ℕ} {z c : Fin l → ℂ} {m : ℤ} (hz : ∀ t, z t ≠ 0)
    (hc : Cutoff z c a m) (hB : B.det ≠ 0) (w : ℤ) (T : Mat r) :
    keep z c w a B T ∈ endFiltration a B m ∧
      (T ∈ endFiltration a B m → keep z c w a B T = T) := by
  have hu := isUnit_iff_ne_zero.mpr hB
  have he (i j) : sandwich B⁻¹ B (keep z c w a B T) i j =
      if a i < a j + m then 0 else sandwich B⁻¹ B T i j := by
    simp only [keep, map_sub, map_sum, map_smul, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, adjoint_entry w a B hu (hz _), ← mul_assoc, ← Finset.sum_mul, hc i j]
    split <;> simp
  refine ⟨(mem_endFiltration_iff hB m _).mpr (fun i j h => (he i j).trans (if_pos h)), fun hT => ?_⟩
  apply sandwich_inj hu
  ext i j
  rw [he]
  split
  · exact ((mem_endFiltration_iff hB m _).mp hT i j (by assumption)).symm
  · rfl

/-- Strictness at every index. Only the source group needs a
torus containment assumption. -/
theorem Compatible.strict_lie (h : P.Compatible w a B b C) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hG : RationalGroup G) (hT : hodgeTorus w a B ⊆ G) (hr : ∀ A ∈ lie G, P.Respects A) (m : ℤ) :
    P.l '' (lie G ∩ endFiltration a B m) = P.l '' lie G ∩ endFiltration b C m := by
  obtain ⟨l, z, c, hz, ha, hb⟩ := exists_cutoff a b m
  have he (T : Mat r) (ht : T ∈ lie G) :
      P.l (keep z c w a B T) = keep z c w b C (P.l T) := by
    simp only [keep, map_sub, map_sum, map_smul, h.l_adjointAction (hr T ht) (hz _)]
  have hm (T : Mat r) (ht : T ∈ lie G) : keep z c w a B T ∈ lie G := by
    refine (lieSpace hG).sub_mem ht ((lieSpace hG).sum_mem fun i _ => (lieSpace hG).smul_mem _ ?_)
    exact hG.sandwich_lie (hT (torusOperator_mem w a B hB (hz i)))
      (hT (torusOperator_mem w a B hB (inv_ne_zero (hz i))))
      (adjoint_one w a B (isUnit_iff_ne_zero.mpr hB) (hz i)) ht
  apply Subset.antisymm
  · rintro _ ⟨T, ⟨ht, hf⟩, rfl⟩
    refine ⟨⟨T, ht, rfl⟩, ?_⟩
    rw [← (keep_spec hz ha hB w T).2 hf, he T ht]
    exact (keep_spec hz hb hC w _).1
  · rintro _ ⟨⟨T, ht, rfl⟩, hf⟩
    exact ⟨_, ⟨hm T ht, (keep_spec hz ha hB w T).1⟩,
      (he T ht).trans ((keep_spec hz hb hC w _).2 hf)⟩

theorem Compatible.image_lie_parabolic (h : P.Compatible w a B b C) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hG : RationalGroup G) (hT : hodgeTorus w a B ⊆ G) (hr : ∀ A ∈ lie G, P.Respects A)
    (he : P.l '' lie G = lie H) :
    P.l '' (lie G ∩ parabolic a B) = lie H ∩ parabolic b C := by
  simpa only [endFiltration_zero, he] using h.strict_lie hB hC hG hT hr 0

theorem Compatible.map_lieSpace_parabolic (h : P.Compatible w a B b C) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hG : RationalGroup G) (hH : RationalGroup H) (hT : hodgeTorus w a B ⊆ G)
    (hr : ∀ A ∈ lie G, P.Respects A) (he : P.l '' lie G = lie H) :
    (lieSpace hG ⊓ parabolicSpace a B).map P.l = lieSpace hH ⊓ parabolicSpace b C :=
  SetLike.coe_injective (h.image_lie_parabolic hB hC hG hT hr he)

end MTQuotient
end ZilberPink.Coordinates

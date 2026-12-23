import ZilberPink.FilteredLie.Presentation

/-!
# Transport of Hodge gradings and Lie projectors
-/

/-!
## Recovering the grading from its action on the associated graded

The difference of two lifts vanishing on the associated graded
raises the filtration by one.
-/

namespace ZilberPink.Coordinates.GradingProjector

open Matrix EndHodge OrbitLoss
noncomputable section
variable {r : ℕ} {a : Fin r → ℤ} {B T : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem mem_raising_iff (hB : B.det ≠ 0) :
    T ∈ filtrationSpace a B (-1) ↔ T ∈ endFiltration a B 1 := by
  rw [mem_endFiltration_iff hB]
  exact ⟨fun h i j hij => h i j (by omega), fun h i j hij => h i j (by omega)⟩

end
end ZilberPink.Coordinates.GradingProjector

/-!
## Recovering the grading in a real subspace

Conjugation exchanges the projections to strictly positive and
strictly negative weights. The negative projection has kernel F⁰.
Thus for a real subspace R, equality of dim(R ∩ F¹) and codim_R(R ∩ F⁰)
forces the positive projection to preserve R. Subtracting the positive
part from a lift then recovers the grading in R.
-/

namespace ZilberPink.Coordinates.GradingProjector

open Matrix Module OrbitLoss
open private finrank_le_of_conj from ZilberPink.GradingOrbit
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B T : Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ} {R : Submodule ℂ (Mat r)}

private theorem positive_raises (W : Weights a) (hb : B.det ≠ 0) (X : Mat r) :
    positive w B W X ∈ filtrationSpace a B (-1) := by
  intro i j h
  exact (positive_entry w B W (isUnit_iff_ne_zero.mpr hb) X i j).trans (if_neg (by omega))

private theorem positive_fixes (W : Weights a) (hb : B.det ≠ 0)
    (hT : T ∈ filtrationSpace a B (-1)) : positive w B W T = T := by
  have hu := isUnit_iff_ne_zero.mpr hb
  apply sandwich_inj hu
  ext i j
  rw [positive_entry w B W hu]
  split_ifs with h
  · rfl
  · exact (hT i j (by omega)).symm

private theorem positive_contains (W : Weights a) (hb : B.det ≠ 0) :
    R ⊓ filtrationSpace a B (-1) ≤ R.map (positive w B W) :=
  fun X hx => ⟨X, hx.1, positive_fixes W hb hx.2⟩

private theorem positive_rank (W : Weights a) (hB : Polarized w a Q B)
    (hr : ∀ X ∈ R, X.map (starRingEnd ℂ) ∈ R) :
    (finrank ℂ (R.map (positive w B W)) : ℤ) = Filtered.rank (parabolicSpace a B) R := by
  have h : finrank ℂ (R.map (negative w B W)) = finrank ℂ (R.map (positive w B W)) := by
    have hc (X : Mat r) : (X.map (starRingEnd ℂ)).map (starRingEnd ℂ) = X := by ext; simp
    apply le_antisymm <;> apply finrank_le_of_conj
    · rintro _ ⟨X, hX, rfl⟩
      refine ⟨_, hr X hX, ?_⟩
      rw [positive_eq_conj W hB, hc]
    · rintro _ ⟨X, hX, rfl⟩
      refine ⟨_, hr X hX, ?_⟩
      rw [positive_eq_conj W hB, hc]
  have hn := Filtered.map_add_kernel (negative w B W) R
  rw [negative_ker W hB.basis, h] at hn
  unfold Filtered.rank
  omega

/-- A rational Lie algebra containing the grading is stable under the
Hodge torus. Its strict raising space has dimension equal to the flag rank. -/
theorem raising_rank_eq (hB : Polarized w a Q B) (hr : RationalSpace R)
    (hc : GradingLie.Closed R) (hg : grade w a B ∈ R) :
    (finrank ℂ ↥(R ⊓ filtrationSpace a B (-1)) : ℤ) = Filtered.rank (parabolicSpace a B) R := by
  obtain ⟨W⟩ := exists_weights a
  have he : R ⊓ filtrationSpace a B (-1) = R.map (positive w B W) := by
    refine le_antisymm (positive_contains W hB.basis) ?_
    rintro _ ⟨X, hX, rfl⟩
    refine ⟨?_, positive_raises W hB.basis X⟩
    rw [positive_apply]
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    have hm := GradingLie.point_normalizes hB.basis hr hc hg
      (torus_le_pointGroup w a B (torusOperator_mem w a B hB.basis (W.valid k)))
    have hh := hm.2 X hX
    change torusOperator w a B (W.z k) * X * (torusOperator w a B (W.z k))⁻¹ ∈ R at hh
    rw [torusOperator_inverse w a hB.basis (W.valid k)] at hh
    exact hh
  rw [he]
  exact positive_rank W hB (hr (starRingAut (R := ℂ)))

private theorem positive_grade (W : Weights a) (hb : B.det ≠ 0) :
    positive w B W (grade w a B) = 0 := by
  have hu := isUnit_iff_ne_zero.mpr hb
  apply sandwich_inj hu
  ext i j
  rw [positive_entry w B W hu, map_zero, Matrix.zero_apply]
  split_ifs with h
  · have hn : i ≠ j := by rintro rfl; omega
    change (B⁻¹ * grade w a B * B) i j = 0
    simp only [grade, mul_assoc, nonsing_inv_mul_cancel_left _ _ hu,
      nonsing_inv_mul _ hu, mul_one, diagonal_apply_ne _ hn]
  · rfl

/-- A real subspace with the indicated rank symmetry contains the
grading as soon as it contains a lift modulo F¹. -/
theorem recover_of_rank (hB : Polarized w a Q B) (hr : ∀ X ∈ R, X.map (starRingEnd ℂ) ∈ R)
    (he : (finrank ℂ ↥(R ⊓ filtrationSpace a B (-1)) : ℤ) = Filtered.rank (parabolicSpace a B) R)
    (hT : T ∈ R) (h₁ : T - grade w a B ∈ endFiltration a B 1) : grade w a B ∈ R := by
  obtain ⟨W⟩ := exists_weights a
  have hk := positive_rank W hB hr
  have eq : R ⊓ filtrationSpace a B (-1) = R.map (positive w B W) :=
    Submodule.eq_of_le_of_finrank_eq (positive_contains W hB.basis) (by omega)
  have hh := positive_fixes (w := w) W hB.basis ((mem_raising_iff hB.basis).mpr h₁)
  rw [map_sub, positive_grade W hB.basis, sub_zero] at hh
  have hm : positive w B W T ∈ R.map (positive w B W) := ⟨T, hT, rfl⟩
  rw [← eq, hh] at hm
  simpa only [sub_sub_cancel] using R.sub_mem hT hm.1

end
end ZilberPink.Coordinates.GradingProjector

/-!
## Semilinear changes of filtered marking

The Hodge grading is preserved modulo endomorphisms raising
the filtration. No commutation with complex conjugation is assumed.
-/

namespace ZilberPink.Coordinates.GradingProjector

open Matrix Set Function Module Descent FlagJets.Recenter
noncomputable section

variable {r : ℕ} {σ : ℂ ≃+* ℂ} {a : Fin r → ℤ} {B C E : Mat r}

private theorem step_image (hF : ∀ p, step a (E * B.map σ) p = step a C p) (p : ℤ) :
    step a C p = (fun v => E.mulVec (σ ∘ v)) '' step a B p := by
  rw [←hF, step_mul, step_map_equiv, image_image]

private theorem semi_vec (hE : E.det ≠ 0) (T : Mat r) (v : Vec r) :
    (E * T.map σ * E⁻¹).mulVec (E.mulVec (σ ∘ v)) = E.mulVec (σ ∘ T.mulVec v) := by
  rw [mulVec_mulVec, mul_assoc, E.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hE), mul_one, ←mulVec_mulVec]
  exact congrArg E.mulVec (funext fun i => (σ.toRingHom.map_mulVec T v i).symm)

theorem semilinear_filtered (hE : E.det ≠ 0) (hF : ∀ p, step a (E * B.map σ) p = step a C p)
    (m : ℤ) (T : Mat r) :
    T ∈ endFiltration a B m ↔ E * T.map σ * E⁻¹ ∈ endFiltration a C m := by
  constructor
  · intro h p v hv
    rw [step_image hF] at hv ⊢
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨T.mulVec u, h p hu, (semi_vec hE T u).symm⟩
  intro h p v hv
  have he := h p (show E.mulVec (σ ∘ v) ∈ step a C p by rw [step_image hF]; exact ⟨v, hv, rfl⟩)
  rw [semi_vec hE, step_image hF] at he
  obtain ⟨u, hu, he⟩ := he
  have ht := mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr hE)) he
  rwa [show u = T.mulVec v from funext fun i => σ.injective (congrFun ht i)] at hu

/-- On the p-th graded quotient the splitting operator acts by the integer 2p−w. -/
private theorem grade_mod (w : ℤ) (hB : B.det ≠ 0) (p : ℤ) {v : Vec r} (hv : v ∈ step a B p) :
    (grade w a B).mulVec v - ((2*p-w : ℤ) : ℂ) • v ∈ stepSpace a B (p+1) := by
  obtain ⟨u, hu, rfl⟩ := hv
  let D := diagonal (fun j => ((2 * a j - w : ℤ) : ℂ))
  refine ⟨D.mulVec u - ((2*p-w : ℤ) : ℂ) • u, ?_, ?_⟩
  · intro i hi
    change ¬ p + 1 ≤ a i at hi
    simp only [D, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
    by_cases he : p ≤ a i
    · rw [show a i = p by omega, sub_self]
    rw [hu i he, mul_zero, mul_zero, sub_self]
  rw [mulVec_sub, mulVec_smul, mulVec_mulVec, mulVec_mulVec, grade, mul_assoc,
    B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB), mul_one]

theorem semilinear_raises {w : ℤ} (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hE : E.det ≠ 0)
    (hF : ∀ p, step a (E * B.map σ) p = step a C p) :
    E * (grade w a B).map σ * E⁻¹ - grade w a C ∈ endFiltration a C 1 := by
  intro p v hv
  have hc := grade_mod w hC p hv
  rw [step_image hF] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  let k := 2*p-w
  have hb : E.mulVec (σ ∘ ((grade w a B).mulVec u - (k : ℂ) • u)) ∈ stepSpace a C (p+1) := by
    change _ ∈ step a C _
    rw [step_image hF]
    exact ⟨_, grade_mod w hB p hu, rfl⟩
  have he (t : Vec r) : σ ∘ (t - (k : ℂ) • u) = σ ∘ t - (k : ℂ) • (σ ∘ u) := by
    ext i; simp [smul_eq_mul]
  rw [he, mulVec_sub, mulVec_smul, ←semi_vec hE] at hb
  rw [Matrix.sub_mulVec]
  have ht := (stepSpace a C (p+1)).sub_mem hb hc
  rw [sub_sub_sub_cancel_right] at ht
  exact ht

variable {R S P Q : Submodule ℂ (Mat r)}

theorem semilinear_finrank (hE : E.det ≠ 0)
    (hR : (fun T : Mat r => E * T.map σ * E⁻¹) '' (R : Set (Mat r)) = S) :
    finrank ℂ S = finrank ℂ R := by
  let f : R →+ S := {
    toFun T := ⟨E * T.val.map σ * E⁻¹, hR.le ⟨_, T.property, rfl⟩⟩
    map_add' := by
      intro T U
      apply Subtype.ext
      change E * σ.toRingHom.mapMatrix (T.val + U.val) * E⁻¹ = _
      rw [map_add, mul_add, add_mul]
      rfl
    map_zero' := by
      apply Subtype.ext
      change E * σ.toRingHom.mapMatrix 0 * E⁻¹ = 0
      rw [map_zero, mul_zero, zero_mul] }
  have hi : Injective f := by
    intro T U he
    have hk := congrArg (fun H : S => E⁻¹ * H.val * E) he
    change E⁻¹ * (E * T.val.map σ * E⁻¹) * E = E⁻¹ * (E * U.val.map σ * E⁻¹) * E at hk
    simp only [mul_assoc, nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hE), mul_one,
      nonsing_inv_mul_cancel_left E _ (isUnit_iff_ne_zero.mpr hE)] at hk
    exact Subtype.ext (Matrix.ext fun i j => σ.injective (congrFun (congrFun hk i) j))
  have hs : Surjective f := by
    intro U
    obtain ⟨X, hX, he⟩ := hR.ge U.property
    exact ⟨⟨X, hX⟩, Subtype.ext he⟩
  let e := AddEquiv.ofBijective f ⟨hi, hs⟩
  apply congrArg Cardinal.toNat
  symm
  refine rank_eq_of_equiv_equiv σ e σ.bijective (fun t T => ?_)
  apply Subtype.ext
  change E * (t • T.val).map σ * E⁻¹ = σ t • (E * T.val.map σ * E⁻¹)
  have hh : (t • T.val).map σ = σ t • T.val.map σ := Matrix.ext fun i j => map_mul σ t (T.val i j)
  rw [hh, mul_smul_comm, smul_mul_assoc]

theorem semilinear_finrank_inf (hE : E.det ≠ 0)
    (hR : (fun T : Mat r => E * T.map σ * E⁻¹) '' (R : Set (Mat r)) = S)
    (hPQ : ∀ T, T ∈ P ↔ E * T.map σ * E⁻¹ ∈ Q) :
    finrank ℂ ↥(S ⊓ Q) = finrank ℂ ↥(R ⊓ P) := by
  apply semilinear_finrank (σ := σ) hE
  ext M
  constructor
  · rintro ⟨T, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨hR ▸ mem_image_of_mem _ h₁, (hPQ _).mp h₂⟩
  rintro ⟨h₁, h₂⟩
  obtain ⟨T, ht, rfl⟩ := hR.symm ▸ h₁
  exact ⟨T, ⟨ht, (hPQ _).mpr h₂⟩, rfl⟩

theorem semilinear_rank (hE : E.det ≠ 0) (hF : ∀ p, step a (E * B.map σ) p = step a C p)
    (hR : (fun T : Mat r => E * T.map σ * E⁻¹) '' (R : Set (Mat r)) = S) :
    Filtered.rank (parabolicSpace a C) S = Filtered.rank (parabolicSpace a B) R := by
  have hz (T : Mat r) : T ∈ parabolicSpace a B ↔ E*T.map σ*E⁻¹ ∈ parabolicSpace a C := by
    change T ∈ parabolic a B ↔ _ ∈ parabolic a C
    simpa only [endFiltration_zero] using semilinear_filtered hE hF 0 T
  rw [Filtered.rank, Filtered.rank, semilinear_finrank hE hR, semilinear_finrank_inf hE hR hz]

end
end ZilberPink.Coordinates.GradingProjector

/-!
## Transfer of the grading to a real target

The grading lifts the same operator on the associated graded at
both points. The source Lie algebra has opposite filtration
dimensions. These dimensions transfer even if the comparison does
not commute with complex conjugation.
-/

namespace ZilberPink.Coordinates.GradingProjector

open Matrix OrbitLoss Module
noncomputable section

variable {r : ℕ} {σ : ℂ ≃+* ℂ} {w : ℤ} {a : Fin r → ℤ} {B C E : Mat r}
    {Q Q' : Matrix (Fin r) (Fin r) ℚ} {R S : Submodule ℂ (Mat r)}

/-- Stability under complex conjugation suffices on the target. -/
theorem semilinear_grade (hB : Polarized w a Q B) (hC : Polarized w a Q' C)
    (hE : E.det ≠ 0) (hF : ∀ p, step a (E * B.map σ) p = step a C p)
    (hR : (fun T : Mat r => E * T.map σ * E⁻¹) '' (R : Set (Mat r)) = S)
    (hr : RationalSpace R) (hc : GradingLie.Closed R) (hg : grade w a B ∈ R)
    (hs : ∀ T ∈ S, T.map (starRingEnd ℂ) ∈ S) : grade w a C ∈ S := by
  have hi (T : Mat r) : T ∈ filtrationSpace a B (-1) ↔ E*T.map σ*E⁻¹ ∈ filtrationSpace a C (-1) := by
    rw [mem_raising_iff hB.basis, mem_raising_iff hC.basis]
    exact semilinear_filtered hE hF 1 T
  have he : (finrank ℂ ↥(S ⊓ filtrationSpace a C (-1)) : ℤ) = Filtered.rank (parabolicSpace a C) S := by
    rw [semilinear_finrank_inf hE hR hi, semilinear_rank hE hF hR]
    exact raising_rank_eq hB hr hc hg
  exact recover_of_rank hC hs he (hR.le ⟨_, hg, rfl⟩) (semilinear_raises hB.basis hC.basis hE hF)

end
end ZilberPink.Coordinates.GradingProjector

/-!
## Transport of point Lie projectors

A semilinear comparison between complex fibers need not preserve
their Betti lattices. The trace pairing on endomorphisms is
preserved by a linear change of basis. On the moving adjoint
this suffices to identify the transported matrix as the
polarization projector if it is rational.
-/

namespace ZilberPink.Coordinates.GradingProjector
open Matrix EndHodge
noncomputable section
variable {r : ℕ} {E : Mat r} {R : Submodule ℂ (Mat r)}

/-- Conjugate a rational subspace. The coefficient automorphism
has no effect on the source as a set. -/
def carried (E : Mat r) (R : Submodule ℂ (Mat r)) : Submodule ℂ (Mat r) :=
  R.map (sandwich E E⁻¹)

theorem carried_eq (h : RationalSpace R) (E : Mat r) (σ : ℂ ≃+* ℂ) :
    (fun T : Mat r => E * T.map σ * E⁻¹) '' (R : Set (Mat r)) = carried E R := by
  ext X
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T.map σ, h σ T hT, rfl⟩
  rintro ⟨T, hT, rfl⟩
  refine ⟨T.map σ.symm, h σ.symm T hT, ?_⟩
  have hm : (T.map σ.symm).map σ = T := by ext; simp
  exact congrArg (sandwich E E⁻¹) hm

theorem carried_closed (he : E.det ≠ 0) (hc : GradingLie.Closed R) :
    GradingLie.Closed (carried E R) := by
  rintro _ ⟨X, hx, rfl⟩ _ ⟨Y, hy, rfl⟩
  refine ⟨X * Y - Y * X, hc X hx Y hy, ?_⟩
  rw [map_sub]
  have h (A B : Mat r) : sandwich E E⁻¹ (A * B) = sandwich E E⁻¹ A * sandwich E E⁻¹ B := by
    change E * (A * B) * E⁻¹ = E * A * E⁻¹ * (E * B * E⁻¹)
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr he)]
  rw [h, h]

/-- Change of coordinates on endomorphisms of the endomorphism space. -/
def moved (E : Mat r) (P : Mat (r*r)) : Mat (r*r) :=
  action E * P * (action E)⁻¹

private theorem unpack_action (v : Vec (r*r)) :
    unpack ((action E).mulVec v) = sandwich E E⁻¹ (unpack v) :=
  unpack_mulVec _ _ _

private theorem moved_mul (he : E.det ≠ 0) (P : Mat (r*r)) :
    moved E P * action E = action E * P := by
  rw [moved, mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (action_det_ne he)), mul_one]

variable {Q : Matrix (Fin r) (Fin r) ℚ} (P : Projector (form Q) (subspace R))

theorem moved_lands (v : Vec (r*r)) :
    (moved E P.val).mulVec v ∈ subspace (carried E R) := by
  rw [moved, ←mulVec_mulVec, ←mulVec_mulVec, mem_subspace, unpack_action]
  exact ⟨_, P.lands ((action E)⁻¹.mulVec v), rfl⟩

theorem moved_fixes (he : E.det ≠ 0) (v : Vec (r*r)) (hv : v ∈ subspace (carried E R)) :
    (moved E P.val).mulVec v = v := by
  obtain ⟨X, hx, heq⟩ := hv
  have ha : (action E).mulVec (pack X) = v := by
    apply (unpackEquiv r).injective
    change unpack ((action E).mulVec (pack X)) = unpack v
    rwa [unpack_action, unpack_pack]
  have hb : pack X ∈ subspace R := by rwa [mem_subspace, unpack_pack]
  rw [←ha, mulVec_mulVec, moved_mul he, ←mulVec_mulVec, P.fixes _ hb]

variable {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    (h : Polarized w a Q B)
    (P₀ : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B h.basis))))

private theorem moved_trace (he : E.det ≠ 0) (v u : Vec (r*r)) :
    (unpack ((moved E P₀.val).mulVec v) * unpack u).trace =
    (unpack v * unpack ((moved E P₀.val).mulVec u)).trace := by
  let L := action E
  have hx (x : Vec (r*r)) : L.mulVec (L⁻¹.mulVec x) = x := by
    rw [mulVec_mulVec, mul_nonsing_inv L (isUnit_iff_ne_zero.mpr (action_det_ne he)), one_mulVec]
  have hh (x y : Vec (r*r)) :
      (unpack (L.mulVec x) * unpack (L.mulVec y)).trace = (unpack x * unpack y).trace := by
    unfold L
    rw [unpack_action, unpack_action]
    change (E * unpack x * E⁻¹ * (E * unpack y * E⁻¹)).trace = _
    have hu := isUnit_iff_ne_zero.mpr he
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ hu]
    rw [trace_mul_comm, mul_assoc, mul_assoc, nonsing_inv_mul _ hu, mul_one]
  have ht (x : Vec (r*r)) : (moved E P₀.val).mulVec x = L.mulVec (P₀.val.mulVec (L⁻¹.mulVec x)) := by
    rw [moved, ←mulVec_mulVec, ←mulVec_mulVec]
  have h₁ := hh (P₀.val.mulVec (L⁻¹.mulVec v)) (L⁻¹.mulVec u)
  have h₂ := hh (L⁻¹.mulVec v) (P₀.val.mulVec (L⁻¹.mulVec u))
  rw [←ht, hx] at h₁ h₂
  rw [h₁, h₂]
  simpa only [projectLie, pack_unpack] using
    projectLie_selfAdjoint h P₀ (unpack (L⁻¹.mulVec v)) (unpack (L⁻¹.mulVec u))

private theorem adj_of_trace {Q' : Matrix (Fin r) (Fin r) ℚ} {C : Mat r}
    (hc : Polarized w a Q' C) (T : Mat (r*r))
    (hs : ∀ v, (unpack (T.mulVec v)).transpose * Q'.map (algebraMap ℚ ℂ) =
       -(Q'.map (algebraMap ℚ ℂ) * unpack (T.mulVec v)))
    (ht : ∀ u v, (unpack (T.mulVec u) * unpack v).trace =
       (unpack u * unpack (T.mulVec v)).trace) : Adj (form Q') T := by
  let K := (form Q').map (algebraMap ℚ ℂ)
  have hv (v : Vec (r*r)) :
      (K * T).mulVec v = -pack (unpack (T.mulVec v)).transpose := by
    apply (unpackEquiv r).injective
    rw [map_neg]
    change unpack ((K * T).mulVec v) = -unpack (pack (unpack (T.mulVec v)).transpose)
    rw [←mulVec_mulVec, show K = action _ from form_map hc.nondegenerate, unpack_action, unpack_pack]
    change Q'.map (algebraMap ℚ ℂ) * unpack (T.mulVec v) * (Q'.map (algebraMap ℚ ℂ))⁻¹ = _
    rw [←neg_neg (Q'.map (algebraMap ℚ ℂ) * unpack (T.mulVec v)), ←hs v, neg_mul, mul_assoc, mul_nonsing_inv _ hc.form_unit, mul_one]
  have hh (u v : Vec (r*r)) :
      u ⬝ᵥ (K * T).mulVec v = -(unpack u * unpack (T.mulVec v)).trace := by
    rw [hv, dotProduct_neg, ←pack_trace, pack_unpack]
  have hm : K * T = (K * T).transpose := by
    ext i j
    have hw (u v : Vec (r*r)) : u ⬝ᵥ (K * T).mulVec v = v ⬝ᵥ (K * T).mulVec u := by
      rw [hh, hh, ←ht, trace_mul_comm]
    simpa using hw (Pi.single i 1) (Pi.single j 1)
  rw [transpose_mul, show K.transpose = K from symmetric (EndHodge.polarized hc)] at hm
  exact hm

theorem rational_of_cleared {T : Mat r} {m : ℤ} (hm : m ≠ 0)
    (hi : FixedSpan.Integral ((m:ℂ) • T)) (σ : ℂ ≃+* ℂ) : T.map σ = T := by
  ext i j
  obtain ⟨a, ha⟩ := hi i j
  change (a:ℂ) = (m:ℂ) * T i j at ha
  apply mul_left_cancel₀ (show (m:ℂ) ≠ 0 by exact_mod_cast hm)
  change (m:ℂ) * σ (T i j) = _
  exact (by simpa only [map_mul, map_intCast] using (congrArg σ ha.symm).trans ((map_intCast σ a).trans ha))

variable {Q' : Matrix (Fin r) (Fin r) ℚ} {C : Mat r}

include P in
theorem Projector.range_rational : RationalSpace R := by
  intro σ T ht
  have hg : P.val.mulVec (pack T) = pack T := P.fixes _ (by rwa [mem_subspace, unpack_pack])
  have hu : pack (T.map σ) = σ ∘ pack T := rfl
  have hh : P.val.mulVec (pack (T.map σ)) = pack (T.map σ) := by
    rw [hu, ←P.rational σ]
    ext i
    change (∑ j, σ (P.val i j) * σ (pack T j)) = σ (pack T i)
    simp only [←map_mul, ←map_sum]
    exact congrArg σ (congrFun hg i)
  simpa only [hh, mem_subspace, unpack_pack] using P.lands (pack (T.map σ))

/-- The transported point projector is the orthogonal projector onto
the transported Lie algebra if it is rational and the transported
space consists of infinitesimal isometries. -/
def pointTransport (he : E.det ≠ 0) (hc : Polarized w a Q' C)
    (hs : ∀ X ∈ carried E (lieSpace (rational_pointGroup w a B h.basis)),
      X.transpose * Q'.map (algebraMap ℚ ℂ) = -(Q'.map (algebraMap ℚ ℂ) * X))
    (hr : ∀ σ : ℂ ≃+* ℂ, (moved E P₀.val).map σ = moved E P₀.val) :
    Projector (form Q') (subspace (carried E (lieSpace (rational_pointGroup w a B h.basis)))) where
  val := moved E P₀.val
  rational := hr
  adj := adj_of_trace hc _ (fun v => hs _ (moved_lands P₀ v)) (moved_trace h P₀ he)
  lands := moved_lands P₀
  fixes := moved_fixes P₀ he

/-- Equality with any polarized projector onto the same skew
Lie subspace. The comparison need not preserve the polarization. -/
theorem moved_eq_of_skew (he : E.det ≠ 0) (hc : Polarized w a Q' C)
    (hs : ∀ X ∈ carried E (lieSpace (rational_pointGroup w a B h.basis)),
      X.transpose * Q'.map (algebraMap ℚ ℂ) = -(Q'.map (algebraMap ℚ ℂ) * X))
    (P' : Projector (form Q') (subspace (carried E (lieSpace (rational_pointGroup w a B h.basis))))) :
    moved E P₀.val = P'.val := by
  let K := (form Q').map (algebraMap ℚ ℂ)
  let X := moved E P₀.val
  have hx : K * X = X.transpose * K :=
    adj_of_trace hc X (fun v => hs _ (moved_lands P₀ v)) (moved_trace h P₀ he)
  have hy : K * P'.val = P'.val.transpose * K := P'.adj
  have h₁ : P'.val * X = X := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [←mulVec_mulVec]
    exact P'.fixes _ (moved_lands P₀ v)
  have h₂ : X * P'.val = P'.val := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [←mulVec_mulVec]
    exact moved_fixes P₀ he _ (P'.lands v)
  have hh : K * X = K * P'.val := by
    calc
      _ = K * (P'.val * X) := by rw [h₁]
      _ = (X * P'.val).transpose * K := by rw [←mul_assoc, hy, mul_assoc, hx, ←mul_assoc, transpose_mul]
      _ = _ := by rw [h₂, hy]
  have hf := congrArg (fun Y => K⁻¹ * Y) hh
  simpa only [←mul_assoc, nonsing_inv_mul K (EndHodge.polarized hc).form_unit, one_mul] using hf

end
end ZilberPink.Coordinates.GradingProjector

/-!
## Lie algebras at conjugate points of the moving adjoint

These are inner derivations of the same marked bracket.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit
open Matrix Fuchsian.SpinSquare.Dimension
noncomputable section
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
    (D : V.MonodromySplit A.smooth z)
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ

theorem moving_point_inner (x : A.X) : (U).pointLieSpace x ≤ (J).range := by
  have hb := (U).polarized x x ((U).covers x)
  have he : pointGroup (U).weight (U).label ((U).H x x) ⊆ D.E.bracketGroup := by
    apply pointGroup_le _ _ _ D.E.rational_bracketGroup
    rintro T ⟨t, ht, hT⟩
    rw [(torusOperator_iff _ _ _ hb.basis t T).mpr hT]
    exact torus_bracket (A := A) D ((U).covers x) ht
  rw [D.adjointMap_range]
  exact fun T hT => D.lie_bracketGroup_le
    (lieSpace_mono _ D.E.rational_bracketGroup he hT)

theorem moving_inner_skew (x : A.X) {T : Mat D.s} (hT : T ∈ (J).range) :
    T.transpose * ((U).Q x).map (algebraMap ℚ ℂ) = -(((U).Q x).map (algebraMap ℚ ℂ) * T) := by
  rw [D.adjointMap_range] at hT
  exact (U).genericLie_skew z rfl ((U).lie_algebraicMonodromy_le A.smooth z hT)

variable {E : Mat D.s} {σ : ℂ ≃+* ℂ}

/-- A semilinear intertwiner sends inner derivations to inner derivations. -/
theorem semilinear_inner (he : E.det ≠ 0)
    (hj : ∀ u v, E.mulVec (σ ∘ ((J) u).mulVec v) =
      ((J) (E.mulVec (σ ∘ u))).mulVec (E.mulVec (σ ∘ v)))
    {X : Mat D.s} (hx : X ∈ (J).range) : E * X.map σ * E⁻¹ ∈ (J).range := by
  obtain ⟨u, rfl⟩ := hx
  refine ⟨E.mulVec (σ ∘ u), ?_⟩
  have hm (v : Vec D.s) : σ ∘ ((J) u).mulVec v = (((J) u).map σ).mulVec (σ ∘ v) := by
    ext i
    simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
  have hh : E * ((J) u).map σ = (J) (E.mulVec (σ ∘ u)) * E := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    have hv : σ ∘ (σ.symm ∘ v) = v := by ext; simp
    simpa only [hm, hv, mulVec_mulVec] using hj u (σ.symm ∘ v)
  rw [hh, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he), mul_one]

end
end ZilberPink.Coordinates.Variation.MonodromySplit

/-!
## From a semilinear change of filtration to a rational certificate

The transported Lie space must be rational in the target Betti
marking. Reality alone entails inclusion of the actual grading.
Rationality then bounds the point orbit rank and makes the
orthogonal projector a rational matrix.
-/

namespace ZilberPink.Coordinates.GradingProjector
open Matrix EndHodge
noncomputable section
variable {r : ℕ} {B : ModelObj} {V : Variation B.M r} {x y : B.X}
    {E : Mat r} {σ : ℂ ≃+* ℂ}

/-- The transported grading can differ from the actual grading.
The transported point Lie algebra contains the latter if real. -/
theorem carried_grade (he : E.det ≠ 0)
    (hf : ∀ p, step V.label (E * (V.H x x).map σ) p = step V.label (V.H y y) p)
    (hs : ∀ X ∈ carried E (V.pointLieSpace x),
      X.map (starRingEnd ℂ) ∈ carried E (V.pointLieSpace x)) :
    GradingLie.fiber V y ∈ carried E (V.pointLieSpace x) := by
  have hb := V.polarized x x (V.covers x)
  have hr : RationalSpace (V.pointLieSpace x) := GradingLie.rational_lie _
  exact semilinear_grade hb (V.polarized y y (V.covers y)) he hf (carried_eq hr E σ)
    hr (GradingLie.closed_lie _) (grade_mem_lie _ _ _ hb.basis) hs

theorem carried_rank (he : E.det ≠ 0)
    (hf : ∀ p, step V.label (E * (V.H x x).map σ) p = step V.label (V.H y y) p) :
    Filtered.rank (parabolicSpace V.label (V.H y y)) (carried E (V.pointLieSpace x)) =
      V.pointOrbitRank x := by
  have hr : RationalSpace (V.pointLieSpace x) := GradingLie.rational_lie _
  exact semilinear_rank he hf (carried_eq hr E σ)

/-- Rationality of the transported point Lie algebra gives
one-sided control of the point Hodge domain dimension. -/
theorem pointRank_le_of_carried (he : E.det ≠ 0)
    (hf : ∀ p, step V.label (E * (V.H x x).map σ) p = step V.label (V.H y y) p)
    (hr : RationalSpace (carried E (V.pointLieSpace x))) :
    V.pointOrbitRank y ≤ V.pointOrbitRank x := by
  rw [←carried_rank (B := B) he hf]
  exact GradingLie.rank_le (V.polarized y y (V.covers y)).basis hr
    (carried_closed he (GradingLie.closed_lie _))
    (carried_grade (B := B) he hf (hr (starRingAut (R := ℂ))))

variable {W : Variation B.M r} {z : B.X} (D : W.MonodromySplit B.smooth z)
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ
variable {u v : B.X} {L : Mat D.s} (he : L.det ≠ 0)
    (hj : ∀ u v : Vec D.s, L.mulVec (σ ∘ (D.E.adjointMap ℂ u).mulVec v) =
      (D.E.adjointMap ℂ (L.mulVec (σ ∘ u))).mulVec (L.mulVec (σ ∘ v)))
    (hf : ∀ m, step D.moving.variation.label (L * (D.moving.variation.H u u).map σ) m = step D.moving.variation.label (D.moving.variation.H v v) m)
local notation "S" => carried L (D.moving.variation.pointLieSpace u)

include he hj in
private theorem carried_skew {X : Mat D.s} (hX : X ∈ S) :
    X.transpose * (D.moving.variation.Q v).map (algebraMap ℚ ℂ) = -((D.moving.variation.Q v).map (algebraMap ℚ ℂ) * X) := by
  have hr : RationalSpace (D.moving.variation.pointLieSpace u) := GradingLie.rational_lie _
  obtain ⟨A, hA, rfl⟩ := (carried_eq hr L σ).ge hX
  apply D.moving_inner_skew (A := B) v
  exact D.semilinear_inner (A := B) he hj
    (D.moving_point_inner (A := B) u hA)

variable (P : Projector (form (D.moving.variation.Q u)) (subspace (D.moving.variation.pointLieSpace u)))

include he hj hf in
/-- Any nonzero integer clearing the transported point projector
gives a grading certificate at the conjugate point with source rank. -/
theorem certified_conjugate {m : ℤ} (hm : m ≠ 0)
    (hi : FixedSpan.Integral ((m:ℂ) • moved L P.val)) :
    Cert (M := B) U v m.natAbs (D.moving.variation.pointOrbitRank u) := by
  let C : Projector (form (D.moving.variation.Q v)) (subspace S) :=
    pointTransport (D.moving.variation.polarized u u (D.moving.variation.covers u)) P he (D.moving.variation.polarized v v (D.moving.variation.covers v))
      (fun _ h => carried_skew (B := B) D he hj h) (rational_of_cleared hm hi)
  refine ⟨S, C, C.range_rational, carried_closed he (GradingLie.closed_lie _),
    carried_grade (B := B) he hf (C.range_rational (starRingAut (R := ℂ))), ?_, m, hm, le_rfl, hi⟩
  exact (carried_rank (B := B) he hf).le

include he hj hf in
/-- No rationality of the comparison matrix itself is needed.
The exact obstruction to clearing the projector at a given
conjugate is rationality of the transported Lie space. -/
theorem carried_rational_iff :
    RationalSpace S ↔ ∃ m : ℤ, m ≠ 0 ∧ FixedSpan.Integral ((m:ℂ) • moved L P.val) := by
  have hu := (U).polarized u u ((U).covers u)
  have hw := (U).polarized v v ((U).covers v)
  constructor
  · intro hr
    obtain ⟨C, _⟩ := exists_projector_lie hw hr (carried_closed he (GradingLie.closed_lie _))
      (carried_grade (B := B) he hf (hr (starRingAut (R := ℂ))))
    rw [moved_eq_of_skew hu P he hw (fun _ h => carried_skew (B := B) D he hj h) C]
    exact C.clears
  rintro ⟨m, hm, hi⟩
  exact (pointTransport hu P he hw (fun _ h => carried_skew (B := B) D he hj h)
    (rational_of_cleared hm hi)).range_rational

end
end ZilberPink.Coordinates.GradingProjector

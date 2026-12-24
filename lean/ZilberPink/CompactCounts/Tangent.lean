import ZilberPink.BKUAnchorCentralizerRank
import ZilberPink.PeriodBounds.Witnesses

/-! # Representatives of flag directions in negative grading weights -/

namespace ZilberPink.Coordinates.GradeProjection

open Matrix Module HorizontalDimension
open private lowerTest lower_bounds roots from ZilberPink.PeriodBounds.Witnesses
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {H X Y Z : Mat r} {N : Submodule ℂ (Mat r)}

def negative (w : ℤ) (a : Fin r → ℤ) (H : Mat r) : Submodule ℂ (Mat r) :=
  (lowerTest w a H).ker

theorem negative_rank_le (w : ℤ) (a : Fin r → ℤ) (hh : H.det ≠ 0) (N : Submodule ℂ (Mat r)) :
    (finrank ℂ ↥(N ⊓ negative w a H) : ℤ) ≤ Filtered.rank (parabolicSpace a H) N :=
  (lower_bounds w a hh N).1

theorem negative_inf_parabolic (w : ℤ) (a : Fin r → ℤ) (hh : H.det ≠ 0) :
    negative w a H ⊓ parabolicSpace a H = ⊥ := by
  have h := negative_rank_le w a hh (parabolicSpace a H)
  rw [Filtered.rank_eq_zero_of_le le_rfl, inf_comm] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem bracket_mem_negative (hx : X ∈ negative w a H) :
    bracket (grade w a H) X ∈ negative w a H := by
  let G := grade w a H
  have h (s : List ℤ) : roots G s (bracket G X) = bracket G (roots G s X) := by
    induction s with
    | nil => rfl
    | cons k s ih =>
      simp only [roots, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, ih, map_sub, map_smul]
  exact (h _).trans ((congrArg (bracket G) hx).trans (map_zero _))

theorem bracket_mem_parabolic_iff (w : ℤ) (a : Fin r → ℤ) (hh : H.det ≠ 0) (X : Mat r) :
    bracket (grade w a H) X ∈ parabolicSpace a H ↔ X ∈ parabolicSpace a H := by
  rw [← OrbitLoss.filtrationSpace_zero a hh]
  change (∀ i j, a i + 0 < a j → sandwich H⁻¹ H (bracket (grade w a H) X) i j = 0) ↔
    ∀ i j, a i + 0 < a j → sandwich H⁻¹ H X i j = 0
  simp only [bracket_coord w a hh, mul_eq_zero, Int.cast_eq_zero, add_zero]
  exact ⟨fun h i j hij => (h i j hij).resolve_left (by omega), fun h i j hij => .inr (h i j hij)⟩

private theorem negative_split (hh : H.det ≠ 0) (hN : Normalizes N (grade w a H)) :
    (N ⊓ negative w a H) ⊔ (N ⊓ parabolicSpace a H) = N := by
  apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (N ⊓ negative w a H) (N ⊓ parabolicSpace a H)
  have hd : (N ⊓ negative w a H) ⊓ (N ⊓ parabolicSpace a H) = ⊥ :=
    bot_unique ((inf_le_inf inf_le_right inf_le_right).trans_eq (negative_inf_parabolic w a hh))
  rw [hd, finrank_bot] at h
  have hr : Filtered.rank (parabolicSpace a H) N ≤ (finrank ℂ ↥(N ⊓ negative w a H) : ℤ) :=
    (lower_bounds w a hh N).2 hN
  unfold Filtered.rank at hr
  omega

theorem negative_mem_of_sub (hh : H.det ≠ 0) (hN : Normalizes N (grade w a H))
    (hx : X ∈ negative w a H) (he : X - Z ∈ parabolicSpace a H) (hz : Z ∈ N) : X ∈ N := by
  rw [← negative_split hh hN] at hz
  obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.mp hz
  have hf := (parabolicSpace a H).add_mem he hB.2
  rw [sub_add_eq_sub_sub, sub_add_cancel] at hf
  have heq : X - A ∈ negative w a H ⊓ parabolicSpace a H :=
    ⟨(negative w a H).sub_mem hx hA.2, hf⟩
  rw [negative_inf_parabolic w a hh, Submodule.mem_bot, sub_eq_zero] at heq
  exact heq.symm ▸ hA.1

/-- The commutator is invertible on the negative part of a stable space. -/
theorem exists_negative_of_bracket (hh : H.det ≠ 0) (hN : Normalizes N (grade w a H))
    (hy : bracket (grade w a H) Y ∈ N) :
    ∃ X ∈ N ⊓ negative w a H, X - Y ∈ parabolicSpace a H := by
  let U := N ⊓ negative w a H
  let A := bracket (grade w a H)
  let T : U →ₗ[ℂ] U := A.restrict (fun X hx => ⟨hN X hx.1, bracket_mem_negative hx.2⟩)
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro X hx
    have hz : A X = 0 := congrArg Subtype.val hx
    have hf := (bracket_mem_parabolic_iff w a hh X).mp (hz.symm ▸ (parabolicSpace a H).zero_mem)
    have he : X.val ∈ negative w a H ⊓ parabolicSpace a H := ⟨X.property.2, hf⟩
    rw [negative_inf_parabolic w a hh] at he
    exact Subtype.ext he
  rw [← negative_split hh hN] at hy
  obtain ⟨Z, hZ, W, hW, he⟩ := Submodule.mem_sup.mp hy
  obtain ⟨X, hX⟩ := LinearMap.surjective_of_injective hi ⟨Z, hZ⟩
  refine ⟨X, X.property, (bracket_mem_parabolic_iff w a hh _).mp ?_⟩
  rw [map_sub, show bracket (grade w a H) X = Z from congrArg Subtype.val hX, ← he,
    sub_add_eq_sub_sub, sub_self, zero_sub]
  exact (parabolicSpace a H).neg_mem hW.2

end
end ZilberPink.Coordinates.GradeProjection

/-!
## Differentiating a projected grading

In the moving frame, the entries below the flag blocks vanish.
Differentiating those entries gives a relation modulo the parabolic.
-/

namespace ZilberPink.Coordinates.GradeProjection

open ArithmeticDerivation
open private diagonal_fixed from ZilberPink.PointBounds.FlagRank
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {H X : Mat r}
  {Q : Mat r →ₗ[ℂ] Mat r} (δ : ArithmeticDerivation)

/-- The sign corresponds to taking the bracket with the grading on the left. -/
theorem grade_derivative (hh : H.det ≠ 0) :
    bracket (grade w a H) (-(δ.mat H * H⁻¹)) = δ.mat (grade w a H) := by
  let D := Matrix.diagonal (fun i => ((2 * a i - w : ℤ) : ℂ))
  have hD : δ.mat D = 0 := diagonal_fixed δ w a
  have hu := isUnit_iff_ne_zero.mpr hh
  change H * D * H⁻¹ * (-(δ.mat H * H⁻¹)) - (-(δ.mat H * H⁻¹)) * (H * D * H⁻¹) =
    δ.mat (H * D * H⁻¹)
  rw [δ.mat_mul, δ.mat_mul, hD, δ.mat_inv hh]
  simp only [mul_zero, add_zero, mul_neg, neg_mul, mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  abel

/-- Differentiate the vanishing entries of the conjugate in the flag frame. -/
theorem parabolic_derivative (hh : H.det ≠ 0) (hx : X ∈ parabolicSpace a H) :
    δ.mat X - bracket X (-(δ.mat H * H⁻¹)) ∈ parabolicSpace a H := by
  have hu := isUnit_iff_ne_zero.mpr hh
  let Y := -(δ.mat H * H⁻¹)
  have he : H⁻¹ * (δ.mat X - bracket X Y) * H = δ.mat (H⁻¹ * X * H) := by
    change H⁻¹ * (δ.mat X - (X * Y - Y * X)) * H = _
    rw [δ.mat_mul, δ.mat_mul, δ.mat_inv hh]
    simp only [Y, mul_sub, sub_mul, add_mul, mul_neg, neg_mul, mul_assoc,
      H.nonsing_inv_mul hu, mul_one]
    abel
  have hz := (lowerCoordinates_eq_zero_iff a H X hu).mpr hx
  apply (lowerCoordinates_eq_zero_iff a H _ hu).mp
  funext ij
  have ht := congrFun hz ij
  change (H⁻¹ * X * H) ij.val.1 ij.val.2 = 0 at ht
  change (H⁻¹ * (δ.mat X - bracket X Y) * H) ij.val.1 ij.val.2 = 0
  rw [he, mat, ht, map_zero]

theorem projected_velocity (hh : H.det ≠ 0) (hQ : ∀ T, δ.mat (Q T) = Q (δ.mat T))
    (hg : Q (grade w a H) ∈ parabolicSpace a H) :
    let Y := -(δ.mat H * H⁻¹)
    Q (bracket (grade w a H) Y) - bracket (Q (grade w a H)) Y ∈ parabolicSpace a H := by
  have h := parabolic_derivative δ hh hg
  rw [hQ, ← grade_derivative δ hh] at h
  exact h

private theorem parabolic_bracket {S T : Mat r}
    (hS : S ∈ parabolicSpace a H) (hT : T ∈ parabolicSpace a H) :
    bracket S T ∈ parabolicSpace a H := by
  have hmul {A B : Mat r} (hA : A ∈ parabolicSpace a H) (hB : B ∈ parabolicSpace a H) :
      A * B ∈ parabolicSpace a H := by
    intro p v hv
    rw [← Matrix.mulVec_mulVec]
    exact hA p _ (hB p v hv)
  exact (parabolicSpace a H).sub_mem (hmul hS hT) (hmul hT hS)

/-- A map preserving the parabolic gives the same relation for any
representative of the tangent vector modulo the parabolic. -/
theorem projected_tangent (hh : H.det ≠ 0) (hQ : ∀ T, δ.mat (Q T) = Q (δ.mat T))
    (hg : Q (grade w a H) ∈ parabolicSpace a H)
    (hF : ∀ T ∈ parabolicSpace a H, Q T ∈ parabolicSpace a H)
    (hx : X - (-(δ.mat H * H⁻¹)) ∈ parabolicSpace a H) :
    Q (bracket (grade w a H) X) - bracket (Q (grade w a H)) X ∈ parabolicSpace a H := by
  let G := grade w a H
  let F := parabolicSpace a H
  let Y := -(δ.mat H * H⁻¹)
  let L := Q.comp (bracket G) - bracket (Q G)
  have hG : G ∈ F := EndHodge.parabolic_of_commute_grade hh G rfl
  have hy : L Y ∈ F := projected_velocity δ hh hQ hg
  have ht : L (X - Y) ∈ F := F.sub_mem (hF _ (parabolic_bracket hG hx)) (parabolic_bracket hg hx)
  change L X ∈ F
  rw [← sub_add_cancel X Y, map_add]
  exact F.add_mem ht hy

end
end ZilberPink.Coordinates.GradeProjection

/-!
## Infinitesimal equations for a projector preserving the flag parabolic

The rank test is polynomial in the grading and the projector.
In particular its kernel can only grow at a limit.
-/

namespace ZilberPink.Coordinates.GradeProjection

open Matrix Module Filter EndHodge HorizontalDimension
open scoped Topology Matrix.Norms.Elementwise
open private roots roots_zero_entry weights mem_weights eventually_kernel_le
  from ZilberPink.PeriodBounds.Witnesses

noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {H : Mat r}

def action (P : Mat (r*r)) : Mat r →ₗ[ℂ] Mat r :=
  (unpackEquiv r).toLinearMap.comp (P.mulVecLin.comp (unpackEquiv r).symm.toLinearMap)

theorem mem_fixed_iff (P : Mat (r*r)) (X : Mat r) :
    X ∈ fixedSpace P ↔ action P X = X := by
  rw [mem_fixedSpace]
  exact (unpackEquiv r).eq_symm_apply

theorem action_mem (P : Mat (r*r)) (hi : P * P = P) (X : Mat r) :
    action P X ∈ fixedSpace P := by
  rw [mem_fixedSpace]
  change P.mulVec (pack (unpack (P.mulVec (pack X)))) = pack (unpack (P.mulVec (pack X)))
  rw [pack_unpack, mulVec_mulVec, hi]

theorem derivative_action (P : Mat (r*r)) (δ : ArithmeticDerivation) (hp : δ.mat P = 0)
    (X : Mat r) : δ.mat (action P X) = action P (δ.mat X) := by
  ext i j
  change δ (∑ k, P (Segre.index i j) k * pack X k) = ∑ k, P (Segre.index i j) k * pack (δ.mat X) k
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hk : δ (P (Segre.index i j) k) = 0 := congrFun (congrFun hp (Segre.index i j)) k
  simp only [δ.leibniz, hk, smul_eq_mul, mul_zero, add_zero]
  rfl

private theorem upper_iff (hh : H.det ≠ 0) (X : Mat r) :
    roots (grade w a H) (weights a (0 ≤ ·)) X = 0 ↔ X ∈ parabolicSpace a H := by
  have hz (Y : Mat r) : Y = 0 ↔ ∀ i j, sandwich H⁻¹ H Y i j = 0 := by
    refine ⟨fun e => by simp [e], fun h => sandwich_inj (isUnit_iff_ne_zero.mpr hh) ?_⟩
    ext i j
    simpa using h i j
  rw [hz, ← OrbitLoss.filtrationSpace_zero a hh]
  change (∀ i j, _ = 0) ↔ ∀ i j, a i + 0 < a j → sandwich H⁻¹ H X i j = 0
  simp only [roots_zero_entry hh, mem_weights, add_zero,
    show ∀ i j, 0 ≤ 2 * (a i - a j) ↔ ¬ a i < a j from fun i j => by omega,
    or_iff_not_imp_left, not_not]

private def preserveTest (a : Fin r → ℤ) (G : Mat r) (P : Mat (r*r)) :=
  (roots G (weights a (· < 0))).prod
    ((roots G (weights a (0 ≤ ·))).comp ((action P).comp (bracket G) - bracket (action P G)))

def tangent (N : Submodule ℂ (Mat r)) (a : Fin r → ℤ) (G : Mat r) (P : Mat (r*r)) :=
  N ⊓ (preserveTest a G P).ker

theorem mem_tangent (hh : H.det ≠ 0) {P : Mat (r*r)} {N : Submodule ℂ (Mat r)} {X : Mat r} :
    X ∈ tangent N a (grade w a H) P ↔ X ∈ N ∧ X ∈ negative w a H ∧
      action P (bracket (grade w a H) X) - bracket (action P (grade w a H)) X ∈ parabolicSpace a H := by
  rw [tangent, preserveTest, LinearMap.ker_prod]
  change (_ ∧ _ ∧ roots (grade w a H) (weights a (0 ≤ ·)) _ = 0) ↔ _
  rw [upper_iff hh]
  rfl

theorem tangent_rank (hh : H.det ≠ 0) {P : Mat (r*r)} (N : Submodule ℂ (Mat r))
    (hi : P * P = P) (hg : grade w a H ∈ fixedSpace P)
    (hP : Normalizes (fixedSpace P) (grade w a H)) :
    (finrank ℂ (tangent N a (grade w a H) P) : ℤ) ≤
      Filtered.rank (parabolicSpace a H) (fixedSpace P ⊓ N) := by
  have hs : tangent N a (grade w a H) P ≤ (fixedSpace P ⊓ N) ⊓ negative w a H := by
    intro X hx
    obtain ⟨hn, hu, ht⟩ := (mem_tangent hh).mp hx
    rw [(mem_fixed_iff _ _).mp hg] at ht
    have he := (parabolicSpace a H).neg_mem ht
    rw [neg_sub] at he
    have hb := negative_mem_of_sub hh hP (bracket_mem_negative hu) he (action_mem P hi _)
    obtain ⟨Y,hy,hf⟩ := exists_negative_of_bracket hh hP hb
    have hf' := (parabolicSpace a H).neg_mem hf
    rw [neg_sub] at hf'
    exact ⟨⟨negative_mem_of_sub hh hP hu hf' hy.1, hn⟩, hu⟩
  exact (Int.ofNat_le.mpr (Submodule.finrank_mono hs)).trans (negative_rank_le w a hh _)

private theorem cont_roots {J : Type*} [TopologicalSpace J] (s : List ℤ)
    {D X : J → Mat r} (h : Continuous D) (hx : Continuous X) : Continuous (fun t => roots (D t) s (X t)) := by
  induction s with
  | nil => exact hx
  | cons k s ih => exact ((h.mul ih).sub (ih.mul h)).sub (ih.const_smul (k : ℂ))

private theorem cont_action {J : Type*} [TopologicalSpace J] {P : J → Mat (r*r)} {X : J → Mat r}
    (h : Continuous P) (hx : Continuous X) : Continuous (fun t => action (P t) (X t)) :=
  (unpackEquiv r).toLinearMap.continuous_of_finiteDimensional.comp
    (h.matrix_mulVec ((unpackEquiv r).symm.toLinearMap.continuous_of_finiteDimensional.comp hx))

theorem tangent_le {I : Type*} {l : Filter I} (N : Submodule ℂ (Mat r)) (a : Fin r → ℤ)
    {G : I → Mat r} {P : I → Mat (r*r)} {G₀ : Mat r} {P₀ : Mat (r*r)}
    (hg : Tendsto G l (𝓝 G₀)) (hp : Tendsto P l (𝓝 P₀)) :
    ∀ᶠ t in l, finrank ℂ (tangent N a (G t) (P t)) ≤ finrank ℂ (tangent N a G₀ P₀) := by
  apply eventually_kernel_le N
  intro X
  have h : Continuous (fun t : Mat r × Mat (r*r) => preserveTest a t.1 t.2 X) := by
    have hb {f : Mat r × Mat (r*r) → Mat r} (h : Continuous f) : Continuous (fun t => bracket (f t) X) :=
      (h.mul continuous_const).sub (continuous_const.mul h)
    exact (cont_roots _ continuous_fst continuous_const).prodMk (cont_roots _ continuous_fst
      ((cont_action continuous_snd (hb continuous_fst)).sub (hb (cont_action continuous_snd continuous_fst))))
  exact h.continuousAt.tendsto.comp (hg.prodMk_nhds hp)

end
end ZilberPink.Coordinates.GradeProjection

/-! ## Flag directions with prescribed parabolic incidence -/

namespace ZilberPink.Coordinates.GradeProjection
open ArithmeticDerivation EndHodge Module Set HorizontalDimension

noncomputable section

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {H B R : Mat r} {P : Mat (r*r)}
  {N : Submodule ℂ (Mat r)} {A : Set ℂ} {L : Mat r →ₗ[ℂ] Vec k}

def Preserves (P : Mat (r*r)) (a : Fin r → ℤ) (H : Mat r) : Prop :=
  ∀ X ∈ parabolicSpace a H, action P X ∈ parabolicSpace a H

theorem derivative_mem_tangent (δ : ArithmeticDerivation)
    (hh : H.det ≠ 0) (hN : Normalizes N (grade w a H)) (hp : δ.mat P = 0)
    (hP : Preserves P a H) (hd : δ.mat (grade w a H) ∈ N) :
    δ.mat (grade w a H) ∈ (tangent N a (grade w a H) P).map (bracket (grade w a H)) ⊔
      parabolicSpace a H := by
  let G := grade w a H
  let F := parabolicSpace a H
  let Y := -(δ.mat H * H⁻¹)
  have hG : G ∈ F := parabolic_of_commute_grade hh G rfl
  have he : bracket G Y = δ.mat G := grade_derivative δ hh
  obtain ⟨X,hx,hf⟩ := exists_negative_of_bracket hh hN (he.symm ▸ hd)
  have ht : X ∈ tangent N a G P := (mem_tangent hh).mpr
    ⟨hx.1,hx.2,projected_tangent δ hh (derivative_action P δ hp) (hP _ hG) hP hf⟩
  have ha : δ.mat G - bracket G X ∈ F := by
    rw [← he, ← map_sub, ← neg_sub X Y]
    exact parabolic_bracket hG (F.neg_mem hf)
  exact Submodule.mem_sup.mpr ⟨bracket G X, ⟨X,ht,rfl⟩, _, ha, by abel⟩

theorem directions_le (hb : B.det ≠ 0) (hh : H.det ≠ 0) (hr : R.det ≠ 0)
    (hl : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (he : ∀ l, step a H l = step a (B * R⁻¹) l)
    (hA : FlagGerm.constants B L ⊆ A) (hD : FlagGerm.coefficients N ⊆ A)
    (hN : Normalizes N (grade w a H)) (hp : range (pack P) ⊆ A)
    (hP : Preserves P a H) (hd : grade w a H - grade w a B ∈ N) :
    finrank ℂ (directions A (L (grade w a (B * R⁻¹) - grade w a B))) ≤
      finrank ℂ (tangent N a (grade w a H) P) := by
  let F := parabolicSpace a H
  let U := tangent N a (grade w a H) P
  let K := U.map (bracket (grade w a H))
  have hK (δ : ArithmeticDerivation) (hδ : δ ∈ fixing A) : δ.mat (grade w a H) ∈ K ⊔ F := by
    have hB : δ.mat B = 0 := by
      ext i j
      exact hδ _ (hA (.inl ⟨(i,j),rfl⟩))
    have hp' : δ.mat P = 0 := by
      ext i j
      exact hδ _ (hp ⟨Segre.index i j,pack_index P i j⟩)
    have ht := FlagGerm.derivative_mem N hD hδ hd
    rw [δ.mat_sub,FlagGerm.fixed_grade δ hb hB,sub_zero] at ht
    exact derivative_mem_tangent δ hh hN hp' hP ht
  refine (FlagGerm.directions_rank hb hh hr hl he hA (K ⊔ F) hK).trans ?_
  have h := Filtered.rank_sup_le F K F
  rw [Filtered.rank_eq_zero_of_le le_rfl, add_zero] at h
  have h' : finrank ℂ K ≤ finrank ℂ U := Submodule.finrank_map_le _ _
  change (Filtered.rank F (K ⊔ F)).toNat ≤ finrank ℂ U
  unfold Filtered.rank at h ⊢
  omega

end
end ZilberPink.Coordinates.GradeProjection

namespace ZilberPink.Coordinates.GradeProjection

open Matrix EndHodge GradingProjector HorizontalDimension

/-- In any integral marking the full Lie projector satisfies the center
conditions and preserves the flag parabolic. -/
theorem full_incidence {B : ModelObj} {r : ℕ} {V : Variation B.M r} {i y : B.X}
    (hy : y ∈ V.patch i) (P : Projector (form (V.Q i)) (subspace (V.chartLieSpace hy))) :
    P.val * P.val = P.val ∧ grade V.weight V.label (V.H i y) ∈ fixedSpace P.val ∧
      Normalizes (fixedSpace P.val) (grade V.weight V.label (V.H i y)) ∧
      ∀ X ∈ parabolicSpace V.label (V.H i y), action P.val X ∈ parabolicSpace V.label (V.H i y) := by
  have h := V.polarized i y hy
  let G := V.markedGroup_rational hy
  have hg : grade V.weight V.label (V.H i y) ∈ V.chartLieSpace hy := grade_mem_lie _ _ _ h.basis
  have hc := GradingLie.closed_lie G
  rw [fixedSpace_eq P]
  refine ⟨P.mul_eq P, hg, hc _ hg, ?_⟩
  have hE := EndHodge.polarized h
  have hP := (balanced_vector hE one_ne_zero P.val).mpr (P.commute h (GradingLie.rational_lie G) hc hg)
  rw [vector, one_smul, balanced_single (EndHodge.polarized hE).basis,
    (EndHodge.polarized hE).piece_iff_steps, step_iff hE.basis, unpack_pack, endFiltration_zero] at hP
  intro X hx
  have hv : pack X ∈ step (label V.label) (EndHodge.action (V.H i y)) 0 := by
    rw [step_iff h.basis, unpack_pack, endFiltration_zero]
    exact hx
  have ht := hP.1 0 _ hv
  rw [step_iff h.basis, endFiltration_zero] at ht
  exact ht

end ZilberPink.Coordinates.GradeProjection

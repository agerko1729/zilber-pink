import ZilberPink.GradingLieNormalizer
import ZilberPink.GradingOrbit
import ZilberPink.MRSpan
import ZilberPink.PointBounds.TensorTests

/-! # The point Lie algebra, its grading and integral tensors -/

/-!
## Computing the orbit rank from the span of the adjoint action

For a polarized group of weight zero, the entries of the adjoint
action are quadratic in the group entries. The preimage of their
matrix span under the infinitesimal action can exceed the point Lie
algebra. It normalizes that algebra and gives the same filtered rank.
-/

namespace ZilberPink.Coordinates.QuadraticLie

open EndHodge Matrix Set
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {r : ℕ} {G : Set (Mat r)}

def ad : Mat r →ₗ[ℂ] Mat (r*r) := pairLinear.flip 1 - pairLinear 1

def actionSpan (G : Set (Mat r)) : Submodule ℂ (Mat (r*r)) :=
  Submodule.span ℂ (action '' G)

def space (G : Set (Mat r)) : Submodule ℂ (Mat r) := (actionSpan G).comap ad

theorem rational (hG : RationalGroup G) : RationalSpace (space G) := by
  have h : actionSpan G ≤ rationalCore (actionSpan G) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T, ht, rfl⟩ σ
    rw [← action_map σ (hG.det_ne ht)]
    exact Submodule.subset_span ⟨_, hG.map_mem σ ht, rfl⟩
  intro σ X hx
  change EndHodge.ad (X.map σ) ∈ actionSpan G
  have he : (EndHodge.ad X).map σ = EndHodge.ad (X.map σ) := by
    rw [EndHodge.ad, Matrix.map_sub _ σ.map_sub]
    change (pair X 1).map σ.toRingHom - (pair 1 X).map σ.toRingHom = _
    rw [pair_map, pair_map, Matrix.map_one _ σ.toRingHom.map_zero σ.toRingHom.map_one]
    rfl
  rw [← he]
  exact h hx σ

private theorem mul_mem (hG : RationalGroup G) {A B : Mat (r*r)}
    (ha : A ∈ actionSpan G) (hb : B ∈ actionSpan G) : A*B ∈ actionSpan G := by
  suffices actionSpan G ≤ (actionSpan G).comap (LinearMap.mulRight ℂ B) from this ha
  apply Submodule.span_le.mpr
  rintro _ ⟨X, hx, rfl⟩
  suffices actionSpan G ≤ (actionSpan G).comap (LinearMap.mulLeft ℂ (action X)) from this hb
  apply Submodule.span_le.mpr
  rintro _ ⟨Y, hy, rfl⟩
  exact Submodule.subset_span ⟨X*Y, hG.mul_mem _ hx _ hy, action_mul _ _⟩

private theorem ad_bracket (X Y : Mat r) :
    ad (X*Y-Y*X) = ad X * ad Y - ad Y * ad X := by
  rw [map_sub]
  change EndHodge.ad (X*Y) - EndHodge.ad (Y*X) =
    EndHodge.ad X * EndHodge.ad Y - EndHodge.ad Y * EndHodge.ad X
  simp only [EndHodge.ad, sub_mul, mul_sub, EndHodge.pair_mul, one_mul, mul_one]
  abel

theorem closed (hG : RationalGroup G) : GradingLie.Closed (space G) := by
  intro X hx Y hy
  change ad (X*Y-Y*X) ∈ actionSpan G
  rw [ad_bracket]
  exact (actionSpan G).sub_mem (mul_mem hG hx hy) (mul_mem hG hy hx)

theorem lie_le (hG : RationalGroup G) : lieSpace hG ≤ space G := by
  intro X hx
  change EndHodge.ad X ∈ actionSpan G
  rw [← fderiv_action_apply]
  exact lie_subset_submodule Submodule.subset_span
    ((regularHom hG).maps_lie_of_mapsTo (mapsTo_image _ _) hx)

theorem normalizes (hG : RationalGroup G) :
    ∀ X ∈ space G, ∀ Y ∈ lieSpace hG, X*Y-Y*X ∈ lieSpace hG := by
  intro X hx Y hy
  have h : ∀ A ∈ actionSpan G, unpack (A.mulVec (pack Y)) ∈ lieSpace hG := by
    intro A ha
    induction ha using Submodule.span_induction with
    | mem A ha =>
      obtain ⟨T, ht, rfl⟩ := ha
      rw [action, unpack_mulVec, unpack_pack]
      have he : T * 1 * T⁻¹ = 1 := by
        rw [mul_one, T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hG.det_ne ht))]
      exact hG.sandwich_lie ht (hG.inv_mem ht) he hy
    | zero => rw [zero_mulVec]; exact (lieSpace hG).zero_mem
    | add _ _ _ _ ha hb => rw [add_mulVec]; exact (lieSpace hG).add_mem ha hb
    | smul c _ _ ha => rw [smul_mulVec]; exact (lieSpace hG).smul_mem c ha
  simpa only [ad_mulVec_pack, unpack_pack] using h (EndHodge.ad X) hx

theorem rank_eq {w : ℤ} {a : Fin r → ℤ} {B : Mat r} (hB : B.det ≠ 0) :
    Filtered.rank (parabolicSpace a B) (space (pointGroup w a B)) =
      Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB)) := by
  let hG := rational_pointGroup w a B hB
  exact le_antisymm (GradeProjection.rank_le_of_normalizes hB
    (grade_mem_lie w a B hB) (GradingLie.closed_lie hG) (normalizes hG))
    (Filtered.rank_mono _ (lie_le hG))

end
end ZilberPink.Coordinates.QuadraticLie

/-!
## Rank equality controls the grading commutators

Compare both groups inside the rational normalizer. The commutator
images there agree because their dimensions are twice the flag ranks.
-/

namespace ZilberPink.Coordinates.QuadraticLie
open GradeProjection
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}
  {L : Submodule ℂ (Mat r)}

/-- For a bracket-closed rational space containing the grading, no
extra flag directions implies no extra grading commutators. -/
theorem bracket_of_rank (hB : Polarized w a Q B) (hL : RationalSpace L)
    (hc : GradingLie.Closed L) (hg : grade w a B ∈ L)
    (hr : Filtered.rank (parabolicSpace a B) L ≤
      Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis))) :
    ∀ X ∈ L, grade w a B * X - X * grade w a B ∈ lieSpace (rational_pointGroup w a B hB.basis) := by
  let G := rational_pointGroup w a B hB.basis
  let H := rational_normalizer hL
  let f := bracket (grade w a B)
  have h := GradingLie.point_normalizes hB.basis hL hc hg
  have hl : L ≤ lieSpace H := fun X hx => lie_normalizer_iff.mpr (hc X hx)
  have h₁ := grading_orbit_rank G hB (torus_le_pointGroup w a B)
  have h₂ := grading_orbit_rank H hB ((torus_le_pointGroup w a B).trans h)
  have ht : Filtered.rank (parabolicSpace a B) (lieSpace H) ≤
      Filtered.rank (parabolicSpace a B) (lieSpace G) :=
    (rank_le_of_normalizes hB.basis hg hc (fun X hx => lie_normalizer_iff.mp hx)).trans hr
  have he : (lieSpace G).map f = (lieSpace H).map f := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.map_mono (lieSpace_mono G H h))
    unfold f
    omega
  intro X hx
  have hv : f X ∈ (lieSpace G).map f := he.symm ▸ ⟨X, hl hx, rfl⟩
  obtain ⟨Y, hy, heq⟩ := hv
  change f X ∈ lieSpace G
  rw [← heq]
  exact GradingLie.closed_lie G _ (grade_mem_lie w a B hB.basis) Y hy

end ZilberPink.Coordinates.QuadraticLie

/-!
## Infinitesimal tests on padded Hodge tensors

A power of the induced grading detects exactly the balanced
tensors. Integral directions whose bracket with the grading belongs
to the point Lie algebra preserve Hodge tensors of each total weight.
-/

namespace ZilberPink.Coordinates.QuadraticLie

open Matrix Tensor
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {r m k : ℕ} {B X : Mat r} {w p : ℤ} {a : Fin r → ℤ}
local notation "W" => Word r m k

def diff (m k : ℕ) : Mat r →ₗ[ℂ] Matrix (Word r m k) (Word r m k) ℂ :=
  (fderiv ℂ (rho m k) 1).toLinearMap

private theorem along {f : ℝ → Mat r} (h₀ : f 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => f t i j) (X i j) 0) (v : W → ℂ) (i : W) :
    HasDerivAt (fun t => (rho m k (f t)).mulVec v i) ((diff m k X).mulVec v i) 0 := by
  have ha : AnalyticAt ℂ (rho m k) (1 : Mat r) := by
    have hh : AnalyticAt ℂ (fun x : Vec (r*r) => rho m k (EndHodge.unpack x)) (EndHodge.pack 1) :=
      analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j =>
        rho_analyticAt m k (fun _ _ => analyticAt_pi_iff.mp analyticAt_id _) i j
    have hp : AnalyticAt ℂ EndHodge.pack (1 : Mat r) :=
      (EndHodge.unpackEquiv r).symm.toLinearMap.toContinuousLinearMap.analyticAt _
    simpa only [Function.comp_def, EndHodge.unpack_pack] using hh.comp hp
  have ht : HasDerivAt f X 0 := hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr (h j)
  have hd := (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 ht h₀.symm
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j).mul_const _

theorem diff_flow (X : Mat r) (v : W → ℂ) (i : W) :
    HasDerivAt (fun t => (rho m k (expFlow X t)).mulVec v i) ((diff m k X).mulVec v i) 0 :=
  along (expFlow_zero X) (expFlow_deriv X) v i

private theorem coord (hB : B.det ≠ 0) (v : W → ℂ) (s : W) :
    (rho m k B⁻¹).mulVec ((diff m k (grade w a B)).mulVec v) s =
      (weight w a s : ℂ) * (rho m k B⁻¹).mulVec v s := by
  let F := torusFlow w a B Complex.I
  have hd (i j) : HasDerivAt (fun t => F t i j) ((Complex.I • grade w a B) i j) 0 := by
    rw [← torusFlow_deriv_I]
    exact (torusFlow_analyticAt w a B _ _ i j).differentiableAt.hasDerivAt
  have ht : HasDerivAt (fun t => (rho m k B⁻¹).mulVec ((rho m k (F t)).mulVec v) s)
      ((rho m k B⁻¹).mulVec ((diff m k (Complex.I • grade w a B)).mulVec v) s) 0 :=
    HasDerivAt.fun_sum fun j _ => (along (torusFlow_zero w a B hB _) hd v j).const_mul _
  let c := Complex.I * (weight w a s : ℂ)
  have he (t : ℝ) : (rho m k B⁻¹).mulVec ((rho m k (F t)).mulVec v) s =
      Complex.exp ((t : ℂ) * c) * (rho m k B⁻¹).mulVec v s := by
    have hz : star (Complex.exp ((t : ℂ)*Complex.I)) = (Complex.exp ((t : ℂ)*Complex.I))⁻¹ := by
      simp [← Complex.exp_conj, Complex.exp_neg]
    rw [show F t = torusOperator w a B (Complex.exp ((t:ℂ)*Complex.I)) from rfl,
      rho_torusOperator _ _ _ _ _ (Complex.exp_ne_zero _) hz, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec, ← rho_mul, B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB), rho_one, one_mulVec,
      mulVec_diagonal, ← Complex.exp_int_mul]
    congr 2
    unfold c
    ring
  have hc : HasDerivAt (fun t : ℝ => Complex.exp ((t:ℂ)*c)) c 0 := by
    simpa only [id_eq, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
      (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const c).cexp).comp_ofReal
  simp only [he] at ht
  apply mul_left_cancel₀ Complex.I_ne_zero
  simpa only [map_smul, smul_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul, c, mul_assoc] using
    ht.unique (hc.mul_const _)

theorem diff_grade_zero (hB : B.det ≠ 0) {v : W → ℂ} (hv : Balanced w a B v) :
    (diff m k (grade w a B)).mulVec v = 0 := by
  have h : (rho m k B⁻¹).mulVec ((diff m k (grade w a B)).mulVec v) = 0 := by
    funext s
    rw [coord hB, Pi.zero_apply]
    by_cases hs : weight w a s = 0
    · simp [hs]
    · rw [hv s hs, mul_zero]
  have he := congrArg (rho m k B).mulVec h
  rwa [mulVec_mulVec, ←rho_mul, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB),
    rho_one, one_mulVec, mulVec_zero] at he

theorem balanced_of_diff_pow (hB : B.det ≠ 0) {v : W → ℂ} {n : ℕ}
    (hv : (diff m k (grade w a B)^n).mulVec v = 0) : Balanced w a B v := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero, one_mulVec] at hv
    simp [Tensor.Balanced, hv]
  | succ n ih =>
    rw [pow_succ, ←mulVec_mulVec] at hv
    intro s hs
    have ht := ih hv s hs
    rw [coord hB] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast hs)

private theorem parabolic_diff (hB : B.det ≠ 0) (hX : X ∈ parabolicSpace a B)
    {v : W → ℂ} (hv : Balanced w a B v) {s : W} (hs : weight w a s < 0) :
    (rho m k B⁻¹).mulVec ((diff m k X).mulVec v) s = 0 := by
  let F := fun t : ℝ => 1 + (t:ℂ) • X
  have hd (i j) : HasDerivAt (fun t => F t i j) (X i j) 0 := by
    simpa [F] using (((hasDerivAt_id ((0:ℝ):ℂ)).mul_const (X i j)).const_add ((1:Mat r) i j)).comp_ofReal
  have ht : HasDerivAt (fun t => (rho m k B⁻¹).mulVec ((rho m k (F t)).mulVec v) s)
      ((rho m k B⁻¹).mulVec ((diff m k X).mulVec v) s) 0 :=
    HasDerivAt.fun_sum fun j _ => (along (by simp [F]) hd v j).const_mul _
  have he (t) : (rho m k B⁻¹).mulVec ((rho m k (F t)).mulVec v) s = 0 := by
    have hm : F t ∈ parabolicSpace a B := (parabolicSpace a B).add_mem
      (fun _ _ hu => by rwa [one_mulVec]) ((parabolicSpace a B).smul_mem _ hX)
    change F t ∈ parabolic a B at hm
    rw [← endFiltration_zero, mem_endFiltration_iff hB] at hm
    have hh : B⁻¹ * F t = (B⁻¹ * F t * B) * B⁻¹ := by
      rw [mul_assoc, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB), mul_one]
    rw [mulVec_mulVec, ←rho_mul, hh, rho_mul, ←mulVec_mulVec]
    apply Finset.sum_eq_zero
    intro j _
    change rho m k (B⁻¹ * F t * B) s j * (rho m k B⁻¹).mulVec v j = 0
    by_cases hj : weight w a j = 0
    · exact mul_eq_zero.mpr (.inl (rho_zero_of_weight_lt
        (fun i j h => hm i j (by omega)) (hs.trans_eq hj.symm)))
    · rw [hv j hj, mul_zero]
  simp only [he] at ht
  exact ht.unique (hasDerivAt_const _ _)

/-- The off-diagonal part acts by a scalar. The rest preserves the
filtration, and reality supplies the opposite filtration. -/
theorem diff_hodge {Q : Matrix (Fin r) (Fin r) ℚ} (hB : Polarized w a Q B)
    (hX : grade w a B * X - X * grade w a B ∈ lieSpace (rational_pointGroup w a B hB.basis))
    (hi : FixedSpan.Integral (diff m k X)) {v : W → ℂ} (hv : v ∈ hodgeVectors w a B m k p) :
    (diff m k X).mulVec v ∈ hodgeVectors w a B m k p := by
  have hu := hv.1.mulVec hi
  refine ⟨hu, weight_zero_of_real hB hu.real ?_, ?_⟩
  · intro s hs
    by_cases hn : v = 0
    · simp [hn]
    let G := rational_pointGroup w a B hB.basis
    have hg : grade w a B ∈ lieSpace G := grade_mem_lie _ _ _ hB.basis
    have hy := GradeProjection.off_mem_of_bracket_mem hB.basis (GradingLie.closed_lie G _ hg) hX
    have hp := GradeProjection.sub_off_mem_parabolic w a hB.basis X
    obtain ⟨c, hc⟩ := common_eigenvalue_of_hodgeVectors hB.basis hv hn hy (diff_flow _)
    have h := parabolic_diff hB.basis hp hv.2.1 hs
    rwa [map_sub, sub_mulVec, mulVec_sub, Pi.sub_apply, hc v hv, mulVec_smul,
      Pi.smul_apply, hv.2.1 s hs.ne, smul_zero, sub_zero] at h
  intro s hs
  by_contra hn
  have he (t) : (rho m k (expFlow X t)).mulVec v s = 0 :=
    not_ne_iff.mp (fun h => hn (hv.2.2.mulVec _ s h))
  have h := diff_flow X v s
  simp only [he] at h
  exact hs (h.unique (hasDerivAt_const _ _))

end
end ZilberPink.Coordinates.QuadraticLie

/-! ## Integral lattices in rational spans -/

namespace ZilberPink.Coordinates.QuadraticLie
open Matrix Module Set Tensor EndHodge Intrinsic
noncomputable section
variable {J : Type} [Fintype J]
local notation "ℤℂ" => Int.castRingHom ℂ

private theorem embedding (U : Submodule ℂ (J → ℂ))
    (hU : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ U, σ ∘ x ∈ U) :
    ∃ (s : ℕ) (A : Matrix J (Fin s) ℤ) (L : Matrix (Fin s) J ℤ),
      L * A = 1 ∧ (A.map ℤℂ).mulVecLin.range = U := by
  let e := Fintype.equivFin J
  let F : (Fin (Fintype.card J) → ℂ) →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun x => x ∘ e, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨s, A, L, hL, hA⟩ := exists_integral_embedding (U.comap F) (fun σ x hx => hU σ (F x) hx)
  refine ⟨s, A.submatrix e id, L.submatrix id e, by rw [submatrix_mul_equiv, hL]; rfl, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have h : (A.map ℤℂ).mulVecLin y ∈ U.comap F := hA ▸ (show _ ∈ (A.map ℤℂ).mulVecLin.range from ⟨y, rfl⟩)
    exact h
  intro hx
  have he : F (x ∘ e.symm) = x := by funext i; exact congrArg x (e.symm_apply_apply i)
  obtain ⟨y, hy⟩ : x ∘ e.symm ∈ (A.map ℤℂ).mulVecLin.range := by
    rw [hA, Submodule.mem_comap, he]
    exact hx
  exact ⟨y, (congrArg F hy).trans he⟩

variable {r m k : ℕ} {B : Mat r} {w p : ℤ} {a : Fin r → ℤ}
local notation "W" => Word r m k

private theorem rational_hodge (σ : ℂ ≃+* ℂ) (v : W → ℂ)
    (hv : v ∈ Submodule.span ℂ (hodgeVectors w a B m k p)) :
    σ ∘ v ∈ Submodule.span ℂ (hodgeVectors w a B m k p) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    have he : σ ∘ v = v := by
      funext j
      obtain ⟨z, hz⟩ := hv.1 j
      simp [←hz]
    rw [he]
    exact Submodule.subset_span hv
  | zero => rw [show σ ∘ (0 : W → ℂ) = 0 by funext j; exact map_zero σ]; exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    rw [show σ ∘ (u+v) = σ ∘ u + σ ∘ v by funext j; exact map_add σ _ _]
    exact Submodule.add_mem _ hu hv
  | smul t v _ hv =>
    rw [show σ ∘ (t • v) = σ t • (σ ∘ v) by funext j; exact map_mul σ _ _]
    exact Submodule.smul_mem _ _ hv

private theorem infinitesimal_eq (x : Vec (r*r)) :
    infinitesimal m k x = diff m k (unpack x) :=
  Matrix.ext_iff_mulVec.mpr fun v => funext fun i => (flow x v i).unique (diff_flow _ v i)

end
end ZilberPink.Coordinates.QuadraticLie

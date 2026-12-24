import Mathlib.Analysis.Normed.Module.FiniteDimension
import ZilberPink.GradingProjector
import ZilberPink.OrbitLoss.Filtration
import ZilberPink.PeriodBounds.Dependence

/-!
# Upper semicontinuity of filtered rank for graded kernels

In a grading-stable space, the rank modulo the flag stabilizer is the
dimension of the strictly negative part. A fixed polynomial in the
commutator with the grading cuts out this part. Its dimension can
increase at a limit, where it still bounds the filtered rank from below.
-/

namespace ZilberPink.Coordinates.GradeProjection

open Matrix Module Filter EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}

/-- Apply the polynomial with roots in the list to the adjoint operator. -/
private def roots (D : Mat r) : List ℤ → Mat r →ₗ[ℂ] Mat r
  | [] => LinearMap.id
  | k :: s => (bracket D - (k : ℂ) • LinearMap.id).comp (roots D s)

private theorem roots_zero_entry (hb : B.det ≠ 0) (s : List ℤ) (X : Mat r) (i j : Fin r) :
    sandwich B⁻¹ B (roots (grade w a B) s X) i j = 0 ↔
      2 * (a i - a j) ∈ s ∨ sandwich B⁻¹ B X i j = 0 := by
  induction s with
  | nil => simp [roots]
  | cons k s ih =>
    let Y := roots (grade w a B) s X
    change sandwich B⁻¹ B (bracket (grade w a B) Y - (k : ℂ) • Y) i j = 0 ↔ _
    rw [map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      bracket_coord w a hb, ← sub_mul, mul_eq_zero, sub_eq_zero, Int.cast_inj, ih, List.mem_cons, or_assoc]

private theorem roots_mem {D : Mat r} {U : Submodule ℂ (Mat r)}
    (h : ∀ X ∈ U, bracket D X ∈ U) (s : List ℤ) {X : Mat r} (hx : X ∈ U) :
    roots D s X ∈ U := by
  induction s with
  | nil => exact hx
  | cons k s ih => exact U.sub_mem (h _ ih) (U.smul_mem _ ih)

private theorem continuous_roots (s : List ℤ) (X : Mat r) :
    Continuous (fun D => roots D s X) := by
  induction s with
  | nil => exact continuous_const
  | cons k s ih => exact ((continuous_id.mul ih).sub (ih.mul continuous_id)).sub (ih.const_smul (k : ℂ))

private def weights (a : Fin r → ℤ) (p : ℤ → Prop) [DecidablePred p] : List ℤ :=
  ((Finset.univ.image (fun ij : Fin r × Fin r => 2 * (a ij.1 - a ij.2))).filter p).toList

private theorem mem_weights (p : ℤ → Prop) [DecidablePred p] (i j : Fin r) :
    2 * (a i - a j) ∈ weights a p ↔ p (2 * (a i - a j)) := by
  rw [weights, Finset.mem_toList, Finset.mem_filter, and_iff_right]
  exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩

private def lowerTest (w : ℤ) (a : Fin r → ℤ) (B : Mat r) :=
  roots (grade w a B) (weights a (· < 0))

private theorem lower_bounds (w : ℤ) (a : Fin r → ℤ) (hb : B.det ≠ 0) (U : Submodule ℂ (Mat r)) :
    let n := (finrank ℂ ↥(U ⊓ (lowerTest w a B).ker) : ℤ)
    n ≤ Filtered.rank (parabolicSpace a B) U ∧
      ((∀ X ∈ U, bracket (grade w a B) X ∈ U) → Filtered.rank (parabolicSpace a B) U ≤ n) := by
  let L := lowerTest w a B
  let R := roots (grade w a B) (weights a (0 ≤ ·))
  have hz (X : Mat r) : X = 0 ↔ ∀ i j, sandwich B⁻¹ B X i j = 0 := by
    refine ⟨fun e => by simp [e], fun h => sandwich_inj (isUnit_iff_ne_zero.mpr hb) ?_⟩
    ext i j
    simpa using h i j
  have hL (X : Mat r) (i j) :
      sandwich B⁻¹ B (L X) i j = 0 ↔ a i < a j ∨ sandwich B⁻¹ B X i j = 0 := by
    dsimp only [L, lowerTest]
    rw [roots_zero_entry hb, mem_weights, show 2 * (a i - a j) < 0 ↔ a i < a j by omega]
  have hR (X : Mat r) (i j) :
      sandwich B⁻¹ B (R X) i j = 0 ↔ a j ≤ a i ∨ sandwich B⁻¹ B X i j = 0 := by
    dsimp only [R]
    rw [roots_zero_entry hb, mem_weights, show 0 ≤ 2 * (a i - a j) ↔ a j ≤ a i by omega]
  have he : R.ker = parabolicSpace a B := by
    rw [← OrbitLoss.filtrationSpace_zero a hb]
    ext X
    change R X = 0 ↔ ∀ i j, a i + 0 < a j → sandwich B⁻¹ B X i j = 0
    simp only [hz (R X), hR, add_zero, ← not_lt, or_iff_not_imp_left, not_not]
  let W := U ⊓ L.ker
  have hd : W ⊓ parabolicSpace a B = ⊥ := by
    rw [← he]
    apply bot_unique
    rintro X ⟨⟨_, hl⟩, hr⟩
    refine (hz X).mpr fun i j => ?_
    by_cases h : a i < a j
    · exact ((hR X i j).mp ((hz _).mp hr i j)).resolve_left (not_le.mpr h)
    exact ((hL X i j).mp ((hz _).mp hl i j)).resolve_left h
  constructor
  · have hh := Filtered.rank_mono (parabolicSpace a B) (show W ≤ U from inf_le_left)
    rw [Filtered.rank, hd, finrank_bot, Nat.cast_zero, sub_zero] at hh
    exact hh
  intro h
  have hle : U.map R ≤ W := by
    rintro _ ⟨X,hx,rfl⟩
    refine ⟨roots_mem h _ hx, (hz _).mpr fun i j => (hL _ i j).mpr ?_⟩
    exact (lt_or_ge (a i) (a j)).imp_right fun h => (hR X i j).mpr (.inl h)
  have hk := Filtered.map_add_kernel R U
  rw [he] at hk
  have hm := Submodule.finrank_mono hle
  change Filtered.rank _ U ≤ (finrank ℂ W : ℤ)
  unfold Filtered.rank
  omega

variable {I E : Type*} {l : Filter I} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem eventually_kernel_le (N : Submodule ℂ (Mat r))
    {T : I → Mat r →ₗ[ℂ] E} {T₀ : Mat r →ₗ[ℂ] E}
    (h : ∀ X, Tendsto (fun t => T t X) l (𝓝 (T₀ X))) :
    ∀ᶠ t in l, finrank ℂ ↥(N ⊓ (T t).ker) ≤ finrank ℂ ↥(N ⊓ T₀.ker) := by
  let b := finBasis ℂ (N.map T₀)
  choose v hv he using fun i => (b i).property
  have hi : LinearIndependent ℂ (fun i => T₀ (v i)) := by
    simp_rw [he]
    exact b.linearIndependent.map' (N.map T₀).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hc : Tendsto (fun t i => T t (v i)) l (𝓝 (fun i => T₀ (v i))) :=
    tendsto_pi_nhds.mpr fun i => h (v i)
  filter_upwards [hc.eventually (isOpen_setOf_linearIndependent.mem_nhds hi)] with t ht
  have hh : LinearIndependent ℂ (fun i => (⟨T t (v i),v i,hv i,rfl⟩ : N.map (T t))) :=
    LinearIndependent.of_comp (N.map (T t)).subtype ht
  have hm := hh.fintype_card_le_finrank
  rw [Fintype.card_fin] at hm
  have h₁ := Filtered.map_add_kernel T₀ N
  have h₂ := Filtered.map_add_kernel (T t) N
  omega

variable {H : I → Mat r} {H₀ : Mat r}

/-- Both the equations and the grading can vary. Stability under the grading
is required eventually, but may fail in the larger kernel at the limit. -/
theorem eventually_rank_ker_le (N : Submodule ℂ (Mat r))
    {T : I → Mat r →ₗ[ℂ] E} {T₀ : Mat r →ₗ[ℂ] E}
    (hb : ∀ᶠ t in l, (H t).det ≠ 0) (hb₀ : H₀.det ≠ 0)
    (hg : Tendsto (fun t => grade w a (H t)) l (𝓝 (grade w a H₀)))
    (ht : ∀ X, Tendsto (fun t => T t X) l (𝓝 (T₀ X)))
    (hs : ∀ᶠ t in l, ∀ X ∈ (T t).ker ⊓ N, bracket (grade w a (H t)) X ∈ (T t).ker ⊓ N) :
    ∀ᶠ t in l, Filtered.rank (parabolicSpace a (H t)) ((T t).ker ⊓ N) ≤
      Filtered.rank (parabolicSpace a H₀) (T₀.ker ⊓ N) := by
  let F t := (T t).prod (lowerTest w a (H t))
  let F₀ := T₀.prod (lowerTest w a H₀)
  have hc (X) : Tendsto (fun t => F t X) l (𝓝 (F₀ X)) :=
    (ht X).prodMk_nhds ((continuous_roots (weights a (· < 0)) X).continuousAt.tendsto.comp hg)
  filter_upwards [hb, hs, eventually_kernel_le N hc] with t hb hs hk
  have he (T : Mat r →ₗ[ℂ] E) (L : Mat r →ₗ[ℂ] Mat r) :
      N ⊓ (T.prod L).ker = T.ker ⊓ N ⊓ L.ker := by
    rw [LinearMap.ker_prod, ← inf_assoc, inf_comm N T.ker]
  change finrank ℂ ↥(N ⊓ ((T t).prod _).ker) ≤ finrank ℂ ↥(N ⊓ (T₀.prod _).ker) at hk
  rw [he, he] at hk
  exact ((lower_bounds w a hb _).2 hs).trans ((Int.ofNat_le.mpr hk).trans (lower_bounds w a hb₀ _).1)

private def equation (P : Mat (r*r)) : Mat r →ₗ[ℂ] Vec (r*r) :=
  (P.mulVecLin - LinearMap.id).comp (unpackEquiv r).symm.toLinearMap

def fixedSpace (P : Mat (r*r)) : Submodule ℂ (Mat r) := (equation P).ker

theorem mem_fixedSpace {P : Mat (r*r)} {X : Mat r} :
    X ∈ fixedSpace P ↔ P.mulVec (pack X) = pack X := sub_eq_zero

theorem fixedSpace_eq {Q : Matrix (Fin (r*r)) (Fin (r*r)) ℚ} {U : Submodule ℂ (Mat r)}
    (P : GradingProjector.Projector Q (subspace U)) : fixedSpace P.val = U := by
  ext X
  rw [mem_fixedSpace]
  have he : pack X ∈ subspace U ↔ X ∈ U := by simp
  exact ⟨fun h => he.mp (h ▸ P.lands (pack X)), fun hx => P.fixes _ (he.mpr hx)⟩

/-- Upper semicontinuity for fixed spaces of matrices in packed endomorphism
coordinates. Neither idempotence nor convergence of the frames is needed. -/
theorem eventually_rank_fixed_le (N : Submodule ℂ (Mat r))
    {P : I → Mat (r*r)} {P₀ : Mat (r*r)}
    (hb : ∀ᶠ t in l, (H t).det ≠ 0) (hb₀ : H₀.det ≠ 0)
    (hg : Tendsto (fun t => grade w a (H t)) l (𝓝 (grade w a H₀)))
    (hp : Tendsto P l (𝓝 P₀))
    (hs : ∀ᶠ t in l, ∀ X ∈ fixedSpace (P t) ⊓ N,
      bracket (grade w a (H t)) X ∈ fixedSpace (P t) ⊓ N) :
    ∀ᶠ t in l, Filtered.rank (parabolicSpace a (H t)) (fixedSpace (P t) ⊓ N) ≤
      Filtered.rank (parabolicSpace a H₀) (fixedSpace P₀ ⊓ N) := by
  refine eventually_rank_ker_le N hb hb₀ hg ?_ hs
  intro X
  have hc : Continuous (fun P : Mat (r*r) => P.mulVec (pack X) - pack X) :=
    (continuous_id.matrix_mulVec continuous_const).sub continuous_const
  exact hc.continuousAt.tendsto.comp hp

end
end ZilberPink.Coordinates.GradeProjection

/-!
## Dimension of a normalized graph from a family of Lie projectors

The bound uses polynomial relations between entries of the projectors
on a Zariski-dense sample.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Matrix EndHodge GradeProjection IncidenceCount SolutionGraph
noncomputable section

variable {B : ModelObj} {r : ℕ} {w : ℤ} {a : Fin r → ℤ}

private def slot (j : Fin (r*r)) (s t : Fin r) : Fin ((r*r)*(r*r)) :=
  finProdFinEquiv (finProdFinEquiv (s, t), j)

private theorem columns_fixed (P : Mat (r*r)) (hi : P * P = P) :
    Submodule.span ℂ (range (FlagGerm.columns slot (pack P))) = fixedSpace P := by
  let f := (unpackEquiv r).toLinearMap
  have he : FlagGerm.columns slot (pack P) = f ∘ P.col := by
    funext j s t
    exact pack_index P (finProdFinEquiv (s, t)) j
  rw [he, range_comp, ← Submodule.map_span, ← Matrix.range_mulVecLin]
  ext X
  rw [mem_fixedSpace]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    change P.mulVec (pack (unpack (P.mulVec v))) = pack (unpack (P.mulVec v))
    rw [pack_unpack, Matrix.mulVec_mulVec, hi]
  · intro h
    exact ⟨pack X, ⟨pack X, h⟩, unpack_pack X⟩

private theorem realizes_matrix {N : Submodule ℂ (Mat r)} {H C : Mat r} {p : ℕ}
    {y : (space B r).X} {P : Mat (r*r)} (hc : C.det ≠ 0) (hh : H.det ≠ 0)
    (hn : Normalized a C (matrix y)) (he : ∀ j, step a (matrix y) j = step a H j)
    (hi : P * P = P) (hg : grade w a H ∈ fixedSpace P) (hd : grade w a H - grade w a C ∈ N)
    (hr : Filtered.rank (parabolicSpace a H) (fixedSpace P ⊓ N) ≤ (p : ℤ)) :
    FlagGerm.Realizes N w a C (unpackEquiv r).symm.toLinearMap slot p
      (pack P) (coordinates w a C y) := by
  have ht : IsUnit (matrix y).det := isUnit_iff_ne_zero.mpr (unit y)
  let R := (matrix y)⁻¹ * C
  have hu : R.det ≠ 0 := by
    rw [show R = (matrix y)⁻¹ * C from rfl, det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ ht).ne_zero hc
  have hs : C * R⁻¹ = matrix y := by
    rw [show R = (matrix y)⁻¹ * C from rfl, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ht,
      mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hc)]
  refine ⟨H, R, hh, hu, hn.reverse hc (unit y), ?_, ?_, hd, ?_, ?_⟩
  · rw [hs]
    exact fun j => (he j).symm
  · rwa [columns_fixed P hi]
  · rwa [columns_fixed P hi]
  · rw [hs]
    rfl

/-- On a dense sample, let the projector parameters have dimension at most
d and the relative flag rank be at most p. Then the flags add at most d+p
to the dimension of the base image. -/
theorem flag_dimension_le {C : Mat r} (hc : C.det ≠ 0) {Z : Subvariety (space B r).X}
    (hn : ∀ y ∈ (Z : Set (space B r).X), Normalized a C (matrix y))
    {I : Type} (k : I → (space B r).X) (hk : closure (range k) = (Z : Set (space B r).X))
    {N : Submodule ℂ (Mat r)} (P : I → Mat (r*r)) (H : I → Mat r) {b d p : ℕ}
    (hP : ∀ J, d < J.card → Dependent (fun i => pack (P i)) b J)
    (hh : ∀ i, (H i).det ≠ 0) (he : ∀ i j, step a (matrix (k i)) j = step a (H i) j)
    (hi : ∀ i, P i * P i = P i) (hg : ∀ i, grade w a (H i) ∈ fixedSpace (P i))
    (hd : ∀ i, grade w a (H i) - grade w a C ∈ N)
    (hr : ∀ i, Filtered.rank (parabolicSpace a (H i)) (fixedSpace (P i) ⊓ N) ≤ (p : ℤ)) :
    sdim Z ≤ sdim ((regular B r).imageClosure Z) + (d + p : ℕ) := by
  let L := (unpackEquiv r).symm.toLinearMap
  let F := FlagGerm.family N w a C L slot p hc
  have hF (i : I) : Fin.append (pack (P i)) (coordinates w a C (k i)) ∈ F.locus := by
    apply (FlagGerm.mem_family N w a C L slot p hc _ _).mpr
    exact realizes_matrix hc (hh i) (hn _ (hk.subset (subset_closure (mem_range_self i))))
      (he i) (hi i) (hg i) (hd i) (hr i)
  obtain ⟨n, h⟩ := family_dependence F hP hF
  apply sdim_le_add_of_dependent (b := n) (regular B r) (coordinates_regular B w a C)
    ((normalized_injOn B w a C hc).mono hn) hk
  intro J hJ
  obtain ⟨q,hq,hdeg,hv,hz⟩ := h J hJ
  refine ⟨q,hq,hdeg,hv,?_⟩
  rintro ⟨_,i,rfl⟩
  exact hz i

end
end ZilberPink.Coordinates.HorizontalDimension

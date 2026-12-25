import ZilberPink.CommonPole.Examples
import ZilberPink.ModularSections.Dimension
import Mathlib.LinearAlgebra.Vandermonde
import ZilberPink.CMExplicitReciprocal

/-!
# Irreducible lifts of polynomial families of modular invariants

In the classical topology the invariant map is proper, including
over ramified values. A dominant component therefore meets every
fiber. Its dimension is unchanged.
-/

namespace ZilberPink.Legendre.PowerSections

open Set Function Coordinates ModelObj TriangleCusp HeckeExcess
open private ModularValuation.proper_toJ ModularValuation.toJ from ZilberPink.CommonPole.Examples
noncomputable section
variable {k d : ℕ}

private def coord {k : ℕ} (x : (target k).X) : Vec k :=
  PeriodAffine.coords ((target k).M.point x)

private theorem coord_into (u : Vec k) : coord (into u) = u := PeriodAffine.coords_into u

private theorem into_coord (x : (target k).X) : into (coord x) = x :=
  congrArg (target k).M.value (PeriodAffine.coords.symm_apply_apply ((target k).M.point x))

private theorem exact_image {B : ModelObj} {f : B.X → (target k).X}
    (hf : B.M.RegularInCharts (target k).M f)
    (hp : IsProperMap (coord ∘ f ∘ B.M.value)) (Y : Subvariety B.X) :
    (hf.imageClosure Y : Set (target k).X) = f '' (Y : Set B.X) := by
  refine Subset.antisymm ?_ subset_closure
  have hc := hp.isClosedMap _ (Y.isClosed.preimage B.M.continuous_value)
  intro y hy
  have ht : (target k).M.point y ∈ (target k).M.value ⁻¹' (hf.imageClosure Y : Set (target k).X) := hy
  rw [hf.imageClosure_classical] at ht
  have h : coord y ∈ (coord ∘ f ∘ B.M.value) '' (B.M.value ⁻¹' (Y : Set B.X)) := by
    refine closure_minimal ?_ (hc.preimage PeriodAffine.coords.continuous) ht
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨B.M.point x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := h
  exact ⟨_, hx, (into_coord _).symm.trans ((congrArg into he).trans (into_coord _))⟩

private theorem lift (T : Subvariety (target k).X) :
    ∃ Y : Subvariety (power k).X, sdim Y = sdim T ∧
      invariants k '' (Y : Set (power k).X) = (T : Set (target k).X) := by
  letI := (power k).M.noetherian
  let f := regular_invariants k
  let D := invariants k ⁻¹' (T : Set (target k).X)
  have hd : IsClosed D := T.isClosed.preimage f.continuous
  let F := maximalMembers (inside D)
  haveI : Finite F := (finite_maximalMembers_inside hd).to_subtype
  have he : coord ∘ invariants k ∘ (power k).M.value = ModularValuation.toJ k :=
    funext fun x => coord_into _
  have hp : IsProperMap (coord ∘ invariants k ∘ (power k).M.value) :=
    he.symm ▸ ModularValuation.proper_toJ k
  have hc : ∀ x ∈ (T : Set (target k).X), ∃ Y : F, x ∈ (f.imageClosure Y.val : Set (target k).X) := by
    intro x hx
    obtain ⟨z, hz⟩ := surjective_invariants k (coord x)
    have hw : invariants k z = x := (congrArg into hz).trans (into_coord x)
    have hD : point z ∈ inside D := singleton_subset_iff.mpr (show invariants k z ∈ (T : Set _) from hw.symm ▸ hx)
    obtain ⟨Y, hY, hzY⟩ := exists_maximal_inside hd hD
    exact ⟨⟨Y, hY⟩, subset_closure ⟨z, hzY rfl, hw⟩⟩
  obtain ⟨Y, hY⟩ := Cover.one_member T.isIrreducible _ (fun Y : F => (f.imageClosure Y.val).isClosed) hc
  have ht : f.imageClosure Y.val = T := le_antisymm
    (closure_minimal (image_subset_iff.mpr Y.property.1) T.isClosed) hY
  refine ⟨Y.val, (f.sdim_imageClosure_of_finite_fibers (finite_invariants k) _).symm.trans (congrArg _ ht), ?_⟩
  rw [← exact_image f hp, ht]

variable (A : Matrix (Fin k) (Fin d) ℂ) (e : Fin k → ℕ)

/-- Prescribed modular invariants, one power of a linear form per slot. -/
def powered (t : Vec d) : Vec k := fun i => (A.mulVec t i) ^ e i

private theorem regular : (target d).M.RegularInCharts (target k).M (into ∘ powered A e ∘ coord) := by
  let p (i : Fin k) : PrimeChart.Pol (d+1) :=
    (∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j.succ) ^ e i
  intro x
  refine ⟨univ, (0 : Fin (d+1)), (0 : Fin (k+1)), Fin.cons 1 p, fun _ => 1, isOpen_univ, mem_univ x,
    fun y _ => ⟨AffinePrincipal.nonzero _ _, AffinePrincipal.nonzero _ _, fun j => ?_⟩⟩
  have hy : (target d).M.chart (0 : Fin (d+1)) y = Fin.cons 1 (coord y) := PeriodAffine.target_chart ((target d).M.point y)
  have hv : (target k).M.chart (0 : Fin (k+1)) ((into ∘ powered A e ∘ coord) y) =
      Fin.cons 1 (powered A e (coord y)) := AffinePrincipal.chart_into _ _
  rw [hy, hv]
  refine Fin.cases (by simp) (fun i => ?_) j
  simp only [Fin.cons_succ, map_one, div_one]
  refine ⟨one_ne_zero, ?_⟩
  change (∑ a, A i a * coord y a)^e i = MvPolynomial.eval (Fin.cons 1 (coord y) : Vec (d+1)) (p i)
  simp [p, map_pow, map_sum, map_mul]

private theorem proper_powered (ha : Injective A.mulVec) (he : ∀ i, 0 < e i) : IsProperMap (powered A e) := by
  have hl : IsProperMap A.mulVec :=
    (LinearMap.isClosedEmbedding_of_injective (f := A.mulVecLin) (LinearMap.ker_eq_bot.mpr ha)).isProperMap
  have hp (i : Fin k) : IsProperMap (fun z : ℂ => z ^ e i) := by
    let p : Polynomial ℂ := Polynomial.X ^ e i
    have hd : 0 < p.degree := by rw [show p.degree = (e i : WithBot ℕ) from Polynomial.degree_X_pow _]; exact_mod_cast he i
    have hh : p.eval = (fun z : ℂ => z ^ e i) := funext fun z => by simp [p]
    exact hh ▸ p.isProperMap_eval hd
  exact (IsProperMap.pi_map hp).comp hl

private theorem finite_powered (ha : Injective A.mulVec) (he : ∀ i, 0 < e i) (y : (target k).X) :
    ((into ∘ powered A e ∘ coord) ⁻¹' {y}).Finite := by
  have hu : Injective (coord (k := d)) := LeftInverse.injective into_coord
  let U (i : Fin k) := (Polynomial.nthRootsFinset (e i) (coord y i) : Set ℂ)
  have hf : (univ.pi U).Finite := Set.Finite.pi (fun i => Finset.finite_toSet _)
  refine (hf.preimage (ha.comp hu).injOn).subset ?_
  intro t ht i _
  apply (Polynomial.mem_nthRootsFinset (he i) _).mpr
  have hh : into (powered A e (coord t)) = y := ht
  exact congrFun ((coord_into _).symm.trans (congrArg coord hh)) i

/-- The lift meets every fiber, including the ones over the branch
values of the modular invariant map. -/
theorem exists_lift (ha : Injective A.mulVec) (he : ∀ i, 0 < e i) :
    ∃ Y : Subvariety (power k).X, sdim Y = (d : ℤ) ∧
      Invariants '' (Y : Set (power k).X) = range (powered A e) := by
  let f := regular A e
  let T := f.imageClosure (whole (target d).X)
  have hd : sdim T = (d : ℤ) :=
    (f.sdim_imageClosure_of_finite_fibers (finite_powered A e ha he) _).trans (AffinePrincipal.dimension _ _)
  have hc : coord ∘ (into ∘ powered A e ∘ coord) ∘ (target d).M.value = powered A e ∘ PeriodAffine.coords :=
    funext fun x => coord_into _
  have hp : IsProperMap (coord ∘ (into ∘ powered A e ∘ coord) ∘ (target d).M.value) := by
    rw [hc]
    exact (proper_powered A e ha he).comp PeriodAffine.coords.isProperMap
  obtain ⟨Y, hy, ht⟩ := lift T
  dsimp only [T] at ht
  rw [exact_image f hp (whole (target d).X)] at ht
  refine ⟨Y, hy.trans hd, Subset.antisymm ?_ ?_⟩
  · rintro u ⟨x, hx, rfl⟩
    obtain ⟨t, _, hu⟩ := ht.subset (mem_image_of_mem _ hx)
    exact ⟨coord t, (coord_into _).symm.trans ((congrArg coord hu).trans (coord_into _))⟩
  rintro u ⟨t, rfl⟩
  obtain ⟨x, hx, hv⟩ := ht.symm.subset (mem_image_of_mem _ (show into t ∈ (whole (target d).X : Set _) from mem_univ _))
  change into (Invariants x) = into (powered A e (coord (into t))) at hv
  rw [coord_into] at hv
  exact ⟨x, hx, (coord_into _).symm.trans ((congrArg coord hv).trans (coord_into _))⟩

end
end ZilberPink.Legendre.PowerSections

/-!
## Interpolation at distinct rational nodes

For k linear forms in d variables such that any d are independent,
a rational matrix recovers every form from the chosen d. The
rectangular Vandermonde matrices give examples in every dimension.
-/

namespace ZilberPink.Legendre.PowerSections

open Set Function Coordinates Factors TriangleCusp HeckeExcess
noncomputable section
variable {k d : ℕ}
variable (A : Matrix (Fin k) (Fin d) ℚ)
local notation "ι" => Rat.castHom ℂ

def interpolation (e : Fin k → ℕ) (he : ∀ i, 0 < e i)
    (hs : ∀ i j, j < i → d * e j < e i) : Rule k d where
  exp := e
  exp_pos := he
  separated := hs
  coeff p := A * (A.submatrix p id)⁻¹

private theorem recover (p : Fin d ↪ Fin k) (h : (A.submatrix p id).det ≠ 0) (t : Vec d) :
    ((A.submatrix p id)⁻¹.map ι).mulVec ((A.map ι).mulVec t ∘ p) = t := by
  let M := A.submatrix p id
  change (M⁻¹.map ι).mulVec ((M.map ι).mulVec t) = t
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr h)]
  simp

theorem forms_injective (h : ∀ p : Fin d ↪ Fin k, (A.submatrix p id).det ≠ 0) (hd : d ≤ k) :
    Injective (A.map ι).mulVec := by
  let p := Fin.castLEEmb hd
  intro x y he
  rw [← recover A p (h p) x, ← recover A p (h p) y, he]

theorem fits_forms (h : ∀ p : Fin d ↪ Fin k, (A.submatrix p id).det ≠ 0)
    (e : Fin k → ℕ) (he : ∀ i, 0 < e i) (hs : ∀ i j, j < i → d * e j < e i) (t : Vec d) :
    (interpolation A e he hs).Fits (fun i => (A.map ι).mulVec t i ^ e i) := by
  refine ⟨(A.map ι).mulVec t, fun _ => rfl, fun p i => ?_⟩
  change (A.map ι).mulVec t i = ((A * (A.submatrix p id)⁻¹).map ι).mulVec ((A.map ι).mulVec t ∘ p) i
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, recover A p (h p)]

def nodes (k d : ℕ) : Matrix (Fin k) (Fin d) ℚ := fun i a => (i.val : ℚ) ^ a.val

theorem nodes_minor (p : Fin d ↪ Fin k) : ((nodes k d).submatrix p id).det ≠ 0 := by
  change (Matrix.vandermonde (fun a => ((p a).val : ℚ))).det ≠ 0
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  exact fun x y he => p.injective (Fin.ext (Nat.cast_injective he))

def exponents (d : ℕ) (i : Fin k) : ℕ := (d+1)^i.val

theorem exponents_pos (i : Fin k) : 0 < exponents d i := pow_pos (by omega) _

theorem exponents_separated (i j : Fin k) (h : j < i) : d * exponents d j < exponents d i := by
  refine (mul_lt_mul_of_pos_right (Nat.lt_succ_self d) (exponents_pos j)).trans_le ?_
  change (d+1) * (d+1)^j.val ≤ (d+1)^i.val
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by omega) h

end
end ZilberPink.Legendre.PowerSections

/-!
## Roots of unity are not singular moduli

Except at the two smallest discriminants, the principal conjugate
has norm greater than one by the explicit cusp estimate.
-/

namespace ZilberPink.Legendre.PowerSections
open CM Delta
noncomputable section

theorem nonCM_root {x : ℂ} {n : ℕ} (hn : 0 < n) (he : jInvariant x ^ n = 1) :
    x ∉ exceptional := by
  intro hx
  obtain ⟨σ, hσ⟩ := conjugate_dominant hx
  have hu : ‖J (principal (discIndex x)) + 768‖ = 1 := by
    rw [← hσ, ← map_jInvariant]
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, he, map_one]) hn.ne'
  have hz := primitivePoints_subset _ (mem_discIndex hx).2
  by_cases hm : discIndex x < 7
  · rcases index_small hz hm with hh | hh
    · rw [hh, J_principal_three] at hu
      norm_num at hu
    rw [hh, principal_four, J_I] at hu
    norm_num at hu
  let z := principal (discIndex x)
  have hp : 0 < z.im := points_upper (primitivePoints_subset _ (principal_mem_primitivePoints hz))
  have hq := norm_nome_seven (le_of_not_gt hm)
  have hb : ‖h z‖ ≤ 2 := by
    have ht : ‖nome z‖ ≤ 1 / 62 := hq
    linarith only [norm_h_bound hp ht, pow_le_pow_left₀ (norm_nonneg _) ht 2]
  have ha : 14 ≤ ‖h z + 16‖ := by
    have hv := norm_sub_norm_le (16 : ℂ) (-h z)
    rw [sub_neg_eq_add, add_comm, norm_neg, show ‖(16 : ℂ)‖ = 16 by norm_num] at hv
    linarith only [hb, hv]
  have hv := congrArg norm (J_mul_h hp)
  rw [norm_mul, norm_pow, hu, one_mul] at hv
  linarith only [hb, hv, pow_le_pow_left₀ (by norm_num) ha 3]

end
end ZilberPink.Legendre.PowerSections

/-!
## Finite intersections in every positive dimension

At the origin all factors have CM. At the constant polynomials
whose values are N-th roots of unity all the invariants coincide.
Taking exponents (N+1)^i with N at least the dimension gives
arbitrarily many such collisions at fixed dimension and rank.
-/

namespace ZilberPink.Legendre.PowerSections
open Set Coordinates ModelObj Factors TriangleCusp HeckeExcess RankSections AffineLine
noncomputable section
variable {k d N : ℕ}
local notation "ι" => Rat.castHom ℂ

private theorem rank_zero (x : (power k).X) (he : Invariants x = 0) :
    (joint k).V.pointOrbitRank x = 0 := by
  apply ((DisjointCusp.ordinary_decomposition k).point_zero_iff x).mpr
  intro i
  let z := parameters x i
  have hn : z ∉ twice := coord_notMem _
  have hz : z ≠ 0 ∧ z ≠ 1 := by simpa [twice] using hn
  exact Reciprocal.exceptional_of_root ((jInvariant_eq_zero hz.1 hz.2).mp (congrFun he i))

private theorem rank_one {x : (power k).X} {c : ℂ} (he : Invariants x = fun _ => c)
    (hn : ∃ a, parameters x a ∉ exceptional) : (joint k).V.pointOrbitRank x = 1 := by
  let u := parameters x
  obtain ⟨a, ha⟩ := hn
  have hl := (ncard_pos (toFinite _)).mpr (show (parameterClasses u).Nonempty from ⟨_, a, ha, rfl⟩)
  have hh : (parameterClasses u).ncard ≤ 1 := by
    apply (ncard_le_one (toFinite _)).mpr
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
    exact (same_class_iff (periods u) i j).mpr (ShiftPlane.periodMatch_of_eq
      (coord_notMem (origin.slot line k i x)) (coord_notMem (origin.slot line k j x))
      ((congrFun he i).trans (congrFun he j).symm))
  rw [rank_ordinary]
  change ((parameterClasses u).ncard : ℤ) = 1
  omega

/-- The invariants are powers of the values of a degree < d
polynomial at 0 through k−1. -/
def family (k d N : ℕ) : Vec d → Vec k := powered ((nodes k d).map ι) (exponents N)

private theorem origin_mem : 0 ∈ range (family k d N) := by
  refine ⟨0, funext fun i => ?_⟩
  simp [family, powered, (exponents_pos (d := N) i).ne']

private theorem root_mem (hd : 0 < d) {u : ℂ} (hu : u^N = 1) :
    (fun _ => u) ∈ range (family k d N) := by
  let a : Fin d := ⟨0, hd⟩
  have hp (n : ℕ) : u ^ ((N+1)^n) = u := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, pow_succ, hu, one_mul]
  refine ⟨Pi.single a u, funext fun i => ?_⟩
  have he : ((nodes k d).map ι).mulVec (Pi.single a u) i = u := by
    simp [Matrix.mulVec_single, nodes, a]
  exact (congrArg (· ^ exponents N i) he).trans (hp i.val)

private theorem card_roots (hn : 0 < N) : (Polynomial.nthRootsFinset N (1 : ℂ)).card = N := by
  have hr := Complex.isPrimitiveRoot_exp N hn.ne'
  rw [Polynomial.nthRootsFinset, Multiset.toFinset_card_of_nodup (hr.nthRoots_nodup one_ne_zero),
    hr.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq _ hn)]

/-- The same irreducible d-dimensional input contains a CM point
and at least N points of orbit dimension one. All its strict drops form a finite set. -/
theorem examples (hd : 0 < d) (hk : d + 2 ≤ k) (hn : d ≤ N) :
    ∃ Y : Subvariety (power k).X, sdim Y = (d : ℤ) ∧
      Invariants '' (Y : Set (power k).X) = range (family k d N) ∧
      (joint k).V.data.a Y = k ∧ (joint k).V.restrictedMonodromyRank Y = k ∧
      let S := locus (excessive (B := power k) (joint k).V Y)
      S.Finite ∧ (∃ x ∈ S, (joint k).V.pointOrbitRank x = 0) ∧
        N ≤ {x ∈ S | (joint k).V.pointOrbitRank x = 1}.ncard := by
  classical
  let A := nodes k d
  let e := exponents (k := k) N
  have hs (i j : Fin k) (h : j < i) : d * e j < e i :=
    (Nat.mul_le_mul_right _ hn).trans_lt (exponents_separated i j h)
  let R := interpolation A e exponents_pos hs
  obtain ⟨Y, hY, he⟩ := exists_lift (A.map ι) e (forms_injective A nodes_minor (by omega)) exponents_pos
  change Invariants '' (Y : Set (power k).X) = range (family k d N) at he
  have hf : ∀ x ∈ (Y : Set (power k).X), R.Fits (Invariants x) := by
    intro x hx
    obtain ⟨t, ht⟩ := he.subset (mem_image_of_mem _ hx)
    rw [← ht]
    exact fits_forms A nodes_minor e exponents_pos hs t
  let V := (joint k).V
  have ha : V.data.a Y = k := R.full hY hd hf
  let S := locus (excessive (B := power k) V Y)
  have hS : S.Finite := R.finite_drops hY hf
  have hi (x) (hx : x ∈ (Y : Set (power k).X)) (hr : V.pointOrbitRank x ≤ 1) : x ∈ S := by
    refine mem_iUnion₂.mpr ⟨point x, ⟨singleton_subset_iff.mpr hx, ?_⟩, rfl⟩
    rw [Variation.source_defect_point, Variation.source_defect_sdim, ha, hY]
    omega
  obtain ⟨x, hx, hz⟩ := he.ge origin_mem
  have hr : V.pointOrbitRank x = 0 := rank_zero x hz
  have hm : V.restrictedMonodromyRank Y = k := by
    have hl := V.stationary_rank_antitone (show point x ≤ Y from singleton_subset_iff.mpr hx)
    dsimp only at hl
    rw [ha, V.domain_point, hr, V.restricted_rank_zero (V.period_point x)] at hl
    have hu := (V.restrictedMonodromyRank_bounds Y).2
    rw [ha] at hu
    omega
  refine ⟨Y, hY, he, ha, hm, hS, ⟨x, hi x hx (by omega), hr⟩, ?_⟩
  let T := {y ∈ S | V.pointOrbitRank y = 1}
  have ht : T.Finite := hS.subset (fun _ hy => hy.1)
  let a : Fin k := ⟨0, by omega⟩
  let f := fun y : (power k).X => Invariants y a
  have hroot : (Polynomial.nthRootsFinset N (1 : ℂ) : Set ℂ) ⊆ f '' T := by
    intro u hu
    have hp := (Polynomial.mem_nthRootsFinset (hd.trans_le hn) _).mp hu
    obtain ⟨y, hy, he'⟩ := he.ge (root_mem hd hp)
    have hb : V.pointOrbitRank y = 1 := rank_one he' ⟨a, nonCM_root (hd.trans_le hn)
      ((congrArg (· ^ N) (congrFun he' a)).trans hp)⟩
    exact ⟨y, ⟨hi y hy hb.le, hb⟩, congrFun he' a⟩
  have hh := (ncard_le_ncard hroot (ht.image f)).trans (ncard_image_le ht)
  rwa [ncard_coe_finset, card_roots (hd.trans_le hn)] at hh

end
end ZilberPink.Legendre.PowerSections

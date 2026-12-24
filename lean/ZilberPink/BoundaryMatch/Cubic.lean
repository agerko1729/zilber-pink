import ZilberPink.BoundaryMatch.SharedPole
import ZilberPink.PeriodFactorCofinite
import ZilberPink.Reciprocal.Example

/-! The centered cubic has a shared pole for every choice of two of its three
coordinates. Approach the center in the third coordinate. The constant
nonzero product and zero sum force the other two to diverge together. -/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj Filter
open scoped Topology
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X} {i j u : Fin k} {b D : ℂ}

private theorem moving_infinite (hi : ¬ ConstantSlot Y i) : (Y : Set (power k).X).Infinite := by
  letI := (power k).M.t1
  apply Y.isIrreducible.isConnected.isPreconnected.infinite_of_nontrivial
  apply not_subsingleton_iff.mp
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  exact fun h => hi ⟨invariant x i, fun p hp => by rw [h hp hx]⟩

private theorem cofinite_slot (hd : sdim Y ≤ 1) (hi : ¬ ConstantSlot Y i) :
    (range (fun p : (Y : Set (power k).X) => invariant p.val i))ᶜ.Finite := by
  let f := jMap ∘ origin.slot line k i
  have hf := regular_jMap.comp (origin.slot_regular line k i)
  rcases hf.finite_or_cofinite_image (sdim_whole ∅).le Y.isClosed with he | he
  · exfalso
    apply moving_infinite hi
    apply (he.biUnion (fun z _ => finite_invariant_fiber hd hi (coord z))).subset
    exact fun p hp => mem_iUnion₂.mpr ⟨f p, ⟨p, hp, rfl⟩, hp, rfl⟩
  apply (he.image coord).subset
  intro z hz
  refine ⟨AffineLine.of (F := ∅) z (by simp), ?_, rfl⟩
  rintro ⟨p, hp, he⟩
  exact hz ⟨⟨p, hp⟩, congrArg coord he⟩

private theorem approach (hd : sdim Y ≤ 1) (hi : ¬ ConstantSlot Y i) (b : ℂ) :
    ∃ l : Filter (power k).X, l.NeBot ∧ (∀ᶠ p in l, p ∈ (Y : Set (power k).X)) ∧
      Tendsto (fun p => invariant p i) l (𝓝 b) := by
  let s := fun p : (Y : Set (power k).X) => invariant p.val i
  have hr : (range s)ᶜ.Finite := cofinite_slot hd hi
  let l := comap s (𝓝 b)
  have : l.NeBot := comap_neBot_iff_frequently.mpr (by
    simpa using mem_closure_iff_frequently.mp (hr.countable.dense_compl ℂ b))
  exact ⟨map Subtype.val l, inferInstance, eventually_map.mpr (Eventually.of_forall Subtype.property),
    tendsto_map'_iff.mpr tendsto_comap⟩

def centered (b : ℂ) (p : (power k).X) (i : Fin k) := invariant p i - b

/-- This applies in any order of the three slots. -/
theorem cubic_sharedPole (hd : sdim Y ≤ 1) (hm : AllMoving Y)
    (hb : IsIntegral ℤ b) (ho : b ∉ Andre.singular)
    (hs : ∀ p ∈ (Y : Set (power k).X), centered b p i + centered b p j + centered b p u = 0)
    (hp : ∀ p ∈ (Y : Set (power k).X), centered b p i * centered b p j * centered b p u = D) :
    SharedPole Y i j u := by
  have hD : D ≠ 0 := by
    rintro rfl
    apply moving_infinite (hm i)
    apply (((finite_invariant_fiber hd (hm i) b).union
      (finite_invariant_fiber hd (hm j) b)).union (finite_invariant_fiber hd (hm u) b)).subset
    intro p hy
    simpa only [mem_union, mem_setOf_eq, hy, true_and, mul_eq_zero, centered, sub_eq_zero]
      using hp p hy
  obtain ⟨l, hl, hY, hu⟩ := approach hd (hm u) b
  have hz : Tendsto (fun p => ‖centered b p u‖) l (𝓝 0) := by
    simpa [centered] using (hu.sub_const b).norm
  have large (a c : Fin k)
      (he : ∀ p ∈ (Y : Set (power k).X),
        centered b p c = -(centered b p a + centered b p u) ∧
        centered b p a * centered b p c * centered b p u = D) :
      Tendsto (fun p => ‖invariant p a‖) l atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    let K := |M| + ‖b‖ + 1
    have hk : 0 < K := by unfold K; positivity
    have ht : 0 < ‖D‖ / (K*K) := div_pos (norm_pos_iff.mpr hD) (mul_pos hk hk)
    filter_upwards [hY, hz.eventually (gt_mem_nhds zero_lt_one),
      hz.eventually (gt_mem_nhds ht)] with p hpy h₁ h₂
    by_contra! ha
    obtain ⟨hc, h⟩ := he p hpy
    have ha' := norm_sub_le (invariant p a) b
    have hv : ‖centered b p a‖ + 1 ≤ K := by
      unfold K centered
      linarith only [ha, ha', le_abs_self M]
    have hw : ‖centered b p c‖ ≤ K := by
      rw [hc, norm_neg]
      exact (norm_add_le ..).trans ((add_le_add_right h₁.le _).trans hv)
    have ht' := (lt_div_iff₀ (mul_pos hk hk)).mp h₂
    rw [← h, norm_mul, norm_mul, mul_comm _ (K*K)] at ht'
    exact ht'.not_ge (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith only [hv]) hw (norm_nonneg _) hk.le) (norm_nonneg _))
  have hi := large i j fun p h => ⟨by linear_combination hs p h, hp p h⟩
  have hj := large j i fun p h => ⟨by linear_combination hs p h, by linear_combination hp p h⟩
  have hv : Tendsto (fun p => (invariant p i)⁻¹) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hi
  have hr : Tendsto (fun p => invariant p j / invariant p i) l (𝓝 (-1)) := by
    have h := ((hu.const_sub (3*b)).mul hv).sub_const 1
    simp only [mul_zero, zero_sub] at h
    refine h.congr' ?_
    filter_upwards [hY, hi.eventually (eventually_gt_atTop 0)] with p hpy hn
    have he := hs p hpy
    unfold centered at he
    field_simp [norm_pos_iff.mp hn]
    linear_combination -he
  exact ⟨l, b, 2, 2, hl, hY, by decide, by decide, hi, hj, hu,
    by simpa [div_pow] using hr.pow 2, hb, ho⟩

namespace CenteredCubic

open TopologicalSpace

private abbrev A := power 3

def locus (b D : ℂ) : Set (power 3).X :=
  {p | centered b p 0 + centered b p 1 + centered b p 2 = 0 ∧
       centered b p 0 * centered b p 1 * centered b p 2 = D}

theorem closed (b D : ℂ) : IsClosed (locus b D) := by
  let x (i : Fin 3) := MvPolynomial.X i - MvPolynomial.C b
  have hc := (HeckeExcess.closed_test (x 0 + x 1 + x 2)).inter
    (HeckeExcess.closed_test (x 0 * x 1 * x 2 - MvPolynomial.C D))
  simpa only [locus, centered, x, map_add, map_sub, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sub_eq_zero, ← setOf_and] using hc

private theorem infinite (b D : ℂ) : (locus b D).Infinite := by
  intro h
  apply Set.infinite_univ (α := ℂ)
  apply ((h.image (fun p => centered b p 0)).insert 0).subset
  intro t _
  by_cases ht : t = 0
  · exact Or.inl ht
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t^2 - 4*D/t) (by decide : 0 < 2)
  let s : Fin 3 → ℂ := ![t, (z-t)/2, (-z-t)/2]
  obtain ⟨p, hp⟩ := HeckeExcess.surjective_invariants 3 (fun j => s j + b)
  have he (i) : centered b p i = s i := by
    unfold centered
    rw [show invariant p i = s i + b from congrFun hp i, add_sub_cancel_right]
  refine Or.inr ⟨p, ?_, he 0⟩
  simp only [locus, mem_setOf_eq, he]
  change t + (z-t)/2 + (-z-t)/2 = 0 ∧ t * ((z-t)/2) * ((-z-t)/2) = D
  field_simp [ht] at hz
  exact ⟨by ring, by linear_combination -hz / 4⟩

/-- Fixing one nonzero root fixes the remaining coefficient of the monic cubic. -/
private theorem finite_fiber (hD : D ≠ 0) (i : Fin 3) (v : ℂ) :
    {p ∈ locus b D | invariant p i = v}.Finite := by
  let a := (D - (v-b)^3) / (v-b)
  let P := Polynomial.X^3 + Polynomial.C a * Polynomial.X - Polynomial.C D
  have hn : P ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp [P, hD] at this
  have hf : {t : ℂ | P.IsRoot (t-b)}.Finite :=
    (Polynomial.finite_setOf_isRoot hn).preimage (fun _ _ _ _ h => sub_left_inj.mp h)
  apply ((Set.Finite.pi' (fun _ : Fin 3 => hf)).biUnion
    (fun w _ => finite_invariants 3 (into w))).subset
  rintro p ⟨⟨hs, hp⟩, he⟩
  let x := centered b p
  let c := x 0 * x 1 + x 0 * x 2 + x 1 * x 2
  have hr (j : Fin 3) : x j ^ 3 + c * x j = D := by
    have hh : (x j - x 0) * (x j - x 1) * (x j - x 2) = 0 := by fin_cases j <;> simp
    unfold c
    linear_combination hh + (x j)^2 * hs + hp
  have hv := hr i
  rw [show x i = v-b by simp [x, centered, he]] at hv
  have hne : v-b ≠ 0 := by intro h; simp [h] at hv; exact hD hv.symm
  have hc : c = a := (eq_div_iff hne).mpr (by linear_combination hv)
  refine mem_iUnion₂.mpr ⟨invariant p, fun j => ?_, rfl⟩
  change P.eval (x j) = 0
  simpa [P, ← hc, sub_eq_zero] using hr j

private theorem curve {Y : Subvariety A.X} (hD : D ≠ 0)
    (hY : (Y : Set A.X) ⊆ locus b D) (hi : (Y : Set A.X).Infinite) :
    sdim Y = 1 ∧ AllMoving Y := by
  letI := A.M.t1
  have hm : AllMoving Y := by
    rintro i ⟨v, hv⟩
    exact hi ((finite_fiber hD i v).subset fun p hp => ⟨hY hp, hv p hp⟩)
  let f := origin.slot_regular line 3 0
  have hf (y : line.X) : (ProjectiveModel.fiberIn (origin.slot line 3 0) Y y).Finite := by
    apply (finite_fiber hD 0 (jInvariant (coord y))).subset
    rintro x ⟨hx, he⟩
    exact ⟨hY hx, congrArg (jInvariant ∘ coord) he⟩
  have hu : sdim Y ≤ 1 := by
    rw [← f.dimension_of_finite_fiberIn Y hf, ← sdim_whole twice]
    exact (sdim_strictMono line.smooth.1).monotone (le_whole _)
  obtain ⟨p, hp⟩ := Y.isIrreducible.nonempty
  have hl : ZilberPink.point p < Y :=
    lt_of_le_of_ne (singleton_subset_iff.mpr hp) (fun h => hi (h ▸ finite_singleton p))
  have := (Int.natCast_nonneg _).trans_lt (sdim_strictMono A.smooth.1 hl)
  exact ⟨by omega, hm⟩

theorem exists_curve (b : ℂ) (hD : D ≠ 0) :
    ∃ Y : Subvariety (power 3).X, sdim Y = 1 ∧ AllMoving Y ∧
      (Y : Set (power 3).X) ⊆ locus b D := by
  letI := A.M.noetherian
  obtain ⟨S, hs, hc, hr, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible (closed b D)
  obtain ⟨T, ht, hi⟩ : ∃ T ∈ S, T.Infinite := by
    by_contra! h
    exact infinite b D (he.symm ▸ hs.sUnion h)
  let Y : Subvariety A.X := ⟨T, hr T ht, hc T ht⟩
  have hy : (Y : Set A.X) ⊆ locus b D := he.symm ▸ subset_sUnion_of_mem ht
  obtain ⟨hd, hm⟩ := curve hD hy hi
  exact ⟨Y, hd, hm, hy⟩

open private integral_obstruction from ZilberPink.Reciprocal.Example

/-- A generic period match would make D divisible by arbitrarily chosen
algebraic integers. The cofinite first projection supplies the choices. -/
theorem full_rank {Y : Subvariety (power 3).X} (hb : IsIntegral ℤ b) (hD : D ≠ 0)
    (hd : sdim Y ≤ 1) (hm : AllMoving Y) (hy : (Y : Set (power 3).X) ⊆ locus b D) :
    (TriangleCusp.joint 3).V.data.a Y = 3 := by
  obtain ⟨t, _, p, hr⟩ := (ordinary_decomposition 3).domain_pattern (origin.slot_regular line 3) Y
  have hf : Free (values (origin.slot line 3) t) := by
    constructor
    · exact fun i hi => hm i ⟨_, fun x hx => congrArg jInvariant (p.fixed i hi x hx)⟩
    intro i j hn h
    let O := CM.O.toSubring
    have divides (a : ℂ) (ha : a ≠ 0) (ha' : a ∈ O) : ∃ y ∈ O, D = a*y := by
      have hi : Function.Injective (fun n : ℕ => (n:ℂ)*a + b) := by
        intro n m he
        exact_mod_cast mul_right_cancel₀ ha (add_right_cancel he)
      obtain ⟨n, x, hx⟩ : ∃ (n : ℕ) (x : (Y : Set A.X)), invariant x.val i = (n:ℂ)*a + b := by
        by_contra he
        apply Set.infinite_range_of_injective hi
        apply (cofinite_slot hd (hm i)).subset
        rintro _ ⟨n, rfl⟩ ⟨x, hx⟩
        exact he ⟨n, x, hx⟩
      let X := centered b x.val
      have he : X i = (n:ℂ)*a := by simp [X, centered, hx]
      have h₁ : X i ∈ O := he.symm ▸ O.mul_mem (natCast_mem O n) ha'
      have h₂ : X j ∈ O := by
        apply O.sub_mem _ hb
        apply (periodMatch_iff O (coord_notMem _) (coord_notMem _) (p.related x.property h)).mp
        change invariant x.val i ∈ O
        rw [hx, ← he]
        exact O.add_mem h₁ hb
      obtain ⟨hs, hp⟩ := hy x.property
      have hh : D = X i * X j * (-(X i + X j)) := by
        have he (i j u : Fin 3) (hs : X i + X j + X u = 0) (hp : X i * X j * X u = D) :
            D = X i * X j * (-(X i + X j)) := by linear_combination X i * X j * hs - hp
        have h₀ := he 0 1 2 hs hp
        have h₁ := he 0 2 1 (by linear_combination hs) (by linear_combination hp)
        have h₂ := he 1 2 0 (by linear_combination hs) (by linear_combination hp)
        fin_cases i <;> fin_cases j <;> first | exact (hn rfl).elim | grind
      refine ⟨n * X j * (-(X i + X j)), O.mul_mem (O.mul_mem (natCast_mem O n) h₂)
        (O.neg_mem (O.add_mem h₁ h₂)), ?_⟩
      rw [hh, he]
      ring
    obtain ⟨y, hy, he⟩ := divides 1 one_ne_zero O.one_mem
    have hDO : D ∈ O := by simpa [he] using hy
    obtain ⟨z, hz, he⟩ := divides (D*2) (mul_ne_zero hD two_ne_zero) (O.mul_mem hDO (natCast_mem O 2))
    apply integral_obstruction (a := 1) (b := 2) (by decide) (by decide) hz
    apply mul_left_cancel₀ hD
    push_cast
    linear_combination -he
  rw [hf.rank, Nat.card_fin] at hr
  exact hr

/-- The product may be any nonzero complex number. -/
theorem finite_optima (hb : IsIntegral ℤ b) (ho : b ∉ Andre.singular) (hD : D ≠ 0)
    {T : Set (power 3).X} (hc : IsClosed T) (ht : T ⊆ locus b D) :
    (optima (TriangleCusp.joint 3).V.data.e (inside T)).Finite := by
  letI := A.M.noetherian
  obtain ⟨S, hs, hcl, hir, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  apply Set.Finite.subset _ (optima_inside_sUnion_subset _ hs hcl)
  apply hs.biUnion
  intro U hU
  by_cases hi : U.Finite
  · have h : (inside U).Finite := hi.powerset.preimage SetLike.coe_injective.injOn
    exact h.subset fun _ h => h.1
  let Y : Subvariety A.X := ⟨U, hir U hU, hcl U hU⟩
  have hy : (Y : Set A.X) ⊆ locus b D := (subset_sUnion_of_mem hU).trans ht
  obtain ⟨hd, hm⟩ := curve hD hy hi
  have h : SharedPole Y 0 1 2 := cubic_sharedPole hd.le hm hb ho
    (fun _ hp => (hy hp).1) (fun _ hp => (hy hp).2)
  exact h.finite_triple hd.le (by decide)

end CenteredCubic
end
end ZilberPink.Legendre.ModularValuation

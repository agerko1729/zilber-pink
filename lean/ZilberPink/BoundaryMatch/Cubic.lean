import ZilberPink.BoundaryMatch.Ramification
import ZilberPink.PeriodFactorCofinite
import ZilberPink.Reciprocal.Example

/-!
# The centered cubic

Every irreducible component has dimension one and Hodge orbit
dimension three when the centered product is nonzero. Both statements
allow any complex center. For finiteness, approach the center in
one slot. The constant product and zero sum force the other two to
diverge together, giving the shared pole required by the criterion.
-/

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
    (ho : b ∉ Andre.singular)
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
    by simpa [div_pow] using hr.pow 2, ho⟩

namespace CenteredCubic

open TopologicalSpace

private abbrev A := power 3

def locus (b D : ℂ) : Set (power 3).X :=
  {p | centered b p 0 + centered b p 1 + centered b p 2 = 0 ∧
       centered b p 0 * centered b p 1 * centered b p 2 = D}

private theorem cuts (b D : ℂ) : ∃ P Q : PrimeChart.Pol 3,
    locus b D = {p : A.X | MvPolynomial.eval (invariant p) P = 0} ∩
      {p | MvPolynomial.eval (invariant p) Q = 0} := by
  let x (i : Fin 3) := MvPolynomial.X i - MvPolynomial.C b
  refine ⟨x 0 + x 1 + x 2,x 0 * x 1 * x 2 - MvPolynomial.C D,?_⟩
  simp only [locus, centered, x, map_add, map_sub, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sub_eq_zero, ← setOf_and]

theorem closed (b D : ℂ) : IsClosed (locus b D) := by
  obtain ⟨P,Q,h⟩ := cuts b D
  rw [h]
  exact (HeckeExcess.closed_test P).inter (HeckeExcess.closed_test Q)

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

private def test (b D : ℂ) (x y : ℂ) := (x-b) * (y-b) * (2*b-x-y) - D

private theorem tests {v : Fin 3 → ℂ}
    (h : (v 0 - b) + (v 1 - b) + (v 2 - b) = 0 ∧ (v 0 - b) * (v 1 - b) * (v 2 - b) = D)
    {i j : Fin 3} (hn : i ≠ j) : test b D (v i) (v j) = 0 := by
  have he : test b D (v i) (v j) =
      (v 0 - b) * (v 1 - b) * (v 2 - b) - D -
        (v i - b) * (v j - b) * ((v 0 - b) + (v 1 - b) + (v 2 - b)) := by
    unfold test
    fin_cases i <;> fin_cases j <;> first | exact (hn rfl).elim | ring!
  rw [he,h.1,h.2,sub_self,mul_zero,sub_zero]

open CM Delta in
/-- A fixed Hecke sheet gives a finite second value even at first value b.
The equation on the projection assumes the nonzero value -D there. -/
private theorem countable_first (b : ℂ) (hD : D ≠ 0) :
    {x : ℂ | ∃ y N, 0 < N ∧ Correspondence N x y ∧ test b D x y = 0}.Countable := by
  let j := fun z => Delta.J z + 768
  obtain ⟨t,h₀,h₁,he⟩ := exists_jInvariant b
  let z := (Patch.pick t).value t
  have hz := (Patch.pick t).positive_value (Patch.covers h₀ h₁)
  have hj : j z = b := (J_patch _ (Patch.covers h₀ h₁)).trans he
  let F (g : {g : MatZ // 0 < g.det}) := fun w => test b D (j w) (j (frac g.val w))
  have h (g : {g : MatZ // 0 < g.det}) : (j '' {w | F g w = 0 ∧ 0 < w.im}).Countable := by
    have ha : AnalyticOnNhd ℂ (F g) {w | 0 < w.im} := by
      intro w hw
      have hu : AnalyticAt ℂ j w := (Delta.modular_J.analytic _ hw).add analyticAt_const
      have hv : AnalyticAt ℂ (j ∘ frac g.val) w :=
        ((Delta.modular_J.analytic _ (frac_pos g.property hw)).add analyticAt_const).comp (analytic_frac g.property hw)
      exact (((hu.sub analyticAt_const).mul (hv.sub analyticAt_const)).mul
        ((analyticAt_const.sub hu).sub hv)).sub analyticAt_const
    have hn : F g z ≠ 0 := by simp [F,hj,test,hD]
    exact (HeckeLift.analytic_count (convex_halfSpace_im_gt 0).isPreconnected ha (fun h => hn (h z hz))).image j
  letI : Countable MatZ := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  apply (countable_iUnion h).mono
  rintro x ⟨y,N,hN,⟨w,hw,rfl,g,hg,rfl⟩,he⟩
  exact mem_iUnion.mpr ⟨⟨g,by rw [hg];exact_mod_cast hN⟩,w,⟨he,hw⟩,rfl⟩

/-- Generic independence holds for all centers, including singular
moduli. Persistent matches contradict the cofinite projection. -/
theorem full_rank {Y : Subvariety (power 3).X} (hD : D ≠ 0)
    (hd : sdim Y ≤ 1) (hm : AllMoving Y) (hy : (Y : Set (power 3).X) ⊆ locus b D) :
    (TriangleCusp.joint 3).V.data.a Y = 3 := by
  obtain ⟨t, _, p, hr⟩ := (ordinary_decomposition 3).domain_pattern (origin.slot_regular line 3) Y
  have hf : Free (values (origin.slot line 3) t) := by
    constructor
    · exact fun i hi => hm i ⟨_, fun x hx => congrArg jInvariant (p.fixed i hi x hx)⟩
    intro i j hn h
    let s := range (fun x : (Y : Set A.X) => invariant x.val i)
    have hc : s.Countable := by
      apply (countable_first b hD).mono
      rintro _ ⟨x,rfl⟩
      obtain ⟨N,hN,hc⟩ :=
        (IsogenyHeight.periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mp (p.related x.property h)
      exact ⟨invariant x.val j,N,hN,hc,tests (hy x.property) hn⟩
    have hu : (univ : Set ℂ).Countable := by simpa [s] using hc.union (cofinite_slot hd (hm i)).countable
    exact Set.not_countable_univ (α:=ℝ) (hu.preimage Complex.ofReal_injective)
  rw [hf.rank, Nat.card_fin] at hr
  exact hr

open private analytic_cut from ZilberPink.Reciprocal.Example

/-- The two defining equations cannot isolate a point in the threefold. -/
theorem component {Y : Subvariety (power 3).X} (hD : D ≠ 0)
    (hY : Y ∈ maximalMembers (inside (locus b D))) :
    sdim Y = 1 ∧ AllMoving Y ∧ (TriangleCusp.joint 3).V.data.a Y = 3 := by
  letI := A.M.noetherian
  letI := A.M.t1
  have hi : (Y : Set A.X).Infinite := by
    apply Y.isIrreducible.isConnected.isPreconnected.infinite_of_nontrivial
    apply not_subsingleton_iff.mp
    intro h
    obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
    have he : Y = ZilberPink.point x := SetLike.coe_injective (h.eq_singleton_of_mem hx)
    subst Y
    obtain ⟨T,hT,hn,hs⟩ := exists_component_isolation (closed b D) hY
    have hxT : x ∉ T := fun h => hn (singleton_subset_iff.mpr h)
    obtain ⟨P,Q,hc⟩ := cuts b D
    have hv : x ∈ locus b D := hY.1 hx
    rw [hc] at hv
    have hd := ProjectiveModel.sdim_le_of_isolated_cut (Y:=whole A.X) (mem_univ x)
      (analytic_cut P x) (analytic_cut Q x)
      ((A.M.near_of_isOpen hT.isOpen_compl hxT).mono fun y hy _ h₁ h₂ =>
        (hs (show y ∈ locus b D from hc.symm ▸
          ⟨(congrFun h₁ 0).trans hv.1,(congrFun h₂ 0).trans hv.2⟩)).resolve_right hy)
    rw [HeckeExcess.dimension_whole 3] at hd
    omega
  obtain ⟨hd,hm⟩ := curve hD hY.1 hi
  exact ⟨hd,hm,full_rank hD hd.le hm hY.1⟩

theorem exists_curve (b : ℂ) (hD : D ≠ 0) :
    ∃ Y : Subvariety (power 3).X, sdim Y = 1 ∧ AllMoving Y ∧
      (Y : Set (power 3).X) ⊆ locus b D := by
  letI := A.M.noetherian
  letI := A.M.t1
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (1-4*D) (by decide : 0 < 2)
  let s : Fin 3 → ℂ := ![1,(z-1)/2,(-z-1)/2]
  obtain ⟨p,hp⟩ := HeckeExcess.surjective_invariants 3 (fun j => s j + b)
  have he (i) : centered b p i = s i := add_sub_cancel_right (s i) b ▸
    congrArg (fun v => v - b) (congrFun hp i)
  have hx : p ∈ locus b D := by
    simp only [locus,mem_setOf_eq,he]
    change 1 + (z-1)/2 + (-z-1)/2 = 0 ∧ 1 * ((z-1)/2) * ((-z-1)/2) = D
    exact ⟨by ring,by linear_combination -hz / 4⟩
  obtain ⟨Y,hY,_⟩ := exists_maximal_inside (closed b D) (Z:=ZilberPink.point p) (singleton_subset_iff.mpr hx)
  obtain ⟨hd,hm,_⟩ := component hD hY
  exact ⟨Y,hd,hm,hY.1⟩

/-! ## The CM center zero -/

section

variable {I : Type} {X Y Z : I → ℂ} {l : Filter I}

private theorem large (hd : D ≠ 0) (hz : Tendsto Z l (𝓝 0))
    (h : ∀ᶠ t in l, X t + Y t + Z t = 0 ∧ X t * Y t * Z t = D) :
    Tendsto (fun t => ‖X t‖) l atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have ht : Tendsto (fun t => |b| * (|b| + ‖Z t‖) * ‖Z t‖) l (𝓝 0) := by
    simpa using ((hz.norm.const_add |b|).const_mul |b|).mul hz.norm
  filter_upwards [h, ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hd))] with t he hlt
  by_contra! hx
  have hu : ‖X t‖ ≤ |b| := hx.le.trans (le_abs_self b)
  have hv : ‖Y t‖ ≤ |b| + ‖Z t‖ := by
    rw [show Y t = -(X t + Z t) by linear_combination he.1, norm_neg]
    exact (norm_add_le ..).trans (add_le_add_left hu _)
  rw [←he.2, norm_mul, norm_mul] at hlt
  exact hlt.not_ge (mul_le_mul_of_nonneg_right (mul_le_mul hu hv (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _))

private theorem contact (hd : D ≠ 0) (hz : Tendsto Z l (𝓝 0))
    (h : ∀ᶠ t in l, X t + Y t + Z t = 0 ∧ X t * Y t * Z t = D)
    (hx : Tendsto (fun t => ‖X t‖) l atTop) :
    Tendsto (fun t => (X t)⁻¹^3 / Z t) l (𝓝 0) ∧
    Tendsto (fun t => (Y t^2 / X t^2 - 1)^3 / Z t) l (𝓝 0) := by
  have h₀ : ∀ᶠ t in l, X t ≠ 0 ∧ Y t ≠ 0 ∧ Z t ≠ 0 := h.mono fun _ ht => by
    simpa [mul_ne_zero_iff, and_assoc] using (ne_of_eq_of_ne ht.2 hd)
  have hi : Tendsto (fun t => (X t)⁻¹) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hx
  have hr : Tendsto (fun t => Y t / X t) l (𝓝 (-1)) := by
    have hv := (hz.neg.mul hi).sub_const 1
    rw [mul_zero, zero_sub] at hv
    refine hv.congr' ?_
    filter_upwards [h, h₀] with t ht hn
    field_simp [hn.1]
    linear_combination -ht.1
  constructor
  · have hv := (hi.mul hr).div_const D
    rw [zero_mul, zero_div] at hv
    refine hv.congr' ?_
    filter_upwards [h, h₀] with t ht hn
    rw [←ht.2]
    field_simp [hn.1, hn.2.1, hn.2.2]
  have hv := (hz.pow 2).mul ((hi.mul (hr.const_sub 1)).pow 3)
  rw [zero_pow two_ne_zero, zero_mul] at hv
  refine hv.congr' ?_
  filter_upwards [h, h₀] with t ht hn
  have he : Y t^2 / X t^2 - 1 = Z t * ((X t)⁻¹ * (1 - Y t / X t)) := by
    field_simp [hn.1]
    linear_combination (Y t - X t)*ht.1
  rw [he, mul_pow]
  field_simp [hn.2.2]

theorem contact_zero {Y : Subvariety (power 3).X} (hD : D ≠ 0) (hd : sdim Y ≤ 1)
    (hm : AllMoving Y) (hY : (Y : Set (power 3).X) ⊆ locus 0 D) : ContactPole Y 0 1 2 := by
  obtain ⟨l, hl, hy, hz⟩ := approach hd (hm 2) 0
  let x := fun p : (power 3).X => invariant p 0
  let y := fun p : (power 3).X => invariant p 1
  let z := fun p : (power 3).X => invariant p 2
  have h : ∀ᶠ t in l, x t + y t + z t = 0 ∧ x t * y t * z t = D :=
    hy.mono fun t ht => by simpa only [locus, mem_setOf_eq, centered, sub_zero] using hY ht
  have h' : ∀ᶠ t in l, y t + x t + z t = 0 ∧ y t * x t * z t = D :=
    h.mono fun t ht => by rwa [add_comm (y t), mul_comm (y t)]
  have hx := large hD hz h
  have hv := large hD hz h'
  obtain ⟨h₁, hr⟩ := contact hD hz h hx
  refine ⟨l, 0, 2, 2, 3, hl, hy, by decide, by decide, by decide, hx, hv, hz, ?_⟩
  simp only [sub_zero, map_zero]
  exact ⟨h₁, (contact hD hz h' hv).1, hr, fun _ => CM.TwoPoles.ramified_zero⟩

end

/-- Every complex center is allowed. -/
theorem finite_all_centers (hD : D ≠ 0)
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
  by_cases hb : b ∈ Andre.singular
  swap
  · have h : SharedPole Y 0 1 2 := cubic_sharedPole hd.le hm hb
      (fun _ hp => (hy hp).1) (fun _ hp => (hy hp).2)
    exact h.finite_triple hd.le (by decide)
  obtain ⟨l, hl, hY', hu⟩ := approach hd.le (hm 2) b
  letI := hl
  let x := fun i p => centered b (p : (power 3).X) i
  have hz : Tendsto (x 2) l (𝓝 0) := by simpa [x, centered] using hu.sub_const b
  have hp : ∀ᶠ p in l, x 0 p + x 1 p + x 2 p = 0 ∧ x 0 p * x 1 p * x 2 p = D := hY'.mono fun _ h => hy h
  have hq : ∀ᶠ p in l, x 1 p + x 0 p + x 2 p = 0 ∧ x 1 p * x 0 p * x 2 p = D :=
    hp.mono fun p h => by rwa [add_comm (x 1 p), mul_comm (x 1 p)]
  have shift {i : Fin 3} (h : Tendsto (fun p => ‖x i p‖) l atTop) :
      Tendsto (fun p => ‖invariant p i‖) l atTop := by
    refine tendsto_atTop.mpr fun K => ?_
    filter_upwards [h.eventually (eventually_ge_atTop (K + ‖b‖))] with p hp
    exact le_of_add_le_add_right (hp.trans (norm_sub_le (invariant p i) b))
  exact finite_triple_of_two_poles_cm hd.le (by decide : (0 : Fin 3) ≠ 1) hY'
    (shift (large hD hz hp)) (shift (large hD hz hq)) hu hb

/-- The earlier criterion with its original hypotheses. -/
theorem finite_optima (_ho : b ∉ Andre.singular ∨ b = 0) (hD : D ≠ 0)
    {T : Set (power 3).X} (hc : IsClosed T) (ht : T ⊆ locus b D) :
    (optima (TriangleCusp.joint 3).V.data.e (inside T)).Finite :=
  finite_all_centers hD hc ht

end CenteredCubic
end
end ZilberPink.Legendre.ModularValuation

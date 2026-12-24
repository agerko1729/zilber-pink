import Mathlib.LinearAlgebra.Vandermonde
import ZilberPink.CompactCounts.Parametrization
import ZilberPink.GenericPeriodRank

/-!
# Constant vectors in a varying column space

A constant vector that belongs to the column space locally anywhere
on a connected analytic domain belongs to it at every point of
maximal rank.
-/

namespace ZilberPink.Coordinates.Weierstrass
open Set Filter
open scoped Topology
noncomputable section

variable {d h N : ℕ} {U : Set (Vec d)}

private def columns (A : Matrix (Fin h) (Fin N) ℂ) :=
  Submodule.span ℂ (range A.col)

private theorem mem_columns (A : Matrix (Fin h) (Fin N) ℂ) (w : Vec N) (v : Vec h)
    (he : ∀ j, v j = ∑ i, w i * A j i) : v ∈ columns A := by
  have hh : v = ∑ i, w i • A.col i := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact he j
  rw [hh]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

private theorem common_columns {A : Vec d → Matrix (Fin h) (Fin N) ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U) (hn : U.Nonempty)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun y => A y i j) U) :
    ∃ u ∈ U, ∀ v, (∃ s ∈ U, ∀ᶠ t in 𝓝 s, v ∈ columns (A t)) → v ∈ columns (A u) := by
  classical
  let P := fun k => ∃ u ∈ U, (A u).rank = k
  obtain ⟨z,hz⟩ := hn
  obtain ⟨u,hu,hmax⟩ := Nat.findGreatest_spec (A z).rank_le_width (show P (A z).rank from ⟨z,hz,rfl⟩)
  have hle (s) (hs : s ∈ U) : (A s).rank ≤ (A u).rank := by
    rw [hmax]
    exact Nat.le_findGreatest (A s).rank_le_width (show P (A s).rank from ⟨s,hs,rfl⟩)
  refine ⟨u,hu,?_⟩
  rintro v ⟨s,hs,hv⟩
  let B : Vec d → Matrix (Fin h) (Fin (N+1)) ℂ := fun t i => Fin.cons (v i) (A t i)
  have hB (i j) : AnalyticOnNhd ℂ (fun t => B t i j) U :=
    Fin.cases analyticOnNhd_const (fun k => ha i k) j
  have hsub (t) : columns (A t) ≤ columns (B t) :=
    Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨j.succ,rfl⟩)
  have heq (t) (ht : v ∈ columns (A t)) : columns (B t) ≤ columns (A t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Fin.cases ht (fun k => Submodule.subset_span (mem_range_self k)) j
  have hd := (isOpen_dense_analytic_rank ho hc hB ⟨u,hu,le_rfl⟩).2
  let a : U := ⟨s,hs⟩
  obtain ⟨t,ht,hb⟩ := mem_closure_iff_nhds.mp (hd a) _ ((continuous_subtype_val.tendsto a).eventually hv)
  have hr : (B t).rank ≤ (A t).rank := by
    rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono (heq t ht)
  have hru : (B u).rank ≤ (A u).rank := hb.trans (hr.trans (hle t t.property))
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols] at hru
  have hu' : columns (A u) = columns (B u) := Submodule.eq_of_le_of_finrank_le (hsub u) hru
  rw [hu']
  exact Submodule.subset_span ⟨0,rfl⟩

/-- If the first N+1 powers of each constant value have a local
expansion in the same N analytic columns, there are at most N values. -/
theorem card_power_values (E : Finset ℂ) (A : Vec d → Matrix (Fin (N+1)) (Fin N) ℂ)
    (ho : IsOpen U) (hc : IsPreconnected U) (hn : U.Nonempty)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun y => A y i j) U)
    (he : ∀ c ∈ E, ∃ s ∈ U, ∀ᶠ t in 𝓝 s, ∃ w : Vec N, ∀ j : Fin (N+1),
      c ^ j.val = ∑ i, w i * A t j i) : E.card ≤ N := by
  classical
  obtain ⟨u,_,hu⟩ := common_columns ho hc hn ha
  have hm (c) (hc : c ∈ E) : (fun j : Fin (N+1) => c ^ j.val) ∈ columns (A u) := by
    obtain ⟨s,hs,hh⟩ := he c hc
    refine hu _ ⟨s,hs,hh.mono ?_⟩
    rintro t ⟨w,hw⟩
    exact mem_columns (A t) w _ hw
  by_contra! hh
  have hb : N+1 ≤ Fintype.card E := by rw [Fintype.card_coe]; exact hh
  let e := (Fintype.equivFin E).symm
  let v : Vec (N+1) := Subtype.val ∘ e ∘ Fin.castLE hb
  have hi : Function.Injective v := Subtype.val_injective.comp (e.injective.comp (Fin.castLE_injective hb))
  let M := Matrix.vandermonde v
  have hM : M.rank = N+1 := by
    have hdet : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hi
    simpa only [Fintype.card_fin] using (Matrix.linearIndependent_rows_of_det_ne_zero hdet).rank_matrix
  have hr : M.rank ≤ (A u).rank := by
    rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hm (v j) (e (Fin.castLE hb j)).property
  rw [hM] at hr
  exact (Nat.lt_succ_self N).not_ge (hr.trans (by simpa using (A u).rank_le_width))

end
end ZilberPink.Coordinates.Weierstrass

/-!
## Counting constant images on analytic sections of a fiber

The expansion of the first N+1 powers of each coordinate gives
analytic coefficient columns on a common ball. At fixed parameters
these columns bound the number of different constant coordinate values.
-/

namespace ZilberPink.Coordinates.Weierstrass.Sheets
open Set Filter
open scoped Topology
noncomputable section
variable {I : Type} {p n m : ℕ} {l : Filter I} {a : I → Vec p}
  {x : I → Vec n} {S : Set (Vec p × Vec n)} (T : Sheets l a x S)

private theorem constant_values (hx : Tendsto x l (𝓝 0)) {f : Vec n → ℂ}
    (hf : AnalyticAt ℂ f 0) (hc : ∀ᶠ i in l, ∀ᶠ t in 𝓝 (T.free (x i)), f (T.path i t) = f (x i)) :
    ∃ U ∈ l, ∀ E : Finset I, (∀ i ∈ E, i ∈ U) →
      (∀ i ∈ E, ∀ j ∈ E, a i = a j) → (E.image (f ∘ x)).card ≤ T.N := by
  classical
  let F := fun (j : Fin (T.N+1)) (u : Vec p × Vec n) => f u.2 ^ j.val
  have hF (j) : AnalyticAt ℂ (F j) 0 := (hf.comp_of_eq analyticAt_snd rfl).fun_pow _
  choose g hg he using fun j => T.expand (F j) (hF j)
  obtain ⟨r,hr,hg'⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr fun j => (hg j).eventually_analyticAt)
  let V := Metric.ball (0 : Vec T.d) r
  have ht : Tendsto (T.free ∘ x) l (𝓝 0) := by
    simpa only [map_zero] using (T.free.continuous.tendsto 0).comp hx
  let U := {i | ‖T.param (a i)‖ < r ∧ T.free (x i) ∈ V ∧ ∀ᶠ t in 𝓝 (T.free (x i)),
    ∀ j : Fin (T.N+1), f (x i) ^ j.val = ∑ k, T.weight (T.path i t) k * g j (T.param (a i), t) k}
  have hu : U ∈ l := by
    filter_upwards [T.center.eventually (Metric.ball_mem_nhds 0 hr), ht.eventually (Metric.ball_mem_nhds 0 hr),
      hc, eventually_all.mpr he] with i hip hit hic hie
    refine ⟨mem_ball_zero_iff.mp hip, hit, ?_⟩
    filter_upwards [hic, eventually_all.mpr hie] with t hct het j
    rw [← hct]
    exact het j
  refine ⟨U,hu,fun E hE hp => ?_⟩
  rcases E.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  let b := T.param (a i)
  let A : Vec T.d → Matrix (Fin (T.N+1)) (Fin T.N) ℂ := fun t j => g j (b,t)
  have hA (j k) : AnalyticOnNhd ℂ (fun t => A t j k) V := by
    intro t ht
    have hb : (b,t) ∈ Metric.ball 0 r := mem_ball_zero_iff.mpr
      (max_lt (hE i hi).1 (mem_ball_zero_iff.mp ht))
    exact (analyticAt_pi_iff.mp (hg' hb j) k).comp (analyticAt_const.prod analyticAt_id)
  refine card_power_values _ A Metric.isOpen_ball (convex_ball _ _).isPreconnected
    ⟨0,Metric.mem_ball_self hr⟩ hA ?_
  intro c hc
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
  refine ⟨T.free (x j), (hE j hj).2.1, ?_⟩
  have hbj : T.param (a j) = b := congrArg T.param (hp j hj i hi)
  filter_upwards [(hE j hj).2.2] with t he
  rw [hbj] at he
  exact ⟨T.weight (T.path j t),he⟩

/-- A uniform bound on the number of distinct image points on constant
sections in each fiber. Both the sample piece and the bound can be
chosen before fixing the value of the parameters. -/
theorem vertical_bound (hx : Tendsto x l (𝓝 0)) {f : Vec n → Vec m}
    (hf : AnalyticAt ℂ f 0) (hc : ∀ᶠ i in l, ∀ᶠ t in 𝓝 (T.free (x i)), f (T.path i t) = f (x i)) :
    ∃ U ∈ l, ∃ M : ℕ, ∀ E : Finset I, (∀ i ∈ E, i ∈ U) →
      (∀ i ∈ E, ∀ j ∈ E, a i = a j) → InjOn (f ∘ x) E → E.card ≤ M := by
  classical
  let F := fun j t => f t j
  have hF (j) : ∀ᶠ i in l, ∀ᶠ t in 𝓝 (T.free (x i)), F j (T.path i t) = F j (x i) :=
    hc.mono fun _ h => h.mono fun _ h' => congrFun h' j
  choose U hU hb using fun j => T.constant_values hx (analyticAt_pi_iff.mp hf j) (hF j)
  refine ⟨{i | ∀ j, i ∈ U j},eventually_all.mpr hU,T.N^m,fun E hE he hi => ?_⟩
  let A := fun j => E.image (F j ∘ x)
  have hs : E.image (f ∘ x) ⊆ Fintype.piFinset A := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact Fintype.mem_piFinset.mpr fun j => Finset.mem_image_of_mem _ hi
  have ha (j) : (A j).card ≤ T.N := hb j E (fun i hi => hE i hi j) he
  calc
    E.card = (E.image (f ∘ x)).card := (Finset.card_image_iff.mpr hi).symm
    _ ≤ (Fintype.piFinset A).card := Finset.card_le_card hs
    _ = ∏ j, (A j).card := Fintype.card_piFinset A
    _ ≤ ∏ _j : Fin m, T.N := Finset.prod_le_prod' fun j _ => ha j
    _ = T.N^m := by simp

end
end ZilberPink.Coordinates.Weierstrass.Sheets

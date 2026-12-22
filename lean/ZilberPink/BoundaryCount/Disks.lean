import ZilberPink.PointBounds.Disks
import ZilberPink.BoundaryCount.Orders

/-!
# Uniform elimination on a horizontal strip

Away from the marked points, the quotients that eliminate columns
are analytic and uniformly bounded on a relative disk. On disks
of a fixed small radius, translation puts the coefficients in a
compact analytic family. Its independence at the limiting parameter
zero gives uniform control of the zeros and Taylor coefficients.
-/

namespace ZilberPink.IncidenceCount.Strip
open Metric
noncomputable section

variable {I U : Type} [DecidableEq U] {z : I → ℂ} {Y : U → I → ℂ}
    {w : ℂ} {r C : ℝ} {s : Finset U}

theorem eliminate_ratio (hC : 0 ≤ C) (f : s → ℂ → ℂ)
    (he : ∀ i, ∑ j : s, f j (z i) * Y j.val i = 0)
    (j : s) (h : ∀ v ∈ closedBall w r, f j v ≠ 0 ∧
      ∀ l, AnalyticAt ℂ (f l) v ∧ ‖f l v‖ ≤ C * ‖f j v‖) :
    Eliminate z Y s w r C := by
  classical
  let F (i : U) := if hi : i ∈ s then f ⟨i, hi⟩ else (fun _ => 0)
  have hf (i : s) : F i.val = f i := by simp [F, i.property]
  let g l t := -(F l t / f j t)
  refine ⟨j.val, j.property, g, ?_, ?_, fun i hi => ?_⟩
  · intro l v hv
    obtain ⟨hn, ha⟩ := h v hv
    have ht : AnalyticAt ℂ (F l) v := by
      by_cases hl : l ∈ s
      · exact (hf ⟨l, hl⟩).symm ▸ (ha ⟨l, hl⟩).1
      simp only [F, dif_neg hl]
      exact analyticAt_const
    exact (ht.div (ha j).1 hn).neg
  · intro l v hv
    obtain ⟨hn, ha⟩ := h v hv
    by_cases hl : l ∈ s
    · rw [show g l v = -(f ⟨l, hl⟩ v / f j v) by simp [g, F, hl], norm_neg, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)]
      exact (ha ⟨l, hl⟩).2
    simpa [g, F, hl] using hC
  have hn := (h _ hi).1
  apply mul_left_cancel₀ hn
  rw [Finset.mul_sum]
  have ha : ∑ l ∈ s, F l (z i) * Y l i = 0 := by
    rw [←Finset.sum_attach]
    simpa only [Finset.attach_eq_univ, hf] using he i
  have hh := (Finset.sum_erase_add s (fun l => F l (z i)*Y l i) j.property).trans ha
  rw [hf] at hh
  rw [eq_neg_of_add_eq_zero_right hh, ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  unfold g
  field_simp

variable [Fintype U] {T : ℕ}

theorem collect_marks (Good : Finset ℂ → ℂ → ℝ → Prop) (N : ℕ)
    (hsub : ∀ {S S' w r}, S ⊆ S' → Good S' w r → Good S w r)
    (h : ∀ s, T < s.card → ∃ S, S.card ≤ N ∧ ∀ w r, Good S w r → Eliminate z Y s w r C) :
    ∃ S, S.card ≤ 2^Fintype.card U * N ∧ ∀ w r, Good S w r → ∀ s, T < s.card → Eliminate z Y s w r C := by
  classical
  have hf (s : Finset U) : ∃ S, S.card ≤ N ∧ ∀ w r, Good S w r → T < s.card → Eliminate z Y s w r C := by
    by_cases hs : T < s.card
    · obtain ⟨S, hS, he⟩ := h s hs
      exact ⟨S, hS, fun w r h _ => he w r h⟩
    exact ⟨∅, Nat.zero_le _, fun _ _ _ h => (hs h).elim⟩
  choose K hk hh using hf
  refine ⟨Finset.univ.biUnion K, Finset.card_biUnion_le.trans ?_, fun w r h s hs => ?_⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hk j)
  exact hh s w r (hsub (fun _ ha => Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, ha⟩) h) hs

namespace Model
variable {p : ℕ} (M : Model p)

def Relations (d T : ℕ) (z : I → ℂ) (Y : U → I → ℂ) : Prop :=
  ∀ s : Finset U, T < s.card → ∃ P : s → Fin p → Polynomial ℂ,
    (∀ j i, (P j i).natDegree ≤ d) ∧ (∃ j i, P j i ≠ 0) ∧
      ∀ i, ∑ j : s, M.value (P j) (z i) * Y j.val i = 0

theorem far_eliminate (d T : ℕ) (B : ℝ) :
    ∃ A D C : ℝ, 2 ≤ D ∧ 1 ≤ C ∧ ∀ (I : Type) [Fintype I] (z : I → ℂ) (Y : U → I → ℂ),
      (∀ i, |(z i).im| ≤ B ∧ A ≤ (z i).re) → M.Relations d T z Y →
      ∃ S : Finset ℂ, S.card ≤ 2^Fintype.card U*(Fintype.card U*p*(d+2)) + 1 ∧
        ∀ i r, (∀ a ∈ S, D ≤ dist (z i) a ∧ 4*r ≤ dist (z i) a) →
        ∀ s : Finset U, T < s.card → Eliminate z Y s (z i) r C := by
  classical
  obtain ⟨A, D, C, hd, hc, h⟩ := M.ratios d B
  refine ⟨A+B, D, C, hd, hc, ?_⟩
  intro I _ z Y hz hrel
  let E := Finset.univ.image z
  have hb (u) (hu : u ∈ E) : |u.im| ≤ B := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact (hz i).1
  let Good (S : Finset ℂ) w r := w ∈ E ∧ A ≤ w.re-r ∧ ∀ a ∈ S, D ≤ dist w a ∧ 4*r ≤ dist w a
  have hs (s : Finset U) (hs : T < s.card) : ∃ S, S.card ≤ Fintype.card U*p*(d+2) ∧
      ∀ w r, Good S w r → Eliminate z Y s w r C := by
    obtain ⟨P, hp, hn, he⟩ := hrel s hs
    obtain ⟨S, hS, hr⟩ := h s P hp hn E hb
    rw [Fintype.card_coe] at hS
    refine ⟨S, hS.trans (by gcongr; exact Finset.card_le_univ _), ?_⟩
    rintro w r ⟨hw, ha, hu⟩
    obtain ⟨j, hj⟩ := hr w hw (fun a hb => (hu a hb).1)
    refine eliminate_ratio (zero_le_one.trans hc) (fun j => M.value (P j)) he j fun v hv => ?_
    have hv' := mem_closedBall'.mp hv
    have hy : w.re-v.re ≤ dist w v := by
      simpa only [dist_eq_norm, Complex.sub_re] using Complex.re_le_norm (w-v)
    exact hj v (by linarith) (fun a hb => by linarith [(hu a hb).2])
  obtain ⟨S, hS, hg⟩ := collect_marks Good _ (fun h h' => ⟨h'.1, h'.2.1, fun a ha => h'.2.2 a (h ha)⟩) hs
  refine ⟨insert (A:ℂ) S, (Finset.card_insert_le ..).trans (by omega), fun i r h => ?_⟩
  refine hg (z i) r ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, fun a ha => h a (Finset.mem_insert_of_mem ha)⟩
  obtain ⟨hi, hr⟩ := hz i
  have ht := Complex.norm_le_abs_re_add_abs_im (z i-(A:ℂ))
  rw [←dist_eq_norm, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    abs_of_nonneg (by linarith [abs_nonneg (z i).im])] at ht
  linarith [(h _ (Finset.mem_insert_self ..)).2, abs_nonneg (z i).im]

end Model
end
end ZilberPink.IncidenceCount.Strip

namespace ZilberPink.IncidenceCount.Strip
open Set Filter Metric
open scoped Topology
noncomputable section
variable {k M : ℕ} {C δ r : ℝ}

private theorem relative_scale {F : ℂ → ℂ} (h : Relative F 0 δ M C) (hr : 0 < r) (hr' : 3*r ≤ δ) :
    Relative (fun z => F ((r:ℂ)*z)) 0 3 M C := by
  classical
  let p (z : ℂ) := (r:ℂ)*z
  have hp (z w : ℂ) : dist (p z) (p w) = r*dist z w := by
    simp only [p, dist_eq_norm, ←mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hu (z : ℂ) (hz : z ∈ ball 0 3) : p z ∈ ball 0 δ := by
    rw [mem_ball, show (0:ℂ) = p 0 by simp [p], hp]
    exact (mul_lt_mul_of_pos_left hz hr).trans_le (by rwa [mul_comm])
  obtain ⟨S, hS, hcomp⟩ := h
  let q (a : ℂ) := a/(r:ℂ)
  have hq (a) : p (q a) = a := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')
  refine ⟨S.image q, Finset.card_image_le.trans hS, fun z hz w hw ha => ?_⟩
  apply hcomp _ (hu z hz) _ (hu w hw)
  intro a ha'
  have he := ha _ (Finset.mem_image_of_mem q ha')
  rw [←hq a, hp, hp, mul_left_comm]
  exact mul_lt_mul_of_pos_left he hr

variable {U : Type} [Fintype U] (f : Fin k → ℂ × ℂ → ℂ)

def linear (r : ℝ) (t : ℂ) (c : Fin k → ℂ) (z : ℂ) := value f c t ((r:ℂ)*z)

theorem linear_family (hf : ∀ i, AnalyticAt ℂ (f i) (0, 0))
    (hi : ∀ a : Fin k → ℂ, (∀ᶠ z in 𝓝 0, value f a 0 z = 0) → a = 0) :
    ∃ r P p : ℝ, 0 < r ∧ 0 < P ∧ 0 < p ∧ ∃ M : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ t : ℂ, ‖t‖ ≤ r →
        (∀ c, AnalyticOnNhd ℂ (linear f r t c) (ball 0 3)) ∧
        (∀ c, c ≠ 0 → Relative (linear f r t c) 0 3 M C) ∧
        (∀ c : U → Fin k → ℂ, ‖c‖ = 1 → Effective P p (fun z j => linear f r t (c j) z)) := by
  classical
  obtain ⟨d, hd, ha⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr fun i => (hf i).eventually_analyticAt)
  obtain ⟨δ, hδ, M, C, hC, h⟩ := uniform_disk_family hf hi
  let r := min d δ / 4
  have hr : 0 < r := by unfold r; positivity
  have hd' : 3*r < d := by unfold r; linarith [min_le_left d δ]
  have hδ' : 3*r < δ := by unfold r; linarith [min_le_right d δ]
  have hh (t : ℂ) (ht : ‖t‖ ≤ r) (z : ℂ) (hz : z ∈ ball 0 3) (i : Fin k) :
      AnalyticAt ℂ (f i) (t, (r:ℂ)*z) := by
    refine ha (max_lt ?_ ?_) i
    · rw [dist_zero_right]; linarith
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr).trans (by rwa [mul_comm])
  have han (t : ℂ) (ht : ‖t‖ ≤ r) c : AnalyticOnNhd ℂ (linear f r t c) (ball 0 3) := by
    intro z hz
    unfold linear value
    refine Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_
    have he : AnalyticAt ℂ (fun a : ℂ => (t, (r:ℂ)*a)) z := analyticAt_const.prod (analyticAt_const.mul analyticAt_id)
    exact (hh t ht z hz j).comp_of_eq he rfl
  have hrel (t : ℂ) (ht : ‖t‖ ≤ r) c (hc : c ≠ 0) : Relative (linear f r t c) 0 3 M C :=
    relative_scale (h t (by linarith) c hc) hr hδ'.le
  let W := ℂ × (U → Fin k → ℂ)
  let A : Set W := closedBall 0 r ×ˢ sphere 0 1
  let F (a : W) z j := linear f r a.1 (a.2 j) z
  have hcon (a) (ha : a ∈ A) (z : ℂ) (hz : z ∈ ball 0 3) :
      ContinuousAt (fun p : W × ℂ => F p.1 p.2) (a, z) := by
    refine continuousAt_pi.mpr fun j => ?_
    unfold F linear value
    apply tendsto_finsetSum
    intro i _
    have hl : ContinuousAt (fun p : W × ℂ => p.1.2 j i) (a, z) := by unfold W; fun_prop
    have hu : ContinuousAt (fun p : W × ℂ => (p.1.1, (r:ℂ)*p.2)) (a, z) := by unfold W; fun_prop
    exact hl.mul ((hh a.1 (mem_closedBall_zero_iff.mp ha.1) z hz i).continuousAt.comp_of_eq hu rfl)
  have hb (a) (ha : a ∈ A) : ∃ j, Relative (fun z => F a z j) 0 3 M C := by
    obtain ⟨j, hj⟩ : ∃ j, a.2 j ≠ 0 := by
      by_contra! he
      have hu := mem_sphere_zero_iff_norm.mp ha.2
      rw [show a.2 = 0 from funext he, norm_zero] at hu
      exact zero_ne_one hu
    exact ⟨j, hrel _ (mem_closedBall_zero_iff.mp ha.1) _ hj⟩
  obtain ⟨P, p, hP, hp, hb⟩ := compact_effective (P:=A) ((isCompact_closedBall ..).prod (isCompact_sphere ..))
    F hcon (fun a ha j => han _ (mem_closedBall_zero_iff.mp ha.1) (a.2 j)) hb
  exact ⟨r, P, p, hr, hP, hp, M, C, hC, fun t ht => ⟨han t ht, hrel t ht, fun c hc =>
    hb (t, c) ⟨mem_closedBall_zero_iff.mpr ht, mem_sphere_zero_iff_norm.mpr hc⟩⟩⟩

end
end ZilberPink.IncidenceCount.Strip

namespace ZilberPink.IncidenceCount.Strip
open Set Filter Metric
open scoped Topology
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

private theorem near_eliminate {I : Type} (z : I → ℂ) (Y : U → I → ℂ) (T M : ℕ) (C : ℝ) (hc : 1 ≤ C)
    (hf : ∀ s : Finset U, T < s.card → ∃ f : s → ℂ → ℂ,
        (∀ j, AnalyticOnNhd ℂ (f j) (ball 0 3)) ∧
        (∀ j, f j = 0 ∨ Relative (f j) 0 3 M C) ∧ (∃ j, Relative (f j) 0 3 M C) ∧
        ∀ i, ∑ j : s, f j (z i) * Y j.val i = 0) :
    ∃ S : Finset ℂ, S.card ≤ 2^Fintype.card U*(Fintype.card U*M) ∧
      ∀ w r, 0 < r → closedBall w r ⊆ ball 0 3 → (∀ a ∈ S, 4*r ≤ dist w a) →
      ∀ s : Finset U, T < s.card → Eliminate z Y s w r (C^2) := by
  classical
  let Good (S : Finset ℂ) w r := 0 < r ∧ closedBall w r ⊆ ball 0 3 ∧ ∀ a ∈ S, 4*r ≤ dist w a
  have h (s : Finset U) (hs : T < s.card) :
      ∃ S, S.card ≤ Fintype.card U*M ∧ ∀ w r, Good S w r → Eliminate z Y s w r (C^2) := by
    obtain ⟨f, ha, hr, ⟨i, hi⟩, he⟩ := hf s hs
    have hp (j : s) : ∃ S, S.card ≤ M ∧ ∀ w r, Good S w r → ∀ v ∈ closedBall w r,
        (j = i → f j w ≠ 0) ∧ ‖f j v‖ ≤ C * ‖f j w‖ ∧ ‖f j w‖ ≤ C * ‖f j v‖ := by
      by_cases h : Relative (f j) 0 3 M C
      · obtain ⟨S, hS, h⟩ := h
        refine ⟨S, hS, fun w r hu v hv => ?_⟩
        obtain ⟨hn, he⟩ := h w (hu.2.1 (mem_closedBall_self hu.1.le)) v (hu.2.1 hv)
          (fun a ha => by linarith [hu.2.2 a ha, mem_closedBall'.mp hv, hu.1])
        exact ⟨fun _ => hn, he⟩
      have hz := (hr j).resolve_right h
      exact ⟨∅, Nat.zero_le _, fun _ _ _ _ _ => ⟨fun e => (h (e.symm ▸ hi)).elim, by simp [hz]⟩⟩
    choose K hk hv using hp
    refine ⟨Finset.univ.biUnion K, Finset.card_biUnion_le.trans ?_, fun w r hg => ?_⟩
    · have hy : ∑ j, (K j).card ≤ s.card*M := by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hk j)
      exact hy.trans (Nat.mul_le_mul_right M (Finset.card_le_univ _))
    have hu (j : s) := hv j w r ⟨hg.1, hg.2.1, fun a ha =>
      hg.2.2 a (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩)⟩
    obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun l => ‖f l w‖) ⟨i, Finset.mem_univ _⟩
    have hn := (norm_pos_iff.mpr ((hu i w (mem_closedBall_self hg.1.le)).1 rfl)).trans_le (hj i (Finset.mem_univ _))
    refine eliminate_ratio (sq_nonneg C) f he j fun v hv => ?_
    have hp := (hu j v hv).2.2
    refine ⟨norm_pos_iff.mp (pos_of_mul_pos_right (hn.trans_le hp) (by linarith)), fun l => ⟨ha l v (hg.2.1 hv), ?_⟩⟩
    rw [pow_two, mul_assoc]
    exact (hu l v hv).2.1.trans (mul_le_mul_of_nonneg_left ((hj l (Finset.mem_univ _)).trans hp) (by linarith))
  obtain ⟨S, hS, h⟩ := collect_marks Good _ (fun h h' => ⟨h'.1, h'.2.1, fun a ha => h'.2.2 a (h ha)⟩) h
  exact ⟨S, hS, fun w r hr hd ha => h w r ⟨hr, hd, ha⟩⟩

namespace Model
variable {p : ℕ} (M : Model p)

/-- A bounded translate can move arbitrarily far along the strip.
The analytic coefficient estimates remain uniform. -/
theorem near_step (d n T : ℕ) (hm : T < Fintype.card U)
    (ht : 2*(T*(4*n+1)) ≤ Fintype.card U) :
    ∃ A r B : ℝ, 0 < r ∧ ∀ (u : ℂ), A ≤ u.re → ∀ H ≥ B, ∀ (I : Type) (E : Finset I)
      (z : I → ℂ) (Y : U → I → ℤ), H^15 ≤ (E.card:ℝ) → InjOn z E → (∀ i ∈ E, dist (z i) u ≤ r) →
      (∀ j i, i ∈ E → ‖(Y j i:ℂ)‖ ≤ H^n) →
      M.Relations d T (fun i : E => z i.val) (fun j (i : E) => (Y j i.val:ℂ)) →
      ∃ F ⊆ E, (E.card:ℝ) ≤ H^15*F.card ∧ ¬LinearIndependent ℂ (fun j (i : F) => (Y j i.val:ℂ)) := by
  classical
  let f := M.basis d
  obtain ⟨r, P, b, hr, _, hb, L, C, hC, hlin⟩ := linear_family (U:=U) f M.basis_an M.basis_indep
  obtain ⟨B, hB⟩ := uniform_advance P b C hb hC (by omega : 0 < Fintype.card U) n T
    (2^Fintype.card U*(Fintype.card U*L)) ht
  obtain ⟨A, hA⟩ := deep (Metric.ball_mem_nhds (0:ℂ) hr)
  refine ⟨A, r, B, hr, fun u hu H hH I E z Y hE hi hz hy hrel => ?_⟩
  let w i := (u-z i)/(r:ℂ)
  have hw (i) : u-(r:ℂ)*w i = z i := by
    rw [show (r:ℂ)*w i = u-z i from mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    ring
  have hwi : InjOn w E := fun i hi' j hj' he => hi hi' hj' (by rw [←hw i, ←hw j, he])
  have hws (i) (he : i ∈ E) : ‖w i‖ ≤ 1 := by
    rw [show ‖w i‖ = dist (z i) u / r by simp [w, dist_comm (z i), dist_eq_norm, abs_of_pos hr], div_le_one hr]
    exact hz i he
  let t := Complex.exp (-u)
  let g := linear f r t
  obtain ⟨han, hreg, heff⟩ := hlin t (mem_ball_zero_iff.mp (hA u hu)).le
  have he (s : Finset U) (hs : T < s.card) : ∃ c : s → Fin ((d+1)*p) → ℂ,
      (∃ j, c j ≠ 0) ∧ ∀ i : E, ∑ j : s, g (c j) (w i.val) * (Y j.val i.val:ℂ) = 0 := by
    obtain ⟨R, hR, ⟨j, l, hj⟩, he⟩ := hrel s hs
    refine ⟨fun j => M.vector (R j) u, ⟨j, M.vector_ne (hR j) hj u⟩, fun i => ?_⟩
    have hl (j : s) : g (M.vector (R j) u) (w i.val) = M.value (R j) (z i.val) := by
      rw [←hw i.val]
      exact M.translate (hR j) _ _
    simpa only [hl] using he i
  refine hB H hH I E w Y hE hwi hws hy ?_ ?_
  · obtain ⟨c, ⟨j, hj⟩, he⟩ := he Finset.univ hm
    let a (j : U) := c ⟨j, Finset.mem_univ _⟩
    have ha : a ≠ 0 := fun h => hj (congrFun h j.val)
    let v : ℂ := ‖a‖
    let e := v⁻¹ • a
    refine ⟨fun z j => g (e j) z, heff e (by simp [e, norm_smul, v, ha]), fun i hi => ?_⟩
    have hl (j : U) : g (e j) (w i) = v⁻¹ * g (a j) (w i) := by
      simp [g, linear, IncidenceCount.value, e, Finset.mul_sum, mul_assoc]
    have ht : ∑ j, g (a j) (w i) * (Y j i:ℂ) = 0 := by
      rw [←Finset.sum_attach]
      simpa only [Finset.attach_eq_univ, a] using he ⟨i, hi⟩
    simp only [hl, mul_assoc, ←Finset.mul_sum, ht, mul_zero]
  apply near_eliminate _ _ _ L C hC
  intro s hs
  obtain ⟨c, ⟨j, hj⟩, he⟩ := he s hs
  refine ⟨fun j => g (c j), fun j => han _, fun l => ?_, ⟨j, hreg _ hj⟩, he⟩
  by_cases h : c l = 0
  · left; funext z; simp [g, linear, IncidenceCount.value, h]
  exact .inr (hreg _ h)

end Model
end
end ZilberPink.IncidenceCount.Strip

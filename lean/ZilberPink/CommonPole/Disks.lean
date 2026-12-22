import Mathlib.Analysis.Complex.Polynomial.Basic
import ZilberPink.CMIndexDeterminant
import ZilberPink.CommonPole.Rank
import ZilberPink.WeierstrassPreparation
import ZilberPink.WeierstrassRoots

/-!
# Relative bounds on a disk for a family of analytic functions

The coefficient directions form a compact space. Weierstrass
preparation near each direction gives a bounded number of factors
and a unit of controlled oscillation. The bounds remain uniform
as an additional analytic parameter varies near zero.
-/

namespace ZilberPink.IncidenceCount

open Filter Metric Coordinates Coordinates.Weierstrass
open scoped Topology
noncomputable section

variable {k : ℕ} {z₀ : ℂ}

def value (f : Fin k → ℂ × ℂ → ℂ) (c : Vec k) (t z : ℂ) := ∑ i, c i * f i (t,z)

/-- Compare values on steps shorter than half the distance to
each exceptional point. The exceptional points can vary with F. -/
def Relative (F : ℂ → ℂ) (z₀ : ℂ) (δ : ℝ) (M : ℕ) (C : ℝ) : Prop :=
  ∃ S : Finset ℂ, S.card ≤ M ∧ ∀ z ∈ ball z₀ δ, ∀ w ∈ ball z₀ δ,
    (∀ s ∈ S, 2*dist z w < dist z s) →
    F z ≠ 0 ∧ ‖F w‖ ≤ C*‖F z‖ ∧ ‖F z‖ ≤ C*‖F w‖

private theorem compare_factors (S : Multiset ℂ) (z w : ℂ)
    (h : ∀ s ∈ S, 2*dist z w < dist z s) :
    let P := fun u => (S.map (u - ·)).prod
    P z ≠ 0 ∧ ‖P w‖ ≤ 2^S.card*‖P z‖ ∧ ‖P z‖ ≤ 2^S.card*‖P w‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons x S ih =>
    have hs := h x (Multiset.mem_cons_self ..)
    obtain ⟨hn,hu,hv⟩ := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    have hzw : 0 ≤ dist z w := dist_nonneg
    have hx : z ≠ x := dist_pos.mp (by linarith)
    have ha : ‖w-x‖ ≤ 2*‖z-x‖ := by
      rw [←dist_eq_norm,←dist_eq_norm]
      linarith only [hs,dist_triangle w z x,dist_comm z w,hzw]
    have hb : ‖z-x‖ ≤ 2*‖w-x‖ := by
      rw [←dist_eq_norm,←dist_eq_norm]
      linarith only [hs,dist_triangle z w x]
    simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    refine ⟨mul_ne_zero (sub_ne_zero.mpr hx) hn,?_,?_⟩
    · exact (mul_le_mul ha hu (norm_nonneg _) (by positivity)).trans_eq (mul_mul_mul_comm ..)
    exact (mul_le_mul hb hv (norm_nonneg _) (by positivity)).trans_eq (mul_mul_mul_comm ..)

private theorem prepared {F U : ℂ → ℂ} {δ a : ℝ} {m : ℕ} (c : Vec m) (ha : 0 < a)
    (h : ∀ z ∈ ball z₀ δ, F z = monic c (z-z₀)*U z ∧ a ≤ ‖U z‖ ∧ ‖U z‖ ≤ 4*a) :
    Relative F z₀ δ m (2^m*4) := by
  let p := monicPoly c
  let S := p.roots.map (z₀ + ·)
  have hc : S.card = m := by
    unfold S
    rw [Multiset.card_map,←(IsAlgClosed.splits p).natDegree_eq_card_roots]
    exact (monicPoly_degree c).2
  have he (z : ℂ) : monic c (z-z₀) = (S.map (z - ·)).prod := by
    rw [←eval_monicPoly,(IsAlgClosed.splits _).eval_eq_prod_roots,(monicPoly_degree c).1,one_mul]
    unfold S p
    rw [Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl (fun x _ => sub_sub ..)
  refine ⟨S.toFinset,(Multiset.toFinset_card_le S).trans_eq hc,?_⟩
  intro z hz w hw hh
  obtain ⟨hn,hu,hv⟩ := compare_factors S z w (fun s hs => hh s (Multiset.mem_toFinset.mpr hs))
  obtain ⟨he₁,h₁,h₂⟩ := h z hz
  obtain ⟨he₂,h₃,h₄⟩ := h w hw
  rw [hc] at hu hv
  rw [he₁,he₂,he,he,norm_mul,norm_mul]
  refine ⟨mul_ne_zero hn (norm_pos_iff.mp (ha.trans_le h₁)),?_,?_⟩
  · exact (mul_le_mul hu (by linarith : ‖U w‖ ≤ 4*‖U z‖) (norm_nonneg _) (by positivity)).trans_eq
      (mul_mul_mul_comm ..)
  exact (mul_le_mul hv (by linarith : ‖U z‖ ≤ 4*‖U w‖) (norm_nonneg _) (by positivity)).trans_eq
    (mul_mul_mul_comm ..)

variable {f : Fin k → ℂ × ℂ → ℂ}

private theorem direction (hf : ∀ i, AnalyticAt ℂ (f i) (0,z₀)) (c : Vec k)
    (hc : ¬ ∀ᶠ z in 𝓝 z₀, value f c 0 z = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ m : ℕ, ∀ b ∈ ball c r, ∀ t : ℂ, ‖t‖ < r →
      Relative (value f b t) z₀ r m (2^m*4) := by
  let F := fun p : Vec (k+1) × ℂ => value f (c+Fin.tail p.1) (p.1 0) (z₀+p.2)
  have hF : AnalyticAt ℂ F 0 := by
    have hj (i : Fin (k+1)) : AnalyticAt ℂ (fun p : Vec (k+1) × ℂ => p.1 i) 0 :=
      analyticAt_pi_iff.mp analyticAt_fst i
    unfold F value
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_const.add (hj i.succ)).mul
        ((hf i).comp_of_eq ((hj 0).prod (analyticAt_const.add analyticAt_snd)) (by simp))
  have ho : analyticOrderAt (fun z : ℂ => F (0,z)) 0 ≠ ⊤ := by
    intro he
    apply hc
    have ht : Tendsto (fun z : ℂ => z-z₀) (𝓝 z₀) (𝓝 0) := by
      simpa using (continuous_id.sub (continuous_const (y:=z₀))).tendsto z₀
    filter_upwards [ht.eventually (analyticOrderAt_eq_top.mp he)] with z hz
    simpa [F,show Fin.tail (0:Vec (k+1)) = 0 from rfl] using hz
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp ho
  obtain ⟨b,U,_,_,hU,hn,he⟩ := preparation hF hm.symm
  let a := ‖U 0‖/2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr hn)
  have hlo : a < ‖U 0‖ := by unfold a at *;linarith
  have hhi : ‖U 0‖ < 4*a := by unfold a at *;linarith
  have ht := hU.continuousAt.norm.tendsto
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (he.and ((ht.eventually (lt_mem_nhds hlo)).and (ht.eventually (gt_mem_nhds hhi))))
  refine ⟨r,hr,m,?_⟩
  intro d hd t ht
  let p : Vec (k+1) := Fin.cons t (d-c)
  have hp : ‖p‖ < r := by
    apply (pi_norm_lt_iff hr).mpr
    refine Fin.cases ht fun i => ?_
    exact (pi_norm_lt_iff hr).mp (show ‖d-c‖ < r by rwa [←dist_eq_norm]) i
  refine prepared (U:=fun z => U (p,z-z₀)) (b p) ha fun z hz => ?_
  have hs : dist (p,z-z₀) 0 < r := by
    rw [dist_zero_right]
    exact max_lt hp (by rwa [←dist_eq_norm])
  obtain ⟨hf,hl,hu⟩ := h hs
  refine ⟨?_,hl.le,hu.le⟩
  simpa [F,p] using hf

theorem Relative.mono {F : ℂ → ℂ} {δ δ' C C' : ℝ} {m m' : ℕ} (h : Relative F z₀ δ m C)
    (hd : δ' ≤ δ) (hm : m ≤ m') (hc : C ≤ C') : Relative F z₀ δ' m' C' := by
  obtain ⟨S,hS,h⟩ := h
  refine ⟨S,hS.trans hm,fun z hz w hw hs => ?_⟩
  obtain ⟨hn,hu,hv⟩ := h z (ball_subset_ball hd hz) w (ball_subset_ball hd hw) hs
  exact ⟨hn,hu.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)),
    hv.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩

theorem Relative.mul_const {F : ℂ → ℂ} {δ C : ℝ} {m : ℕ} (h : Relative F z₀ δ m C)
    {a : ℂ} (ha : a ≠ 0) : Relative (fun z => a*F z) z₀ δ m C := by
  obtain ⟨S,hS,h⟩ := h
  refine ⟨S,hS,fun z hz w hw hs => ?_⟩
  obtain ⟨hn,hu,hv⟩ := h z hz w hw hs
  simp only [norm_mul,mul_left_comm C ‖a‖]
  exact ⟨mul_ne_zero ha hn,mul_le_mul_of_nonneg_left hu (norm_nonneg _),
    mul_le_mul_of_nonneg_left hv (norm_nonneg _)⟩

/-- Independence is required only in the central fiber. All three
constants work in every sufficiently nearby fiber. -/
theorem uniform_disk_family (hf : ∀ i, AnalyticAt ℂ (f i) (0,z₀))
    (hi : ∀ c : Vec k, (∀ᶠ z in 𝓝 z₀, value f c 0 z = 0) → c = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ t : ℂ, ‖t‖ < δ → ∀ c : Vec k, c ≠ 0 → Relative (value f c t) z₀ δ M C := by
  classical
  let S := sphere (0:Vec k) 1
  have hn (a : S) : ¬ ∀ᶠ z in 𝓝 z₀, value f a.val 0 z = 0 := by
    intro h
    have h₁ := mem_sphere_zero_iff_norm.mp a.property
    rw [hi _ h,norm_zero] at h₁
    exact zero_ne_one h₁
  choose r hr m hm using fun a : S => direction hf a.val (hn a)
  obtain ⟨T,hT⟩ := (isCompact_sphere (0:Vec k) 1).elim_finite_subcover
    (fun a : S => ball a.val (r a)) (fun _ => isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  let R := insert 1 (T.image r)
  have hR : R.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  let δ := R.min' hR
  have hd : 0 < δ := by
    rcases Finset.mem_insert.mp (R.min'_mem hR) with he|he
    · exact zero_lt_one.trans_eq he.symm
    obtain ⟨a,_,he⟩ := Finset.mem_image.mp he
    exact (hr a).trans_eq he
  let M := T.sup m
  have hC : 1 ≤ (2:ℝ)^M*4 := by linarith [one_le_pow₀ (n:=M) (show (1:ℝ) ≤ 2 by norm_num)]
  refine ⟨δ,hd,M,2^M*4,hC,?_⟩
  intro t ht c hc
  let u : ℂ := ‖c‖
  have hu : u ≠ 0 := by simp [u,hc]
  let b := u⁻¹ • c
  have hb : b ∈ S := mem_sphere_zero_iff_norm.mpr (by
    simp [b,norm_smul,u,hc])
  obtain ⟨a,ha,hba⟩ := Set.mem_iUnion₂.mp (hT hb)
  have hd' : δ ≤ r a := R.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r ha))
  have hM : m a ≤ M := Finset.le_sup ha
  have h := hm a b hba t (ht.trans_le hd')
  have he : value f c t = fun z => u * value f b t z := by
    funext z
    simp only [value,b,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hu,one_mul]
  rw [he]
  exact (h.mul_const hu).mono hd' hM (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hM) (by norm_num))

theorem uniform_disk {g : Fin k → ℂ → ℂ} (hg : ∀ i, AnalyticAt ℂ (g i) z₀)
    (hi : ∀ c : Vec k, (∀ᶠ z in 𝓝 z₀, ∑ i, c i * g i z = 0) → c = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ c : Vec k, c ≠ 0 → Relative (fun z => ∑ i, c i * g i z) z₀ δ M C := by
  obtain ⟨δ,hδ,M,C,hC,h⟩ := uniform_disk_family (f:=fun i p => g i p.2)
    (z₀:=z₀) (fun i => (hg i).comp_of_eq analyticAt_snd rfl) hi
  exact ⟨δ,hδ,M,C,hC,h 0 (by simpa using hδ)⟩

end
end ZilberPink.IncidenceCount

/-! Simultaneous analytic elimination outside a controlled finite set. -/

namespace ZilberPink.IncidenceCount

open Metric
noncomputable section
variable {I U : Type} [Fintype I] [Fintype U] [DecidableEq U]

omit [Fintype I] [Fintype U] in
/-- A row that is largest at the center can be used as a pivot
throughout the smaller disk. -/
private theorem pivot (z : I → ℂ) (Y : U → I → ℂ) (f : U → ℂ → ℂ)
    (s : Finset U) (w : ℂ) (r C : ℝ) (hC : 1 ≤ C)
    (hz : ∀ i, z i ∈ closedBall w r)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) (closedBall w r))
    (hne : ∃ j ∈ s, f j w ≠ 0)
    (hb : ∀ j ∈ s, ∀ t ∈ closedBall w r, ‖f j t‖ ≤ C*‖f j w‖ ∧ ‖f j w‖ ≤ C*‖f j t‖)
    (he : ∀ i, ∑ j ∈ s, f j (z i)*Y j i = 0) :
    ∃ j ∈ s, ∃ g : U → ℂ → ℂ, (∀ l, AnalyticOnNhd ℂ (g l) (closedBall w r)) ∧
      (∀ l, ∀ t ∈ closedBall w r, ‖g l t‖ ≤ C^2) ∧
      ∀ i, Y j i = ∑ l ∈ s.erase j, g l (z i)*Y l i := by
  classical
  obtain ⟨k,hk,hk'⟩ := hne
  obtain ⟨j,hj,hm⟩ := s.exists_max_image (fun j => ‖f j w‖) ⟨k,hk⟩
  have hp (t : ℂ) (ht : t ∈ closedBall w r) : 0 < ‖f j t‖ := by
    have h := (norm_pos_iff.mpr hk').trans_le ((hm k hk).trans (hb j hj t ht).2)
    exact pos_of_mul_pos_right h (by positivity)
  let g l t := if l ∈ s then -(f l t / f j t) else 0
  refine ⟨j,hj,g,?_,?_,fun i => ?_⟩
  · intro l t ht
    by_cases hl : l ∈ s
    · simp only [g,if_pos hl]
      exact ((hf l t ht).div (hf j t ht) (norm_pos_iff.mp (hp t ht))).neg
    simpa [g,hl] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) t)
  · intro l t ht
    by_cases hl : l ∈ s
    swap
    · simp [g,hl,sq_nonneg]
    rw [show g l t = -(f l t / f j t) by simp [g,hl],norm_neg,norm_div,div_le_iff₀ (hp t ht),pow_two,mul_assoc]
    exact (hb l hl t ht).1.trans (mul_le_mul_of_nonneg_left ((hm l hl).trans (hb j hj t ht).2) (by positivity))
  have ht := norm_pos_iff.mp (hp (z i) (hz i))
  apply mul_left_cancel₀ ht
  rw [Finset.mul_sum]
  have hh := (Finset.sum_erase_add s (fun l => f l (z i)*Y l i) hj).trans (he i)
  rw [eq_neg_of_add_eq_zero_right hh,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [g,if_pos (Finset.mem_of_mem_erase hl)]
  field_simp

variable {h q₀ L : ℕ}

def form (x : ℂ → Fin q₀ → ℂ) (c : Box q₀ L → ℂ) (t : ℂ) : ℂ :=
  ∑ e, c e * mon (x t) e

structure Chart (x : ℂ → Fin q₀ → ℂ) (L : ℕ) (o : ℂ) (δ : ℝ) (M : ℕ) (C : ℝ) : Prop where
  analytic : ∀ c : Box q₀ L → ℂ, AnalyticOnNhd ℂ (form x c) (ball o δ)
  relative : ∀ c : Box q₀ L → ℂ, c ≠ 0 → Relative (form x c) o δ M C
  one_le : 1 ≤ C

variable {x : ℂ → Fin q₀ → ℂ} {o : ℂ} {δ C : ℝ} {M : ℕ}

private theorem Chart.compare (H : Chart x L o δ M C) (c : Box q₀ L → ℂ) :
    ∃ S : Finset ℂ, S.card ≤ M ∧ ∀ w ∈ ball o δ, ∀ t ∈ ball o δ,
      (∀ s ∈ S, 2*dist w t < dist w s) →
      (c ≠ 0 → form x c w ≠ 0) ∧ ‖form x c t‖ ≤ C * ‖form x c w‖ ∧
        ‖form x c w‖ ≤ C * ‖form x c t‖ := by
  by_cases hc : c = 0
  · exact ⟨∅,Nat.zero_le _,by simp [hc,form]⟩
  obtain ⟨S,hS,hr⟩ := H.relative c hc
  exact ⟨S,hS,fun w hw t ht hs => ⟨fun _ => (hr w hw t ht hs).1,(hr w hw t ht hs).2⟩⟩

def Eliminate (z : I → ℂ) (Y : U → I → ℂ) (s : Finset U) (w : ℂ) (r C : ℝ) : Prop :=
  ∃ j ∈ s, ∃ g : U → ℂ → ℂ, (∀ l, AnalyticOnNhd ℂ (g l) (closedBall w r)) ∧
    (∀ l, ∀ t ∈ closedBall w r, ‖g l t‖ ≤ C) ∧
    ∀ i, z i ∈ closedBall w r → Y j i = ∑ l ∈ s.erase j, g l (z i)*Y l i

omit [Fintype I] in
private theorem eliminate_of_form (H : Chart x L o δ M C) (z : I → ℂ) (Y : U → I → ℂ)
    (s : Finset U) (c : U → Box q₀ L → ℂ) (hc : ∃ j ∈ s, c j ≠ 0)
    (he : ∀ i, ∑ j ∈ s, form x (c j) (z i)*Y j i = 0) :
    ∃ S : Finset ℂ, S.card ≤ Fintype.card U*M ∧ ∀ w r, 0 < r → closedBall w r ⊆ ball o δ →
      (∀ a ∈ S, 4*r ≤ dist w a) → Eliminate z Y s w r (C^2) := by
  classical
  choose K hk h using fun j => H.compare (c j)
  let S := Finset.univ.biUnion K
  have hs : S.card ≤ Fintype.card U*M :=
    Finset.card_biUnion_le.trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hk j))
  refine ⟨S,hs,fun w r hr hsub hav => ?_⟩
  have hw : w ∈ closedBall w r := mem_closedBall_self hr.le
  have hu (j : U) (t : ℂ) (ht : t ∈ closedBall w r) :=
    h j w (hsub hw) t (hsub ht) (fun a ha => by
      have hh := hav a (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ha⟩)
      have hl := mem_closedBall'.mp ht
      linarith)
  obtain ⟨j,hj,hj'⟩ := hc
  let I' := {i : I // z i ∈ closedBall w r}
  obtain ⟨l,hl,g,hg,hb,he'⟩ := pivot (fun i : I' => z i.val) (fun j i => Y j i.val)
    (fun j => form x (c j)) s w r C H.one_le (fun i => i.property)
    (fun j t ht => H.analytic (c j) t (hsub ht)) ⟨j,hj,(hu j w hw).1 hj'⟩
    (fun j _ t ht => (hu j t ht).2) (fun i => he i.val)
  exact ⟨l,hl,g,hg,hb,fun i hi => he' (⟨i,hi⟩:I')⟩

omit [Fintype I] in
/-- The excluded centers can be chosen for all column subsets
at once, independently of the size of the sample. -/
theorem Chart.eliminate_of_relations (H : Chart x L o δ M C) (z : I → ℂ) (Y : U → I → ℂ) (T : ℕ)
    (hrel : ∀ s : Finset U, T < s.card → ∃ c : s → Box q₀ L → ℂ,
      (∃ j, c j ≠ 0) ∧ ∀ i, ∑ j : s, form x (c j) (z i)*Y j.val i = 0) :
    ∃ S : Finset ℂ, S.card ≤ 2^Fintype.card U*(Fintype.card U*M) ∧
      ∀ w r, 0 < r → closedBall w r ⊆ ball o δ → (∀ a ∈ S, 4*r ≤ dist w a) →
      ∀ s : Finset U, T < s.card → Eliminate z Y s w r (C^2) := by
  classical
  have he (s : Finset U) : ∃ S : Finset ℂ, S.card ≤ Fintype.card U*M ∧
      ∀ w r, 0 < r → closedBall w r ⊆ ball o δ → (∀ a ∈ S, 4*r ≤ dist w a) →
      T < s.card → Eliminate z Y s w r (C^2) := by
    by_cases hT : T < s.card
    swap
    · exact ⟨∅,Nat.zero_le _,fun _ _ _ _ _ ht => (hT ht).elim⟩
    obtain ⟨c,⟨j,hj⟩,hr⟩ := hrel s hT
    let b (j : U) := if hj : j ∈ s then c ⟨j,hj⟩ else 0
    have eb (j : s) : b j.val = c j := by simp [b,j.property]
    have hb (i : I) : ∑ j ∈ s, form x (b j) (z i)*Y j i = 0 := by
      rw [←Finset.sum_attach]
      simpa only [Finset.attach_eq_univ,eb] using hr i
    obtain ⟨S,hS,h⟩ := eliminate_of_form H z Y s b ⟨j,j.property,(eb j).symm ▸ hj⟩ hb
    exact ⟨S,hS,fun w r hr hd ha _ => h w r hr hd ha⟩
  choose K hk he using he
  let S := Finset.univ.biUnion K
  have hs : S.card ≤ 2^Fintype.card U*(Fintype.card U*M) :=
    Finset.card_biUnion_le.trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hk j))
  refine ⟨S,hs,fun w r hr hsub hav s ht => he s w r hr hsub ?_ ht⟩
  exact fun a ha => hav a (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,ha⟩)

/-- The number of excluded centers depends on the chart and the
number of columns. It is independent of the sample size. -/
theorem Chart.eliminate {p : ℕ} {x : ℂ → Fin (p+2) → ℂ} (H : Chart x L o δ M C) (z : I → ℂ) (src : Fin 2 → Fin p) (l : Slots h)
    (v : I → Fin h → ℂ) (hi : ∀ i, Incidence src l (v i) (x (z i)))
    (P : U → MvPolynomial (Fin h) ℂ) (D T : ℕ) (hD : ∀ j, (P j).totalDegree ≤ D)
    (hc : ((p+2)*L+1)^p*Module.finrank ℂ (space v (D+2*L)) < (T+1)*(L+1)^(p+2)) :
    ∃ S : Finset ℂ, S.card ≤ 2^Fintype.card U*(Fintype.card U*M) ∧
      ∀ w r, 0 < r → closedBall w r ⊆ ball o δ → (∀ a ∈ S, 4*r ≤ dist w a) →
      ∀ s : Finset U, T < s.card → Eliminate z (fun j i => MvPolynomial.eval (v i) (P j)) s w r (C^2) := by
  classical
  apply H.eliminate_of_relations
  intro s hs
  have ht : T+1 ≤ Fintype.card s := by rw [Fintype.card_coe];omega
  exact incidence_relation src l v (x ∘ z) hi (fun j : s => P j.val)
    D (fun j => hD j.val) (hc.trans_le (Nat.mul_le_mul_right _ ht))

end
end ZilberPink.IncidenceCount

/-! Transfer a finite list of relative estimates to the unit disk. -/

namespace ZilberPink.IncidenceCount

open Metric Filter
open scoped Topology
noncomputable section
variable {q₀ : ℕ}

variable {x : ℂ → Fin q₀ → ℂ} {L M N : ℕ} {o : ℂ} {δ r C A : ℝ}

theorem Chart.mono (h : Chart x L o δ M C) (hr : r ≤ δ) (hM : M ≤ N) (hC : C ≤ A) :
    Chart x L o r N A :=
  ⟨fun c t ht => h.analytic c t (ball_subset_ball hr ht), fun c hc => (h.relative c hc).mono hr hM hC,
    h.one_le.trans hC⟩

theorem Chart.scale (h : Chart x L o δ M C) (hr : 0 < r) (hr' : 3*r ≤ δ) :
    Chart (fun z => x (o+(r:ℂ)*z)) L 0 3 M C := by
  classical
  let p (z : ℂ) := o+(r:ℂ)*z
  have hp (z w : ℂ) : dist (p z) (p w) = r*dist z w := by
    simp only [p,dist_eq_norm,add_sub_add_left_eq_sub,←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
  have hu (z : ℂ) (hz : z ∈ ball 0 3) : p z ∈ ball o δ := by
    rw [mem_ball,show o = p 0 by simp [p],hp]
    exact (mul_lt_mul_of_pos_left hz hr).trans_le (by rwa [mul_comm])
  refine ⟨fun c t ht => ?_,fun c hc => ?_,h.one_le⟩
  · exact (h.analytic c _ (hu t ht)).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  obtain ⟨S,hS,hcomp⟩ := h.relative c hc
  let q (a : ℂ) := (a-o)/(r:ℂ)
  have hq (a) : p (q a) = a := by
    have hr₀ : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold p q;field_simp;ring
  refine ⟨S.image q,Finset.card_image_le.trans hS,fun z hz w hw ha => ?_⟩
  apply hcomp _ (hu z hz) _ (hu w hw)
  intro a ha'
  have he := ha _ (Finset.mem_image.mpr ⟨a,ha',rfl⟩)
  rw [← hq a,hp,hp,mul_left_comm]
  exact mul_lt_mul_of_pos_left he hr

theorem chart_list {Λ : Finset ℕ} (h : ∀ L ∈ Λ, ∃ δ : ℝ, 0 < δ ∧ ∃ M C, Chart x L o δ M C) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M C, ∀ L ∈ Λ, Chart x L o δ M C := by
  classical
  induction Λ using Finset.induction_on with
  | empty => exact ⟨1,one_pos,0,1,by simp⟩
  | insert k s _ ih =>
    obtain ⟨r,hr,N,A,hk⟩ := h k (Finset.mem_insert_self ..)
    obtain ⟨δ,hd,M,C,hs⟩ := ih (fun L hL => h L (Finset.mem_insert_of_mem hL))
    refine ⟨min r δ,lt_min hr hd,max N M,max A C,?_⟩
    intro L hL
    rcases Finset.mem_insert.mp hL with rfl|hL
    · exact hk.mono (min_le_left ..) (le_max_left ..) (le_max_left ..)
    exact (hs L hL).mono (min_le_right ..) (le_max_right ..) (le_max_right ..)

theorem chart_at (h : ∀ i, AnalyticAt ℂ (fun t => x t i) o)
    (hind : ∀ c : Box q₀ L → ℂ, (∀ᶠ t in 𝓝 o, form x c t = 0) → c = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M C, Chart x L o δ M C := by
  classical
  have hm (e : Box q₀ L) : AnalyticAt ℂ (fun t => mon (x t) e) o :=
    Finset.analyticAt_fun_prod _ (fun i _ => (h i).pow _)
  let ε := Fintype.equivFin (Box q₀ L)
  let g (i : Fin (Fintype.card (Box q₀ L))) (t : ℂ) := mon (x t) (ε.symm i)
  have he (c : Fin (Fintype.card (Box q₀ L)) → ℂ) (t : ℂ) :
      ∑ i, c i*g i t = form x (c ∘ ε) t := by
    rw [←Equiv.sum_comp ε]
    simp [form,g]
  obtain ⟨δ,hδ,M,C,hC,hrel⟩ := uniform_disk (g:=g) (fun i => hm _) (by
    intro c hc
    simp only [he] at hc
    have hh := hind _ hc
    funext i
    simpa using congrFun hh (ε.symm i))
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp
    (eventually_all.mpr (fun e => (hm e).eventually_analyticAt))
  refine ⟨min r δ,lt_min hr hδ,M,C,?_,?_,hC⟩
  · intro c t ht
    exact Finset.analyticAt_fun_sum _ fun e _ =>
      analyticAt_const.mul (hu (ball_subset_ball (min_le_left ..) ht) e)
  intro c hc
  have h₀ : c ∘ ε.symm ≠ 0 := by
    intro he
    apply hc
    funext e
    simpa using congrFun he (ε e)
  have hh := hrel _ h₀
  have ht : (c ∘ ε.symm) ∘ ε = c := by ext;simp
  simp only [he,ht] at hh
  exact hh.mono (min_le_right ..) le_rfl le_rfl

open MvPolynomial in
theorem forms_independent
    (h : ∀ P : MvPolynomial (Fin q₀) ℂ, (∀ᶠ t in 𝓝 o, eval (x t) P = 0) → P = 0)
    (c : Box q₀ L → ℂ) (hc : ∀ᶠ t in 𝓝 o, form x c t = 0) : c = 0 := by
  classical
  let e (j : Box q₀ L) : Fin q₀ →₀ ℕ := Finsupp.indicator Finset.univ (fun i _ => (j i).val)
  have hi : Function.Injective e := by
    intro i j hh
    funext k
    apply Fin.ext
    simpa [e,Finsupp.indicator] using DFunLike.congr_fun hh k
  let f := (basisMonomials (Fin q₀) ℂ) ∘ e
  have hp (t : ℂ) (j : Box q₀ L) : aeval (x t) (f j) = mon (x t) j := by
    simp only [f,Function.comp_apply,coe_basisMonomials,e]
    rw [←prod_X_pow (fun i => (j i).val) Finset.univ]
    simp [mon]
  let P := ∑ j, c j • f j
  have hg : P = 0 := by
    apply h
    filter_upwards [hc] with t ht
    change aeval (x t) P = 0
    simpa only [P,map_sum,map_smul,smul_eq_mul,hp,form] using ht
  funext j
  exact Fintype.linearIndependent_iff.mp ((basisMonomials (Fin q₀) ℂ).linearIndependent.comp e hi) c hg j

end
end ZilberPink.IncidenceCount

/-! Normalized disks in parameters for modular invariants. -/

namespace ZilberPink.IncidenceCount

open Legendre
noncomputable section
variable {q₀ : ℕ}

open Filter
open scoped Topology

/-- Every nonconstant analytic local parameter sees algebraically independent periods. -/
def GermFree (a : Fin q₀ → ℂ → ℂ) : Prop :=
  ∀ {f : ℂ → ℂ} {x : ℂ} {τ : ℂ → Fin q₀ → ℂ} {P : MvPolynomial (Fin q₀) ℂ},
    AnalyticAt ℂ f x → (¬ ∀ᶠ z in 𝓝 x, f z = f x) →
    (∀ᶠ z in 𝓝 x, ∀ i, 0 < (τ z i).im ∧ Delta.J (τ z i)+768 = a i (f z)) →
    (∀ᶠ z in 𝓝 x, MvPolynomial.eval (τ z) P = 0) → P = 0

/-- A single disk over the specified classical invariant values.
The last inequality transfers small disks in the parameter to
small disks in the invariant. -/
def Fits (a : Fin q₀ → ℂ → ℂ) (Λ : Finset ℕ) (M : ℕ) (C : ℝ) (Y : Set ℂ) : Prop :=
  1 ≤ C ∧ ∃ (τ : ℂ → Fin q₀ → ℂ) (u : ℂ → ℂ),
    (∀ L ∈ Λ, Chart τ L 0 3 M C) ∧ (∀ i ∈ Y, ‖u i‖ ≤ 1) ∧
    (∀ i ∈ Y, ∀ l, C⁻¹ ≤ (τ (u i) l).im ∧ ‖τ (u i) l‖ ≤ C*(1+‖i‖) ∧
      Delta.J (τ (u i) l)+768 = a l i) ∧
    ∀ i ∈ Y, ∀ j ∈ Y, ‖i-j‖ ≤ C*(1+‖i‖)*‖u i-u j‖

theorem Fits.mono {a : Fin q₀ → ℂ → ℂ} {Λ : Finset ℕ} {Y Z : Set ℂ} {M N : ℕ} {C A : ℝ}
    (h : Fits a Λ M C Y) (hs : Z ⊆ Y) (hN : M ≤ N) (hA : C ≤ A) : Fits a Λ N A Z := by
  obtain ⟨hC,τ,u,hc,hu,hτ,hd⟩ := h
  refine ⟨hC.trans hA,τ,u,fun L hL => (hc L hL).mono le_rfl hN hA,fun i hi => hu i (hs hi),?_,?_⟩
  · intro i hi l
    obtain ⟨h₀,h₁,h₂⟩ := hτ i (hs hi) l
    exact ⟨(inv_anti₀ (by positivity) hA).trans h₀,h₁.trans (by gcongr),h₂⟩
  intro i hi j hj
  exact (hd i (hs hi) j (hs hj)).trans (by gcongr)

end
end ZilberPink.IncidenceCount

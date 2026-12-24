import ZilberPink.PeriodBounds.Forms
import ZilberPink.PrimeChartOpen
import ZilberPink.SmoothPiece
import ZilberPink.ZLJacobian

/-!
# Uniform rational derivatives of generic affine charts

Adjoining a free coordinate adds one tangent column. At a simple
root, implicit differentiation expresses the leading entry of each
column in terms of the old ones. Clearing the leading coefficient
and the root derivative gives a single denominator on the whole open.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter MvPolynomial
open scoped Topology
open private embed eval_embed from ZilberPink.PrimeChartOpen
open private analytic_eval from ZilberPink.PrimeChartGraph
noncomputable section

variable {d n : ℕ}

private def Columns (q : Pol n) (A : Fin d → Fin n → Pol n) (g : Vec d → Vec n) : Prop :=
  ∀ᶠ t in 𝓝 0, ∀ k i, eval (g t) q * fderiv ℂ g t (Pi.single k 1) i = eval (g t) (A k i)

private theorem free_columns {q : Pol n} {A : Fin d → Fin n → Pol n}
    {g : Vec d → Vec n} (hg : AnalyticAt ℂ g 0) (hc : Columns q A g) (z : ℂ) :
    Columns (embed q) (Fin.cons (Fin.cons (embed q) 0)
      (fun k => Fin.cons 0 (fun i => embed (A k i))))
      (fun t : Vec (d+1) => Fin.cons (z + t 0) (g (Fin.tail t))) := by
  let B : Vec (d+1) →L[ℂ] Vec d := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hb : Tendsto B (𝓝 0) (𝓝 0) := B.continuous.continuousAt
  let G : Vec (d+1) → Vec (n+1) := fun t => Fin.cons (z + t 0) (g (B t))
  filter_upwards [hb.eventually (hg.eventually_analyticAt.and hc)] with t ht k i
  let D := (fderiv ℂ g (B t)).comp B
  let H : Fin (n+1) → Vec (d+1) →L[ℂ] ℂ :=
    Fin.cons (ContinuousLinearMap.proj 0) (fun i => (ContinuousLinearMap.proj i).comp D)
  have hG : HasFDerivAt G (ContinuousLinearMap.pi H) t := by
    refine hasFDerivAt_pi.mpr (Fin.cases ?_ (fun i => ?_))
    · exact ((ContinuousLinearMap.proj 0 : Vec (d+1) →L[ℂ] ℂ).hasFDerivAt).const_add z
    · exact (ContinuousLinearMap.proj i).hasFDerivAt.comp t
        (ht.1.differentiableAt.hasFDerivAt.comp t B.hasFDerivAt)
  have hz : B (Pi.single 0 1) = 0 := by
    ext j
    change (Pi.single 0 1 : Vec (d+1)) j.succ = 0
    simp
  have hs (j : Fin d) : B (Pi.single j.succ 1) = Pi.single j 1 := by
    ext i
    change (Pi.single j.succ 1 : Vec (d+1)) i.succ = _
    simp [Pi.single_apply]
  change eval (G t) (embed q) * fderiv ℂ G t (Pi.single k 1) i = _
  rw [hG.fderiv]
  induction k using Fin.cases <;> induction i using Fin.cases
  · simp [G, H, B]
    rfl
  · simp [H, D, hz]
  · simp [H]
  · rename_i k i
    simpa [G, H, D, hs, eval_embed] using ht.2 k i

private theorem partial_zero (f : Polynomial (Pol n)) (y : Vec (n+1)) :
    eval y (pderiv 0 ((finSuccEquiv ℂ n).symm f)) = eval y ((finSuccEquiv ℂ n).symm f.derivative) := by
  let p := (finSuccEquiv ℂ n).symm f
  let x := Fin.tail y
  let z := y 0
  have h : HasDerivAt (fun w : ℂ => (Fin.cons w x : Vec (n+1))) (Pi.single 0 1) z := by
    refine hasDerivAt_pi.mpr (Fin.cases ?_ (fun i => ?_))
    · simpa using hasDerivAt_id' z
    · simpa using hasDerivAt_const z (x i)
  have hd := ((analytic_eval p _).differentiableAt.hasFDerivAt.comp_hasDerivAt z h).deriv
  rw [Precision.Locus.differential, dotProduct_single, mul_one] at hd
  have he : (fun w : ℂ => eval (Fin.cons w x) p) = fun w => f.eval₂ (eval x) w :=
    funext fun w => eval_cons w x f
  rw [← Fin.cons_self_tail y, eval_cons]
  change deriv (fun w : ℂ => eval (Fin.cons w x) p) z = _ at hd
  rw [he] at hd
  refine hd.symm.trans ?_
  simpa only [Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map] using
    (f.map (eval x)).hasDerivAt z |>.deriv

private def next (f : Polynomial (Pol n)) (a : Fin n → Pol n) : Fin (n+1) → Pol (n+1) :=
  let p := (finSuccEquiv ℂ n).symm f
  let L := embed f.leadingCoeff
  Fin.cons (-(L * ∑ i, pderiv i.succ p * embed (a i)))
    (fun i => L * (finSuccEquiv ℂ n).symm f.derivative * embed (a i))

private theorem graph_columns {q : Pol n} {A : Fin d → Fin n → Pol n}
    {g : Vec d → Vec n} (hg : AnalyticAt ℂ g 0) (hc : Columns q A g)
    (f : Polynomial (Pol n)) (G : Vec d → Vec (n+1)) (hG : AnalyticAt ℂ G 0)
    (htail : ∀ t, Fin.tail (G t) = g t)
    (he : (fun t => eval (G t) ((finSuccEquiv ℂ n).symm f)) =ᶠ[𝓝 0] fun _ => 0) :
    Columns (embed q * embed f.leadingCoeff * (finSuccEquiv ℂ n).symm f.derivative)
      (fun k => next f (A k)) G := by
  let p := (finSuccEquiv ℂ n).symm f
  filter_upwards [hG.eventually_analyticAt, hg.eventually_analyticAt, hc, he.eventuallyEq_nhds]
    with t ht ht' hcol he' k i
  let v := fderiv ℂ G t (Pi.single k 1)
  have hs (j : Fin n) : eval (G t) (embed q) * v j.succ = eval (G t) (embed (A k j)) := by
    have h : (fun t => G t j.succ) = fun t => g t j := funext fun t => congrFun (htail t) j
    have h' := congrArg (fun u => fderiv ℂ u t (Pi.single k 1)) h
    dsimp only at h'
    rw [fderiv_apply ht.differentiableAt, fderiv_apply ht'.differentiableAt] at h'
    change v j.succ = _ at h'
    rw [eval_embed, eval_embed, htail, h']
    exact hcol k j
  induction i using Fin.cases with
  | zero =>
    have h := (analytic_eval p _).differentiableAt.hasFDerivAt.comp t ht.differentiableAt.hasFDerivAt
    have hh := (h.congr_of_eventuallyEq he'.symm).unique (hasFDerivAt_const (0:ℂ) t)
    have hv : fderiv ℂ (fun y => eval y p) (G t) v = 0 :=
      congrArg (fun D : Vec d →L[ℂ] ℂ => D (Pi.single k 1)) hh
    rw [Precision.Locus.differential] at hv
    change (∑ j, eval (G t) (pderiv j p) * v j) = 0 at hv
    rw [Fin.sum_univ_succ, partial_zero f] at hv
    simp only [next, Fin.cons_zero, map_neg, map_mul, map_sum]
    simp_rw [← hs]
    rw [show (∑ j : Fin n, eval (G t) (pderiv j.succ p) * (eval (G t) (embed q) * v j.succ)) =
      eval (G t) (embed q) * ∑ j : Fin n, eval (G t) (pderiv j.succ p) * v j.succ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _]
    linear_combination eval (G t) (embed q) * eval (G t) (embed f.leadingCoeff) * hv
  | succ i =>
    simp only [next, Fin.cons_succ, map_mul]
    rw [← hs]
    ring

private theorem root_chart (P : Spec (n+1)) (f : Polynomial (Pol n))
    (hf : (finSuccEquiv ℂ n).symm f ∈ P.asIdeal)
    (he : ∀ (z : ℂ) (x : Vec n), x ∈ locus (tail P) → eval x f.leadingCoeff ≠ 0 →
      f.eval₂ (eval x) z = 0 → Fin.cons z x ∈ locus P)
    {z : ℂ} {x : Vec n} (c : LocalChart (locus (tail P)) x d)
    (hx : Fin.cons z x ∈ locus P) (hl : eval x f.leadingCoeff ≠ 0)
    (hd : f.derivative.eval₂ (eval x) z ≠ 0) :
    ∃ C : LocalChart (locus P) (Fin.cons z x) d, ∀ t, Fin.tail (C.g t) = c.g t := by
  have hroot (w : ℂ) (y : Vec n) (hy : Fin.cons w y ∈ locus P) :
      f.eval₂ (eval y) w = 0 := by
    rw [← eval_cons]
    exact hy _ hf
  obtain ⟨g, ha, hg, hr⟩ := exists_analytic_root_of_coefficients eval f
    (fun j => analytic_eval (f.coeff j) x) (hroot z x hx) hd
  have hn : ContinuousAt (fun t : ℂ × Vec n => eval t.2 f.leadingCoeff) (z, x) :=
    ((analytic_eval _ x).comp_of_eq analyticAt_snd rfl).continuousAt
  refine ⟨c.withGraph ha hg ?_, fun _ => rfl⟩
  filter_upwards [hr, hn.eventually_ne hl] with t ht hn'
  constructor
  · intro hm
    exact ⟨mem_tail (P := P) (y := Fin.cons t.1 t.2) hm, ht.mp (hroot t.1 t.2 hm)⟩
  · rintro ⟨hm, heq⟩
    exact he t.1 t.2 hm hn' (ht.mpr heq)

private theorem exists_columns (P : Spec n) :
    ∃ (d : ℕ) (q : Pol n) (A : Fin d → Fin n → Pol n), (n:ℕ∞) ≤ Order.height P + d ∧ q ∉ P.asIdeal ∧
      ∀ x ∈ locus P, eval x q ≠ 0 → ∃ c : LocalChart (locus P) x d, Columns q A c.g := by
  induction n with
  | zero =>
    exact ⟨0, 1, 0, bot_le, P.isPrime.one_notMem, fun _ hx _ =>
      ⟨LocalChart.empty hx, Eventually.of_forall fun _ k => k.elim0⟩⟩
  | succ n ih =>
    obtain ⟨d, q, A, hb, hq, hc⟩ := ih (tail P)
    have hqe : embed q ∉ P.asIdeal := hq
    rcases step P with h | ⟨f, hf, hl, hd, he⟩
    · refine ⟨d + 1, embed q, Fin.cons (Fin.cons (embed q) 0)
        (fun k => Fin.cons 0 (fun i => embed (A k i))), ?_, hqe, ?_⟩
      · rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact add_le_add_left (hb.trans (add_le_add_left (height_tail_le P) _)) 1
      · intro x hx hno
        rw [eval_embed] at hno
        obtain ⟨c, hcol⟩ := hc _ (mem_tail hx) hno
        rw [← Fin.cons_self_tail x]
        exact ⟨c.withFree fun w y => ⟨fun hy => mem_tail (P := P) (y := Fin.cons w y) hy, h w y⟩,
          free_columns c.analytic hcol _⟩
    · let r := (finSuccEquiv ℂ n).symm f.derivative
      refine ⟨d, embed q * embed f.leadingCoeff * r, fun k => next f (A k), ?_,
        P.isPrime.mul_notMem (P.isPrime.mul_notMem hqe hl) hd, ?_⟩
      · rw [Nat.cast_add, Nat.cast_one]
        calc
          (n : ℕ∞) + 1 ≤ Order.height (tail P) + d + 1 := add_le_add_left hb 1
          _ = Order.height (tail P) + 1 + d := add_right_comm _ _ _
          _ ≤ _ := add_le_add_left (height_tail_add_one_le P ⟨f, hf, hl⟩) _
      · intro x hx hno
        simp only [map_mul, eval_embed, mul_ne_zero_iff] at hno
        obtain ⟨c, hcol⟩ := hc _ (mem_tail hx) hno.1.1
        have hr : f.derivative.eval₂ (eval (Fin.tail x)) (x 0) ≠ 0 := by
          rw [← eval_cons, Fin.cons_self_tail]
          exact hno.2
        rw [← Fin.cons_self_tail x]
        obtain ⟨C, hC⟩ := root_chart P f hf he c (by rwa [Fin.cons_self_tail]) hno.1.2 hr
        exact ⟨C, graph_columns c.analytic hcol f C.g C.analytic hC (C.lands.mono fun _ h => h _ hf)⟩

/-- One polynomial denominator and one list of tangent columns work
in generic charts for the entire irreducible affine locus. -/
theorem exists_tangent_columns (P : Spec n) :
    ∃ (d : ℕ) (q : MvPolynomial (Fin n) ℂ) (A : Fin d → Fin n → MvPolynomial (Fin n) ℂ),
      Order.coheight P ≤ (d : ℕ∞) ∧ q ∉ P.asIdeal ∧
      ∀ x ∈ locus P, eval x q ≠ 0 → ∃ c : LocalChart (locus P) x d,
        ∀ᶠ t in 𝓝 0, ∀ k i, fderiv ℂ c.g t (Pi.single k 1) i = eval (c.g t) (A k i) / eval (c.g t) q := by
  obtain ⟨d, q, A, hb, hq, hc⟩ := exists_columns P
  have h := height_add_coheight_le P
  have hh : Order.height P ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) (le_self_add.trans h)
  refine ⟨d, q, A, (ENat.add_le_add_iff_left hh).mp (h.trans hb), hq, fun x hx hn => ?_⟩
  obtain ⟨c, hcol⟩ := hc x hx hn
  have hne : eval (c.g 0) q ≠ 0 := by rw [c.center]; exact hn
  refine ⟨c, ?_⟩
  filter_upwards [hcol, ((analytic_eval q _).comp c.analytic).continuousAt.eventually_ne hne] with t ht hn' k i
  exact (eq_div_iff hn').mpr ((mul_comm _ _).trans (ht k i))

end
end ZilberPink.PrimeChart

/-!
## A smooth patch in fixed projective coordinates
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Topology Filter MvPolynomial
open scoped Topology
noncomputable section

structure Patch (B : ModelObj) (Y : Subvariety B.X) where
  U : Set B.X
  isOpen : IsOpen U
  nonempty : (U ∩ (Y : Set B.X)).Nonempty
  good : U ∩ (Y : Set B.X) ⊆ B.M.goodCoordinates Y (Order.height Y).toNat

variable {B : ModelObj} {Y : Subvariety B.X}

def Patch.piece (P : Patch B Y) : SmoothPiece B Y := by
  haveI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open P.isOpen P.nonempty)
  let C : ModelObj := ⟨_, B.n, B.M.onOpenClosed P.isOpen Y.isClosed,
    (B.M.smooth_on_goodCoordinates P.isOpen P.good).smooth⟩
  exact ⟨C, Subtype.val, (B.M.sameCoordinates_onOpenClosed P.isOpen Y.isClosed).regular,
    IsEmbedding.subtypeVal, P.U, P.isOpen, Subtype.range_val⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Differentiating finitely many regular functions on a common patch

Choose one affine chart and one family of tangent columns for the prime.
Shrink the patch to represent all the functions by polynomial fractions.
Their column derivatives are then regular functions on the patch.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter MvPolynomial
open scoped Topology
noncomputable section

variable {B : ModelObj} {Y : Subvariety B.X} {n d : ℕ}

private theorem lift_chart (P : Patch B Y) {j : Fin B.n}
    (h : ∃ x ∈ (Y : Set B.X), B.M.rep x j ≠ 0) (x : P.piece.B.X)
    (hj : B.M.rep (P.piece.val x) j ≠ 0)
    (c : LocalChart (PrimeChart.locus (B.M.chartPrime j Y h)) (B.M.chart j (P.piece.val x)) d) :
    ∃ Q : P.piece.B.M.LocalPlot univ x d, B.M.chart j ∘ P.piece.val ∘ Q.g =ᶠ[𝓝 0] c.g := by
  classical
  let M := P.piece.B.M
  let J : Fin P.piece.B.n := j
  let H := fun (t : Vec d) y => M.rep y J ≠ 0 ∧ M.chart J y = c.g t
  let g := fun t => if ht : ∃ y, H t y then ht.choose else x
  have hg (t) (ht : ∃ y, H t y) : H t (g t) := by
    simpa only [g, dif_pos ht] using ht.choose_spec
  have ht : Tendsto c.g (𝓝 0) (𝓝 (B.M.chart j (P.piece.val x))) := by
    simpa only [c.center] using c.analytic.continuousAt.tendsto
  obtain ⟨U, hU, hu⟩ := (B.M.near_of_isOpen P.isOpen x.property.1).in_chart hj
  have hm : ∀ᶠ t in 𝓝 0, H t (g t) := by
    filter_upwards [c.lands, ht.eventually (B.M.eventually_affinePiece j Y h hj), ht hU]
      with t hl he ht'
    obtain ⟨y, hy, hj', he'⟩ := he hl
    exact hg t ⟨⟨y, hu y hj' (he'.symm ▸ ht'), hy⟩, hj', he'⟩
  have hl := hm.mono fun _ h => h.1
  have he : M.chart J ∘ g =ᶠ[𝓝 0] c.g := hm.mono fun _ h => h.2
  let q := fun w : Vec B.n => w ∘ c.idx - B.M.chart j (P.piece.val x) ∘ c.idx
  have hq : AnalyticAt ℂ q (B.M.chart j (P.piece.val x)) :=
    (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (c.idx i)).sub analyticAt_const
  have h₀ : g 0 = x := M.eq_of_chart_eq hl.self_of_nhds hj (he.eq_of_nhds.trans c.center)
  have hr : M.Near x (fun y => y ∈ univ → M.rep y J ≠ 0 ∧ g (q (M.chart J y)) = y) := by
    refine ⟨J, hj, _, c.recover, fun y hy hw _ => ?_⟩
    have hey := hw (B.M.affinePiece_subset j Y h ⟨_, y.property.2, hy, rfl⟩)
    have hv := hg (q (M.chart J y)) ⟨y, hy, hey.symm⟩
    exact ⟨hy, M.eq_of_chart_eq hv.1 hy (hv.2.trans hey)⟩
  exact ⟨⟨J, g, q, ⟨J, hl, c.analytic.congr he.symm⟩, h₀, .of_forall fun _ => mem_univ _,
    hq, sub_self _, hr⟩, he⟩

private abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ

private def diffNum (A : Fin n → Pol n) (p : Pol n) := ∑ i, pderiv i p * A i

private def ratioNum (A : Fin n → Pol n) (p h : Pol n) :=
  h * diffNum A p - p * diffNum A h

private theorem ratio_derivative {f : Vec d → ℂ} {g : Vec d → Vec n} {t v : Vec d}
    (hg : AnalyticAt ℂ g t) (q : Pol n) (A : Fin n → Pol n)
    (hq : eval (g t) q ≠ 0) (hA : ∀ i, fderiv ℂ g t v i = eval (g t) (A i) / eval (g t) q)
    (p h : Pol n) (hh : eval (g t) h ≠ 0)
    (he : f =ᶠ[𝓝 t] fun x => eval (g x) p / eval (g x) h) :
    fderiv ℂ f t v = eval (g t) (ratioNum A p h) / eval (g t) (q * h^2) := by
  let E := fun (a : Pol n) x => eval (g x) a
  have ha (a : Pol n) : AnalyticAt ℂ (E a) t :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hg) a
  have hd (a : Pol n) : fderiv ℂ (E a) t v = eval (g t) (diffNum A a) / eval (g t) q := by
    change fderiv ℂ ((fun z => eval z a) ∘ g) t v = _
    have hz : AnalyticAt ℂ (fun z => eval z a) (g t) :=
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) a
    rw [fderiv_comp _ hz.differentiableAt hg.differentiableAt, ContinuousLinearMap.comp_apply,
      Precision.Locus.differential]
    simp only [Precision.Locus.gradient, dotProduct, diffNum, map_sum, map_mul,
      hA, ← mul_div_assoc, ← Finset.sum_div]
  have hf := ((ha p).div (ha h) hh).congr he.symm
  have hm : (fun x => f x * E h x) =ᶠ[𝓝 t] E p := by
    filter_upwards [he, (ha h).continuousAt.eventually_ne hh] with x hx hn
    exact (eq_div_iff hn).mp hx
  have hv : f t * fderiv ℂ (E h) t v + E h t * fderiv ℂ f t v = fderiv ℂ (E p) t v := by
    have h' := hm.fderiv_eq (𝕜:=ℂ)
    rw [fderiv_fun_mul hf.differentiableAt (ha h).differentiableAt] at h'
    exact DFunLike.congr_fun h' v
  rw [hd p, hd h, he.eq_of_nhds] at hv
  simp only [E, ratioNum, map_sub, map_mul, map_pow] at hv ⊢
  field_simp at hv ⊢
  linear_combination hv

/-- One nonempty smooth open and one family of regular functions
describe the column derivatives of all the given functions there. -/
theorem exists_columns (Y : Subvariety B.X) {u : Fin n → B.X → ℂ} (hu : ∀ i, Scalar B (u i)) :
    ∃ (P : Patch B Y) (v : Fin (Order.height Y).toNat → Fin n → P.piece.B.X → ℂ),
      (∀ k i, Scalar P.piece.B (v k i)) ∧
      ∀ x, ∃ Q : P.piece.B.M.LocalPlot univ x (Order.height Y).toNat,
        ∀ᶠ t in 𝓝 0, ∀ k i, fderiv ℂ (u i ∘ P.piece.val ∘ Q.g) t (Pi.single k 1) = v k i (Q.g t) := by
  classical
  obtain ⟨j, h, hh⟩ := B.M.exists_chartPrime_height Y
  obtain ⟨d, q, A, hb, hq, hc⟩ := PrimeChart.exists_tangent_columns (B.M.chartPrime j Y h)
  let D := {x | B.M.rep x j ≠ 0 → eval (B.M.chart j x) q = 0}
  have ho : IsOpen Dᶜ := (B.M.isClosed_chart_equation j q).isOpen_compl
  have hn : ¬ (Y : Set B.X) ⊆ D := fun hy => hq ((B.M.mem_chartPrime j Y h q).mpr hy)
  let W := B.M.goodCoordinates Y (Order.height Y).toNat
  have hw : IsOpen W := B.M.isOpen_goodCoordinates _ _
  obtain ⟨x, hx, hxq, hxw⟩ := Y.isIrreducible.2 Dᶜ W ho hw (not_subset.mp hn)
    (inter_comm W _ ▸ B.M.exists_goodCoordinates Y)
  have hD {y : B.X} (hy : y ∈ Dᶜ) : B.M.rep y j ≠ 0 ∧ eval (B.M.chart j y) q ≠ 0 :=
    ⟨fun he => hy fun h => (h he).elim, fun he => hy fun _ => he⟩
  have hj := hD hxq
  have he : d = (Order.height Y).toNat := by
    obtain ⟨c, _⟩ := hc _ (B.M.affinePiece_subset j Y h ⟨x, hx, hj.1, rfl⟩) hj.2
    obtain ⟨C⟩ := B.M.immersedPlot_of_chart hj.1 c
    have hd := B.M.immersion_dim_le (B.M.height_lt_top (whole B.X)) C.lands C.chart
      (C.plot.analytic_chart C.chart.self_of_nhds) C.immersed
    change (d : ℤ) ≤ (Order.height Y).toNat at hd
    have hle := ENat.toNat_le_of_le_coe (hh.trans hb)
    omega
  subst d
  choose p a ha using fun i => (hu i).ratio hj.1
  obtain ⟨U, hU, hu', hxu⟩ := mem_nhds_iff.mp (eventually_all.mpr ha)
  let P : Patch B Y := ⟨Dᶜ ∩ W ∩ U, (ho.inter hw).inter hu', ⟨x, ⟨⟨hxq, hxw⟩, hxu⟩, hx⟩, fun _ h => h.1.1.2⟩
  let w := B.M.chart j ∘ P.piece.val
  have hj' (y : P.piece.B.X) : B.M.rep (P.piece.val y) j ≠ 0 ∧ eval (w y) q ≠ 0 :=
    hD y.property.1.1.1
  have ha' (y : P.piece.B.X) (i : Fin n) : eval (w y) (a i) ≠ 0 ∧
      u i (P.piece.val y) = eval (w y) (p i) / eval (w y) (a i) :=
    hU y.property.1.2 i
  let v := fun k i y => eval (w y) (ratioNum (A k) (p i) (a i)) / eval (w y) (q * (a i)^2)
  refine ⟨P, v, ?_, ?_⟩
  · intro k i
    apply Scalar.of_ratio
    intro y
    refine ⟨j, (hj' y).1, ratioNum (A k) (p i) (a i), q * (a i)^2, .of_forall fun z => ⟨?_, rfl⟩⟩
    change eval (w z) (q * (a i)^2) ≠ 0
    rw [map_mul, map_pow]
    exact mul_ne_zero (hj' z).2 (pow_ne_zero _ (ha' z i).1)
  intro y
  obtain ⟨c, hcol⟩ := hc _ (B.M.affinePiece_subset j Y h ⟨_, y.property.2, (hj' y).1, rfl⟩) (hj' y).2
  obtain ⟨Q, hQ⟩ := lift_chart P h y (hj' y).1 c
  refine ⟨Q, ?_⟩
  filter_upwards [hQ.eventuallyEq_nhds, hcol, c.analytic.eventually_analyticAt] with t ht ht' hct k i
  have hwt : w (Q.g t) = c.g t := ht.eq_of_nhds
  have heq : (u i ∘ P.piece.val ∘ Q.g) =ᶠ[𝓝 t] fun s => eval (c.g s) (p i) / eval (c.g s) (a i) := by
    filter_upwards [ht] with s hs
    rw [← show w (Q.g s) = c.g s from hs]
    exact (ha' (Q.g s) i).2
  unfold v
  rw [hwt]
  exact ratio_derivative hct q (A k) (hwt ▸ (hj' (Q.g t)).2) (ht' k) (p i) (a i)
    (hwt ▸ (ha' (Q.g t) i).1) heq

end
end ZilberPink.Coordinates.HorizontalDimension

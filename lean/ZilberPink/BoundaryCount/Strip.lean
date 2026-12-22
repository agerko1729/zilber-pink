import ZilberPink.BoundaryCount.Disks
import ZilberPink.BoundaryCount.Sampling
import ZilberPink.BoundaryCount.Functions
import ZilberPink.PointBounds.Incidence

/-!
# Counting on a strip of unbounded depth

For each interpolation degree, clear the monomials in the period
coordinates by a common denominator. Linear combinations then
expand in a common finite family of exponential polynomials
multiplied by units analytic at the puncture. A nonzero coefficient
vector still gives a nonzero expansion by algebraic independence.

The sample points lie in a horizontal strip extending arbitrarily far
to the right. The count bounds their number by a fixed power of a
scale H, even when the integer coordinates are bounded by H to an
arbitrarily large fixed power. The dependence on the strip and the
power appears in the thresholds.
-/

namespace ZilberPink.IncidenceCount.Strip

open Coordinates Filter
open scoped Topology
noncomputable section

variable {q s : ℕ}

private theorem expand {J : Type} [Fintype J] (g : J → Fin s → ℂ → ℂ)
    (hg : ∀ j i, AnalyticAt ℂ (g j i) 0) :
    ∃ p, ∃ M : Model p, ∃ A : ℝ, ∀ c : J → ℂ, ∃ P : Fin p → Polynomial ℂ,
      (∀ i, (P i).natDegree ≤ s) ∧ ∀ t : ℂ, A ≤ t.re →
        M.value P t = ∑ j, c j * ∑ l : Fin s, t^l.val * g j l (Complex.exp (-t)) := by
  classical
  let e := Fintype.equivFin (J × Fin s)
  obtain ⟨p, n, U, hn, hU, he⟩ := distinct_orders _ (fun i => g (e.symm i).1 (e.symm i).2)
    (fun i => hg _ _)
  let M : Model p := ⟨n, hn, U, fun i => (hU i).1, fun i => (hU i).2⟩
  have hx (a : J × Fin s) : ∃ c : Fin p → ℂ, ∀ᶠ t in 𝓝 (0:ℂ),
      g a.1 a.2 t = ∑ i, c i * t^n i * U i t := by
    simpa using he (e a)
  choose a ha using hx
  obtain ⟨A, hA⟩ := Model.deep (eventually_all.mpr ha)
  refine ⟨p, M, A, fun c => ?_⟩
  let P i := ∑ j : J × Fin s, Polynomial.monomial j.2.val (c j.1 * a j i)
  refine ⟨P, fun i => Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_), fun t ht => ?_⟩
  · exact (Polynomial.natDegree_monomial_le _).trans j.2.isLt.le
  have hi (j : J) (l : Fin s) := hA t ht (j, l)
  simp only [Model.value, Model.term, M, P, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hi j l, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

open SectorPlot
variable {x : ℂ → Fin q → ℂ} {C b : ℝ} {c : ℂ}

private theorem regular_mon {L : ℕ} (hx : ∀ i, Regular b c (fun t => x t i)) (e : Box q L) :
    Regular b c (fun t => mon (x t) e) := by
  have h := Regular.polynomial (∏ i, (MvPolynomial.X i : MvPolynomial (Fin q) ℂ)^(e i).val) hx
  simpa [mon] using h

private theorem mon_indep {L : ℕ} (hC : 0 ≤ C) (hc : c ∈ half b) (hx : ∀ i, Regular b c (fun t => x t i))
    (hi : ∀ P : MvPolynomial (Fin q) ℂ, (∀ᶠ t in tail C, MvPolynomial.eval (x t) P = 0) → P = 0)
    (a : Box q L → ℂ) (ha : ∀ᶠ t in tail C, form x a t = 0) : a = 0 := by
  letI := neBot_tail C hC
  have hf : Regular b c (form x a) :=
    Regular.sum _ fun i => (Regular.const (a i)).mul (regular_mon hx i)
  exact forms_independent (fun P hp => hi P ((Regular.polynomial P hx).zero_of_near hc hp C))
    a (hf.zero_of_tail hc ha.frequently)

/-- A common denominator and a single expansion work for all
coefficient vectors. Nonzero relations stay nonzero in the model. -/
theorem forms (L : ℕ) (hC : 0 ≤ C) (hc : c ∈ half b) (hx : ∀ i, Regular b c (fun t => x t i))
    (hi : ∀ P : MvPolynomial (Fin q) ℂ, (∀ᶠ t in tail C, MvPolynomial.eval (x t) P = 0) → P = 0) :
    ∃ p d, ∃ (M : Model p) (B : ℝ) (f : ℂ → ℂ), ∀ a : Box q L → ℂ,
      ∃ P : Fin p → Polynomial ℂ, (∀ i, (P i).natDegree ≤ d) ∧ (a ≠ 0 → ∃ i, P i ≠ 0) ∧
        ∀ t ∈ sector C B, M.value P t = f t * form x a t := by
  classical
  let e := Fintype.equivFin (Box q L)
  let y (t : ℂ) i := mon (x t) (e.symm i)
  obtain ⟨s, B, hB, hb⟩ := rows (f := y) hc (fun i => regular_mon hx (e.symm i))
  obtain ⟨D, hD⟩ := hb C
  let g (i : Box q L) := B (e i).succ
  obtain ⟨p, M, A, hA⟩ := expand g (fun i j => hB _ j)
  let f := SectorPlot.row B 0
  refine ⟨p, s, M, max A D, f, fun a => ?_⟩
  obtain ⟨P, hp, he⟩ := hA a
  have hv (t : ℂ) (ht : t ∈ sector C (max A D)) : f t ≠ 0 ∧ M.value P t = f t * form x a t := by
    obtain ⟨hn, hy⟩ := hD ⟨ht.1, (le_max_right ..).trans ht.2⟩
    refine ⟨hn, ?_⟩
    rw [he t ((le_max_left ..).trans ht.2), form, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := congrFun hy (e j)
    simp only [SectorPlot.value, y, Equiv.symm_apply_apply, div_eq_iff hn] at hj
    change a j * SectorPlot.row B (e j).succ t = f t * (a j * mon (x t) j)
    rw [hj]; unfold f; ring
  refine ⟨P, hp, fun ha => ?_, fun t ht => (hv t ht).2⟩
  by_contra! hz
  apply ha
  apply mon_indep hC hc hx hi
  refine ⟨max A D, fun t ht => ?_⟩
  obtain ⟨hn, hh⟩ := hv t ht
  have h : M.value P t = 0 := by simp [Model.value, Model.term, hz]
  exact (mul_eq_zero.mp (hh.symm.trans h)).resolve_left hn

end
end ZilberPink.IncidenceCount.Strip

/-! Marked disks give uniform counting without a depth cutoff. -/

namespace ZilberPink.IncidenceCount.Strip.Model
open Set Metric
noncomputable section

variable {p : ℕ} (M : Model p) {U : Type} [Fintype U] [DecidableEq U]

theorem deep_step (d n T : ℕ) (C : ℝ) (hm : T < Fintype.card U)
    (ht : 2*(T*(4*n+1)) ≤ Fintype.card U) :
    ∃ A B : ℝ, ∀ H ≥ B, ∀ (I : Type) (E : Finset I) (z : I → ℂ) (Y : U → I → ℤ),
      H^25 ≤ (E.card:ℝ) → InjOn z E →
      (∀ i ∈ E, |(z i).im| ≤ C ∧ A ≤ (z i).re) →
      (∀ j i, i ∈ E → ‖(Y j i:ℂ)‖ ≤ H^n) →
      M.Relations d T (fun i : E => z i.val) (fun j (i : E) => (Y j i.val:ℂ)) →
      ∃ F ⊆ E, (E.card:ℝ) ≤ H^25*F.card ∧ ¬LinearIndependent ℂ (fun j (i : F) => (Y j i.val:ℂ)) := by
  classical
  obtain ⟨A, D, R, hD, hR, hfar⟩ := M.far_eliminate (U:=U) d T C
  obtain ⟨L, ρ, B, hρ, hnear⟩ := M.near_step d n T hm ht
  let m := Fintype.card U
  let Q := 2^m*(m*p*(d+2))+1
  obtain ⟨L', V, hV⟩ := M.strip_cluster (U:=U) d n Q C D ρ (by linarith) hρ
  let W := 64*((m:ℝ)+1)^2*(2*m*eliminationBound m R)
  refine ⟨max A (max L L'), max 2 (max B (max V (W+1))), ?_⟩
  intro H hH I E z Y hE hi hz hy hrel
  simp only [max_le_iff] at hH
  obtain ⟨h₂, hB, hV', hW⟩ := hH
  have h₁ : 1 ≤ H := by linarith
  have hu : E.Nonempty := Finset.card_pos.mp (by exact_mod_cast ((by positivity : 0 < H^25).trans_le hE))
  obtain ⟨S, hS, hg⟩ := hfar E _ _ (fun i => ⟨(hz i.val i.property).1,
    (le_max_left ..).trans (hz i.val i.property).2⟩) hrel
  obtain ⟨P, hp, ⟨j, i, hij⟩, he⟩ := hrel Finset.univ hm
  let P' i (j : U) := P ⟨j, Finset.mem_univ _⟩ i
  have he' (i) (hi : i ∈ E) : ∑ j, M.value (fun m => P' m j) (z i) * (Y j i:ℂ) = 0 := by
    rw [←Finset.sum_attach]
    simpa only [Finset.attach_eq_univ, P'] using he ⟨i, hi⟩
  obtain ⟨F, hF, hc, h⟩ := hV H hV' P' (fun i j => hp _ i) ⟨i, j.val, hij⟩ I E z Y S hu hS
    (fun i hi => ⟨(le_max_right L L').trans ((le_max_right ..).trans (hz i hi).2), (hz i hi).1⟩)
    (fun i hi j => hy j i hi) he'
  have hc' : (E.card:ℝ) ≤ H^25*F.card := hc.trans (by gcongr; norm_num)
  rcases h with ⟨a, ha, h⟩|h
  swap
  · exact ⟨F, hF, hc', h⟩
  rcases h with h|⟨r, hr, h, h'⟩
  · have hF' : H^15 ≤ (F.card:ℝ) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < H^10)
      rw [←pow_add]
      exact hE.trans hc
    have hrel' : M.Relations d T (fun i : F => z i.val) (fun j (i : F) => (Y j i.val:ℂ)) := by
      intro s hs
      obtain ⟨P, hP, hn, he⟩ := hrel s hs
      exact ⟨P, hP, hn, fun i => he ⟨i.val, hF i.property⟩⟩
    obtain ⟨G, hG, hh, hdep⟩ := hnear _ ((le_max_left L L').trans ((le_max_right ..).trans (hz a ha).2)) H hB I F z Y hF'
      (hi.mono hF) h (fun j i hi => hy j i (hF hi)) hrel'
    refine ⟨G, hG.trans hF, hc.trans ?_, hdep⟩
    rw [show H^25 = H^10 * H^15 by rw [←pow_add], mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  refine ⟨F, hF, hc', ?_⟩
  have he : Reduces (fun i : F => z i.val) (fun j (i : F) => (Y j i.val:ℂ)) (z a) r R T := by
    intro s hs
    obtain ⟨j, hj, g, ha', hb, he⟩ := hg ⟨a, ha⟩ r h s hs
    exact ⟨j, hj, g, fun l _ v hv => ⟨ha' l v hv, hb l v hv⟩, fun i => he ⟨i.val, hF i.property⟩
      ((h' i.val i.property).trans (div_le_self hr.le h₁))⟩
  exact he.dependent hR hr h₂ (by omega) ht ((lt_add_one W).trans_le hW)
    (fun i => h' i.val i.property) (fun j i => hy j i.val (hF i.property))

end
end ZilberPink.IncidenceCount.Strip.Model

/-!
# Counting on logarithmic sectors

Order the subsets of integer coordinates by decreasing size.
-/

namespace ZilberPink.IncidenceCount

open Coordinates Filter Set SectorPlot
open scoped Topology
noncomputable section

variable {p h : ℕ} (F : Family h (p+2) p) (k : ℕ) (x : ℂ → Fin (p+2) → ℂ)
    {C b : ℝ} (hC : 0 ≤ C) {c : ℂ} (hc : c ∈ half b) (hx : ∀ i, Regular b c (fun t => x t i))
    (hi : ∀ P : MvPolynomial (Fin (p+2)) ℂ, (∀ᶠ t in tail C, MvPolynomial.eval (x t) P = 0) → P = 0)

include hC hc hx hi in
private theorem sector_step (d : ℕ) (J : Finset (Fin h)) :
    ∃ e : ℕ, ∃ L B : ℝ, ∀ H ≥ B, ∀ (I : Type) (E : Finset I) (z : I → ℂ) (w : I → Fin h → ℤ),
      H^25 ≤ (E.card:ℝ) → InjOn z E → (∀ i ∈ E, z i ∈ sector C L) →
      (∀ i ∈ E, ∀ j, ‖(w i j:ℂ)‖ ≤ H^k) →
      (∀ i ∈ E, Fin.append (fun j => (w i j:ℂ)) (x (z i)) ∈ F.locus) →
      (∀ K : Finset (Fin h), J.card < K.card → Dependent (sample w E) d K) →
      ∃ G ⊆ E, (E.card:ℝ) ≤ H^25*G.card ∧ Dependent (sample w G) e J := by
  classical
  obtain ⟨L, T, ht, hr⟩ := F.relations d k J
  let U := Column J L
  let m := Fintype.card U
  have hm : 0 < m := Fintype.card_pos
  have hT : T < m := by
    change 2*(T*(4*(k*(h*L))+1)) ≤ m at ht
    have : T ≤ T*(4*(k*(h*L))+1) := Nat.le_mul_of_pos_right T (by omega)
    omega
  obtain ⟨a, l, M, D, g, hg⟩ := Strip.forms L hC hc hx hi
  obtain ⟨A, B, hB⟩ := M.deep_step l (k*(h*L)) T C hT ht
  refine ⟨h*L, max D A, max 1 B, fun H hH I E z w hs hzi hz hw hf hd => ?_⟩
  let Y : U → I → ℤ := values w
  have hy (j : U) (i : I) (he : i ∈ E) : ‖(Y j i:ℂ)‖ ≤ H^(k*(h*L)) := by
    rw [pow_mul]
    exact values_bound (fun i : E => w i.val) (one_le_pow₀ ((le_max_left ..).trans hH))
      (fun i => hw i.val i.property) j ⟨i, he⟩
  have hu := hr E (fun i => w i.val) (fun i => x (z i.val)) (fun i => hf i.val i.property) hd
  have hrel : M.Relations l T (fun i : E => z i.val) (fun j (i : E) => (Y j i.val:ℂ)) := by
    intro s h
    obtain ⟨c, ⟨j, hj⟩, he⟩ := hu s Subtype.val (by rwa [Fintype.card_coe])
    choose P hP hn hr using fun j => hg (c j)
    refine ⟨P, hP, ⟨j, hn j hj⟩, fun i => ?_⟩
    have hw := hz i.val i.property
    have h' (j : s) := hr j (z i.val) ⟨hw.1, (le_max_left ..).trans hw.2⟩
    have hh : ∑ j : s, form x (c j) (z i.val) * (Y j.val i.val:ℂ) = 0 := he i
    simp only [h', mul_assoc, ←Finset.mul_sum, hh, mul_zero]
  obtain ⟨G, hG, hh, hg⟩ := hB H ((le_max_right ..).trans hH) I E z Y hs hzi
    (fun i hi => ⟨(hz i hi).1, (le_max_right ..).trans (hz i hi).2⟩) hy hrel
  exact ⟨G, hG, hh, dependent_of_values (fun i : G => w i.val) hg⟩

include hC hc hx hi in
private theorem sector_induction (A : Finset (Finset (Fin h))) (d : ℕ) :
    ∃ L B : ℝ, ∀ H ≥ B, ∀ (I : Type) (E : Finset I) (z : I → ℂ) (w : I → Fin h → ℤ),
      InjOn z E → (∀ i ∈ E, z i ∈ sector C L) →
      (∀ i ∈ E, ∀ j, ‖(w i j:ℂ)‖ ≤ H^k) →
      (∀ i ∈ E, Fin.append (fun j => (w i j:ℂ)) (x (z i)) ∈ F.locus) →
      (∀ J, J ∉ A → Dependent (sample w E) d J) → (E.card:ℝ) ≤ H^(25*A.card) := by
  classical
  induction A using Finset.strongInduction generalizing d with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with he|he
    · refine ⟨0, 1, fun H hH I E z w _ _ _ _ hd => ?_⟩
      obtain ⟨P, hP, _, ha, hv⟩ := hd ∅ (by simp [he])
      rcases E.eq_empty_or_nonempty with rfl|⟨i, hi⟩
      · simp [he]
      have hp := MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp ha)
      have hu := hv ⟨i, hi⟩
      rw [hp, MvPolynomial.eval_C] at hu
      exact (hP (hp.trans (by rw [hu, map_zero]))).elim
    obtain ⟨J, hJ, hmax⟩ := A.exists_max_image (fun J => J.card) he
    obtain ⟨e, L, B, hB⟩ := sector_step F k x hC hc hx hi d J
    obtain ⟨M, D, hD⟩ := ih (A.erase J) (Finset.erase_ssubset hJ) (max d e)
    refine ⟨max L M, max 1 (max B D), fun H hH I E z w hi hz hw hf hd => ?_⟩
    simp only [max_le_iff] at hH
    have hn := Finset.card_erase_add_one hJ
    rcases le_total (E.card:ℝ) (H^25) with hs|hs
    · exact hs.trans (pow_le_pow_right₀ hH.1 (by omega))
    have hz' (l) (hl : l ≤ max L M) (i) (hi : i ∈ E) : z i ∈ sector C l :=
      ⟨(hz i hi).1, hl.trans (hz i hi).2⟩
    obtain ⟨G, hG, hg, hrel⟩ := hB H hH.2.1 I E z w hs hi (hz' _ (le_max_left ..)) hw hf
      (fun K hK => hd K (fun ht => hK.not_ge (hmax K ht)))
    have hh : (G.card:ℝ) ≤ H^(25*(A.erase J).card) := by
      apply hD H hH.2.2 I G z w (hi.mono hG) (fun i h => hz' _ (le_max_right ..) i (hG h))
        (fun i h => hw i (hG h)) (fun i h => hf i (hG h))
      intro K hK
      by_cases he : K = J
      · subst K
        exact hrel.restrict (by rfl) (le_max_right ..)
      exact (hd K (fun ht => hK (Finset.mem_erase.mpr ⟨he, ht⟩))).restrict hG (le_max_left ..)
    rw [show 25*A.card = 25 + 25*(A.erase J).card by omega, pow_add]
    exact hg.trans (mul_le_mul_of_nonneg_left hh (pow_nonneg (zero_le_one.trans hH.1) _))

include hC hc hx hi in
/-- Uniform counting on a horizontal strip. The coordinates are
quotients of polynomials in the logarithmic parameter with analytic
disk coefficients. They must satisfy no polynomial identity over ℂ on
the tail of the strip. The real part has no upper bound. -/
theorem Family.strip_count :
    ∃ L B : ℝ, ∀ H ≥ B, ∀ (I : Type) (E : Finset I) (z : I → ℂ) (w : I → Fin h → ℤ),
      InjOn z E → (∀ i ∈ E, z i ∈ sector C L) →
      (∀ i ∈ E, ∀ j, ‖(w i j:ℂ)‖ ≤ H^k) →
      (∀ i ∈ E, Fin.append (fun j => (w i j:ℂ)) (x (z i)) ∈ F.locus) →
      (E.card:ℝ) ≤ H^(25*2^h) := by
  classical
  obtain ⟨L, B, hB⟩ := sector_induction F k x hC hc hx hi Finset.univ 0
  refine ⟨L, B, fun H hH I E z w hzi hz hw hf => ?_⟩
  simpa using hB H hH I E z w hzi hz hw hf (fun _ h => (h (Finset.mem_univ _)).elim)

end
end ZilberPink.IncidenceCount

import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Order.Filter.Cocardinal
import ZilberPink.DiskFlowFinite
import ZilberPink.HeckeLiftDetect
import ZilberPink.NodeHeckeRelation
import ZilberPink.SchneiderCurve
import ZilberPink.SchneiderDegrees
import ZilberPink.SchneiderPeriods
import ZilberPink.SchneiderPole

/-!
# From bounded period translations to a Hecke correspondence

Clear the two basis periods separately. In one of the two directions
the rescaled lattice has at most the area of the target lattice.
-/

namespace ZilberPink.Schneider.Curve

open Legendre Legendre.CM
noncomputable section

variable (D E : Curve) {β : ℂ} {L : ℕ}

private theorem matrix_of_periods {t : ℂ} (ht : t ≠ 0)
    (h₁ : t ∈ E.L.lattice) (h₂ : t * D.tau ∈ E.L.lattice) :
    ∃ A : MatZ, frac A E.tau = D.tau ∧ (A.det : ℝ) * E.tau.im = ‖t‖^2 * D.tau.im := by
  obtain ⟨d,c,hc⟩ := PeriodPair.mem_lattice.mp h₁
  obtain ⟨b,a,ha⟩ := PeriodPair.mem_lattice.mp h₂
  let A : MatZ := !![a,b;c,d]
  have hr : Legendre.CM.row A E.tau 1 = t := by simpa [Legendre.CM.row,A,E.first,tau,add_comm] using hc
  have hs : Legendre.CM.row A E.tau 0 = t * D.tau := by simpa [Legendre.CM.row,A,E.first,tau,add_comm] using ha
  have hf : frac A E.tau = D.tau := by rw [frac,hs,hr,mul_div_cancel_left₀ _ ht]
  have h := frac_im A E.tau
  rw [hf,hr,←Complex.sq_norm,eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)),mul_comm] at h
  exact ⟨A,hf,h.symm⟩

private theorem correspondence_of_area_le (hβ : β ≠ 0) (ha : ‖β‖^2 * D.tau.im ≤ E.tau.im)
    (hd : ∀ a ∈ D.L.lattice, ∃ n : ℕ, 0 < n ∧ n ≤ L ∧ (n:ℂ) * (β*a) ∈ E.L.lattice) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L^4 ∧ Correspondence N (Delta.J E.tau + 768) (Delta.J D.tau + 768) := by
  obtain ⟨n,hn,hn',ht⟩ := hd D.L.ω₁ D.L.ω₁_mem_lattice
  obtain ⟨m,hm,hm',hs⟩ := hd D.tau D.L.ω₂_mem_lattice
  rw [D.first,mul_one] at ht
  let t := ((n*m:ℕ):ℂ) * β
  have ht' : t ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (mul_pos hn hm).ne') hβ
  have h₁ : t ∈ E.L.lattice := by
    simpa only [t,Nat.cast_mul,nsmul_eq_mul,←mul_assoc,mul_comm (m:ℂ) (n:ℂ)] using E.L.lattice.nsmul_mem ht m
  have h₂ : t * D.tau ∈ E.L.lattice := by
    simpa only [t,Nat.cast_mul,nsmul_eq_mul,mul_assoc] using E.L.lattice.nsmul_mem hs n
  obtain ⟨A,hf,he⟩ := matrix_of_periods D E ht' h₁ h₂
  have hE : 0 < E.tau.im := E.positive
  have hp : 0 < (A.det:ℝ) := by
    apply pos_of_mul_pos_left _ hE.le
    rw [he]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ht')) D.positive
  have hA : 0 < A.det := by exact_mod_cast hp
  have hB : (A.det:ℝ) ≤ (((n*m:ℕ):ℝ))^2 := by
    apply le_of_mul_le_mul_right _ hE
    rw [he,show ‖t‖ = ((n*m:ℕ):ℝ) * ‖β‖ by simp only [t,norm_mul,Complex.norm_natCast],mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  let N := A.det.toNat
  have hN : A.det = N := by unfold N; omega
  rw [hN] at hA hB
  have hb : N ≤ (n*m)^2 := by exact_mod_cast hB
  have hc : (n*m)^2 ≤ L^4 := by
    calc
      _ ≤ (L*L)^2 := by gcongr
      _ = _ := by ring
  exact ⟨N,by exact_mod_cast hA,hb.trans hc,E.tau,E.positive,rfl,A,hN,by rw [hf]⟩

/-- Reciprocal translation bounds give a determinant bound independent
of the speed and the markings. No reduction of the periods is required. -/
theorem correspondence_of_translations (hβ : β ≠ 0)
    (hd : ∀ a ∈ D.L.lattice, ∃ n : ℕ, 0 < n ∧ n ≤ L ∧ (n:ℂ) * (β*a) ∈ E.L.lattice)
    (he : ∀ a ∈ E.L.lattice, ∃ n : ℕ, 0 < n ∧ n ≤ L ∧ (n:ℂ) * (β⁻¹*a) ∈ D.L.lattice) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L^4 ∧ Correspondence N (Delta.J D.tau + 768) (Delta.J E.tau + 768) := by
  rcases le_total (‖β‖^2 * D.tau.im) E.tau.im with h | h
  · obtain ⟨N,hN,hb,hc⟩ := correspondence_of_area_le D E hβ h hd
    exact ⟨N,hN,hb,Node.correspondence_symm hN hc⟩
  refine correspondence_of_area_le E D (inv_ne_zero hβ) ?_ he
  rw [norm_inv,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hβ))]
  exact h

end
end ZilberPink.Schneider.Curve

/-!
## Degree bounds on period multiples from a polynomial relation

Outside a countable set, inequivalent translates of the elliptic
coordinate take distinct values. Specializing a polynomial relation
there bounds the number of translates by its degree.
-/

namespace ZilberPink.Schneider.Curve

open Function Set Filter Legendre.AtInfinity Legendre.CuspBalance Polynomial
open scoped Topology
noncomputable section

private theorem avoids {S : Set ℂ} (h : S.Countable) : ∀ᶠ z in cocountable, z ∉ S :=
  mem_cocountable.mpr (by simpa only [compl_compl] using h : Sᶜᶜ.Countable)

private instance : NeBot (cocountable : Filter ℂ) := by
  constructor
  intro he
  have h : (∅ : Set ℂ) ∈ cocountable := by rw [he]; simp
  have hc : (univ : Set ℂ).Countable := by simpa using mem_cocountable.mp h
  exact Set.not_countable_univ (α := ℝ) (hc.preimage Complex.ofReal_injective)

private theorem pull {p : ℂ → Prop} (h : ∀ᶠ z in cocountable, p z)
    {f : ℂ → ℂ} (hf : Injective f) : ∀ᶠ z in cocountable, p (f z) :=
  mem_cocountable.mpr ((mem_cocountable.mp h).preimage hf)

private theorem generic_nonzero {S : Set ℂ} (hc : S.Countable) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Sᶜ) (hn : ¬ ∀ z ∉ S, f z = 0) :
    ∀ᶠ z in cocountable, f z ≠ 0 := by
  have h := Legendre.HeckeLift.analytic_count
    (hc.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected hf hn
  filter_upwards [avoids hc, avoids h] with z hz hh he
  exact hh ⟨he,hz⟩

theorem generic_eval (D : Curve) {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∀ᶠ z in cocountable, P.eval (D.xFn z) ≠ 0 := by
  refine generic_nonzero (countable_lattice D.L)
    (fun _ hz => (analyticAt_id.aeval_polynomial P).comp (D.x_analytic hz)) ?_
  intro h
  apply hP
  apply Polynomial.funext
  intro x
  obtain ⟨z,hz,rfl⟩ := D.surjective x
  simpa using h z hz

/-- A nonperiod shift can only preserve the elliptic coordinate on a countable set. -/
theorem generic_translate (D : Curve) {v : ℂ} (hv : v ∉ D.L.lattice) :
    ∀ᶠ z in cocountable, D.xFn z ≠ D.xFn (z + v) := by
  let S := (D.L.lattice : Set ℂ) ∪ (fun z : ℂ => z+v) ⁻¹' (D.L.lattice : Set ℂ)
  have hc : S.Countable := (countable_lattice D.L).union
    ((countable_lattice D.L).preimage (fun _ _ h => add_right_cancel h))
  have ht {a : ℂ} (ha : a+v ∉ D.L.lattice) : AnalyticAt ℂ (fun z => D.xFn (z+v)) a :=
    (D.x_analytic ha).comp_of_eq (analyticAt_id.fun_add analyticAt_const) rfl
  have hf : AnalyticOnNhd ℂ (fun z => D.xFn z - D.xFn (z+v)) Sᶜ :=
    fun _ hz => (D.x_analytic (fun h => hz (.inl h))).sub (ht (fun h => hz (.inr h)))
  simp_rw [show ∀ z : ℂ, (D.xFn z ≠ D.xFn (z+v)) ↔ (D.xFn z - D.xFn (z+v) ≠ 0) from fun _ => sub_ne_zero.symm]
  apply generic_nonzero hc hf
  intro h
  have hg : ContinuousAt (fun z => D.pole 0 z - z^2 * D.xFn (z+v)) 0 :=
    ((D.pole_analytic 0).sub ((analyticAt_id.pow 2).mul (ht (by simpa using hv)))).continuousAt
  have hh : ∀ᶠ z in 𝓝 (0:ℂ), D.pole 0 z - z^2 * D.xFn (z+v) ≠ 0 :=
    hg.eventually_ne (by simp [pole_self,D.hw])
  have hr : ∀ᶠ z in 𝓝 (0:ℂ), z+v ∉ D.L.lattice :=
    (continuousAt_id.add continuousAt_const).tendsto.eventually
      (D.L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hv))
  have hs : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 ∧ z ∉ S ∧ D.pole 0 z - z^2 * D.xFn (z+v) ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (D.L.compl_lattice_diff_singleton_mem_nhds 0),
      hr.filter_mono nhdsWithin_le_nhds, hh.filter_mono nhdsWithin_le_nhds] with z hz h₀ h₁ h₂
    refine ⟨hz,?_,h₂⟩
    rintro (he | he)
    · exact h₀ ⟨he,hz⟩
    exact h₁ he
  obtain ⟨z,hz,h',h₂⟩ := hs.exists
  have he := sub_eq_zero.mp (h z h')
  exact h₂ (by rw [D.pole_eq D.L.lattice.zero_mem hz, sub_zero, he, sub_self])

/-- Translating the source by one period must return the target to
itself within at most as many repetitions as the degree in the target. -/
theorem period_multiple_of_relation (D E : Curve) {β v : ℂ} {P : Bivar} {L : ℕ}
    (hβ : β ≠ 0) (hP : P ≠ 0) (hL : P.natDegree ≤ L)
    (h : ∀ᶠ z in cocountable, value P (E.xFn (v+β*z)) (D.xFn z) = 0)
    (a : ℂ) (ha : a ∈ D.L.lattice) :
    ∃ n : ℕ, 0 < n ∧ n ≤ L ∧ (n:ℂ)*(β*a) ∈ E.L.lattice := by
  by_contra! hn
  let T (i : Fin (L+1)) (z : ℂ) := v+β*(z+(i.val:ℂ)*a)
  have hi (i : Fin (L+1)) : Injective (T i) :=
    fun _ _ he => add_right_cancel (mul_left_cancel₀ hβ (add_left_cancel he))
  have hr (i : Fin (L+1)) : ∀ᶠ z in cocountable, value P (E.xFn (T i z)) (D.xFn z) = 0 := by
    have ha' : (i.val:ℂ)*a ∈ D.L.lattice := by
      simpa only [nsmul_eq_mul] using D.L.lattice.nsmul_mem ha i.val
    filter_upwards [pull h (f := fun z => z+(i.val:ℂ)*a) (fun _ _ he => add_right_cancel he)] with z hz
    simpa only [T, D.x_add _ ha'] using hz
  have he (i j : Fin (L+1)) : ∀ᶠ z in cocountable, i < j → E.xFn (T i z) ≠ E.xFn (T j z) := by
    by_cases hij : i < j
    swap
    · exact Eventually.of_forall fun _ h' => (hij h').elim
    have hd := hn (j.val-i.val) (by omega) (by omega)
    filter_upwards [pull (E.generic_translate hd) (hi i)] with z hz _
    rw [show T j z = T i z + ((j.val-i.val:ℕ):ℂ)*(β*a) by
      unfold T; rw [Nat.cast_sub (show i.val ≤ j.val by omega)]; ring]
    exact hz
  obtain ⟨z,hz,hr',he'⟩ := ((D.generic_eval (leadingCoeff_ne_zero.mpr hP)).and
    ((eventually_all.mpr hr).and (eventually_all.mpr fun i => eventually_all.mpr (he i)))).exists
  have hg : Injective (fun i => E.xFn (T i z)) := by
    intro i j hh
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (he' i j hlt hh).elim
    · exact heq
    exact (he' j i hgt hh.symm).elim
  let p := P.map (evalRingHom (D.xFn z))
  have hzero : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hg
    · intro i
      rw [show p = P.map (evalRingHom (D.xFn z)) from rfl, ← eval₂_eq_eval_map]
      exact hr' i
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (natDegree_map_le.trans hL)
  apply hz
  change (evalRingHom (D.xFn z)) (P.coeff P.natDegree) = 0
  rw [← coeff_map, show P.map _ = 0 from hzero, coeff_zero]

private theorem swap_value (P : Bivar) (x y : ℂ) : value (Bivariate.swap P) x y = value P y x := by
  unfold value
  rw [eval₂_evalRingHom, eval₂_evalRingHom, ← coe_aevalAeval_eq_evalEval, ← coe_aevalAeval_eq_evalEval]
  exact Bivariate.aevalAeval_swap y x P

/-- A relation of bidegree at most `(L,L)` gives a Hecke correspondence
of positive determinant at most `L^4`, with no bound on the speed. -/
theorem correspondence_of_relation (D E : Curve) {β v : ℂ} {P : Bivar} {L : ℕ}
    (hβ : β ≠ 0) (hP : P ≠ 0) (hL : P.natDegree ≤ L) (hL' : (Bivariate.swap P).natDegree ≤ L)
    (h : ∀ᶠ z in cocountable, value P (E.xFn (v+β*z)) (D.xFn z) = 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L^4 ∧
      Legendre.CM.Correspondence N (Legendre.Delta.J D.tau + 768) (Legendre.Delta.J E.tau + 768) := by
  refine correspondence_of_translations D E hβ (period_multiple_of_relation D E hβ hP hL h) ?_
  refine period_multiple_of_relation E D (v := -(β⁻¹*v)) (inv_ne_zero hβ)
    (by simpa using hP) hL' ?_
  have hi : Injective (fun z : ℂ => -(β⁻¹*v)+β⁻¹*z) :=
    fun _ _ he => mul_left_cancel₀ (inv_ne_zero hβ) (add_left_cancel he)
  filter_upwards [pull h hi] with z hz
  rw [swap_value]
  rw [show v+β*(-(β⁻¹*v)+β⁻¹*z) = z by field_simp; ring] at hz
  exact hz

end
end ZilberPink.Schneider.Curve

/-!
## Specializing a polynomial identity on a plane

Freeze one coordinate while keeping the other speed nonzero.
Periodicity allows the frozen coordinate to avoid the excluded value.
-/

namespace ZilberPink.Schneider.Curve

open Legendre.AtInfinity Set Filter Polynomial
noncomputable section

variable {L : ℕ}
local notation "I" => Fin (L+1)

def planeValue (c : I → I → I → ℤ) (x y z : ℂ) :=
  ∑ i, ∑ j, ∑ k, (c i j k:ℂ) * x^i.val * y^j.val * z^k.val

private def slice (c : I → I → I → ℤ) (x : ℂ) : Bivar :=
  ofFn (L+1) fun k => ofFn (L+1) fun j => (ofFn (L+1) fun i => (c i j k:ℂ)).eval x

private theorem slice_degree (c : I → I → I → ℤ) (x : ℂ) :
    (slice c x).natDegree ≤ L ∧ (Bivariate.swap (slice c x)).natDegree ≤ L := by
  refine ⟨Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _),
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_⟩
  ext j
  rw [swapped_coeff,coeff_zero,slice]
  by_cases hj : j < L+1
  · rw [ofFn_coeff_eq_val_of_lt _ hj,ofFn_coeff_eq_zero_of_ge _ (by omega : L+1 ≤ i)]
  rw [ofFn_coeff_eq_zero_of_ge _ (by omega : L+1 ≤ j),coeff_zero]

private theorem slice_value (c : I → I → I → ℤ) (x y z : ℂ) :
    value (slice c x) z y = planeValue c x y z := by
  unfold value slice
  rw [ofFn_eq_sum_monomial,eval₂_finsetSum]
  simp only [eval₂_monomial]
  change (∑ k : I, (ofFn (L+1) fun j => (ofFn (L+1) fun i => (c i j k:ℂ)).eval x).eval y * z^k.val) = _
  simp only [ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial,Finset.sum_mul]
  let f := fun i j k : I => (c i j k:ℂ) * x^i.val * y^j.val * z^k.val
  calc
    _ = ∑ k : I, ∑ i : I, ∑ j : I, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : I, ∑ k : I, ∑ j : I, f i j k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem exists_slice (D : Curve) {c : I → I → I → ℤ} (hc : c ≠ 0) (a : ℂ) :
    ∃ p ∉ D.L.lattice, p ≠ a ∧ slice c (D.xFn p) ≠ 0 := by
  have hx : ∃ x : ℂ, slice c x ≠ 0 := by
    by_contra! h
    apply hc
    funext i j k
    have hp : (ofFn (L+1) fun t => (c t j k:ℂ)) = 0 := by
      apply Polynomial.funext
      intro x
      have he := congrArg (fun P : Bivar => (P.coeff k.val).coeff j.val) (h x)
      simpa only [slice,ofFn_coeff_eq_val_of_lt _ k.isLt,ofFn_coeff_eq_val_of_lt _ j.isLt,coeff_zero,eval_zero] using he
    have hh := congrArg (fun P : Polynomial ℂ => P.coeff i.val) hp
    simpa [ofFn_coeff_eq_val_of_lt _ i.isLt] using hh
  obtain ⟨x,hx⟩ := hx
  obtain ⟨p,hp,rfl⟩ := D.surjective x
  by_cases h : p = a
  · have ho : (1:ℂ) ∈ D.L.lattice := by simpa only [D.first] using D.L.ω₁_mem_lattice
    refine ⟨p+1,fun hh => hp (by simpa using D.L.lattice.sub_mem hh ho),by simp [h],?_⟩
    rwa [D.x_add p ho]
  exact ⟨p,hp,h,hx⟩

variable (D E : Curve) {α β v a : ℂ} {c : Fin (L+1) → Fin (L+1) → Fin (L+1) → ℤ}

private theorem slice_of_speed (hβ : β ≠ 0) (hc : c ≠ 0)
    (h : ∀ p q : ℂ, p ≠ a → q ≠ a → p ∉ D.L.lattice → q ∉ D.L.lattice →
      v + α*p + β*q ∉ E.L.lattice → planeValue c (D.xFn p) (D.xFn q) (E.xFn (v + α*p + β*q)) = 0) :
    ∃ (w : ℂ) (P : Bivar), P ≠ 0 ∧ P.natDegree ≤ L ∧ (Bivariate.swap P).natDegree ≤ L ∧
      ∀ᶠ z in cocountable, value P (E.xFn (w + β*z)) (D.xFn z) = 0 := by
  obtain ⟨p,hp,ha,hP⟩ := exists_slice D hc a
  obtain ⟨hk,hl⟩ := slice_degree c (D.xFn p)
  refine ⟨v + α*p,_,hP,hk,hl,?_⟩
  have hi : Function.Injective (fun z : ℂ => v + α*p + β*z) :=
    fun _ _ he => mul_left_cancel₀ hβ (add_left_cancel he)
  have hv {S : Set ℂ} (hS : S.Countable) : ∀ᶠ z in cocountable, z ∉ S :=
    mem_cocountable.mpr (by simpa only [compl_compl] using hS : Sᶜᶜ.Countable)
  filter_upwards [hv (countable_singleton a), hv (countable_lattice D.L),
    hv ((countable_lattice E.L).preimage hi)] with z hn hz he
  rw [slice_value]
  exact h p z ha hn hp hz he

/-- Restricting to a line preserves a nonzero relation and both degree bounds. -/
theorem relation_of_plane (hs : α ≠ 0 ∨ β ≠ 0) (hc : c ≠ 0)
    (h : ∀ p q : ℂ, p ≠ a → p ∉ D.L.lattice → q ∉ D.L.lattice → v + α*p + β*q ∉ E.L.lattice →
      planeValue c (D.xFn p) (D.xFn q) (E.xFn (v + α*p + β*q)) = 0) :
    ∃ (t w : ℂ) (P : Bivar), t ≠ 0 ∧ P ≠ 0 ∧ P.natDegree ≤ L ∧ (Bivariate.swap P).natDegree ≤ L ∧
      ∀ᶠ z in cocountable, value P (E.xFn (w + t*z)) (D.xFn z) = 0 := by
  rcases hs with hα | hβ
  · let b := fun i j : I => c j i
    have hb : b ≠ 0 := by
      intro he
      apply hc
      funext i j
      exact congrFun (congrFun he j) i
    have he (x y z : ℂ) : planeValue b x y z = planeValue c y x z := by
      rw [planeValue,planeValue,Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      unfold b
      ring
    obtain ⟨w,P,hP⟩ := slice_of_speed D E (v:=v) (α:=β) (a:=a) hα hb (by
      intro p q _ hq hp' hq' hu
      rw [add_right_comm v] at hu
      rw [he,add_right_comm v]
      exact h q p hq hq' hp' hu)
    exact ⟨α,w,P,hα,hP⟩
  obtain ⟨w,P,hP⟩ := slice_of_speed D E (v:=v) (α:=α) (a:=a) hβ hc (fun p q hp _ => h p q hp)
  exact ⟨β,w,P,hβ,hP⟩

end
end ZilberPink.Schneider.Curve

/-!
## From an auxiliary identity to a small elliptic isogeny

An integer polynomial of three variables is sampled on every line
of a plane through two regular centers. To use the degree bound,
all Taylor coefficients must vanish at every slope.
-/

namespace ZilberPink.Schneider.Curve

open Function Set Filter Legendre Legendre.CM
open scoped Topology
noncomputable section

variable {L : ℕ} (D E : Curve)

/-- Coefficients of a trivariate integer polynomial of degree at most
`L` in each variable. -/
abbrev Table (L : ℕ) := Fin (L+1) → Fin (L+1) → Fin (L+1) → ℤ

/-- Restriction to the line of slope `s` in the plane. -/
def ray (c : Table L) (u v α β s t : ℂ) : ℂ :=
  planeValue c (D.xFn (u+t)) (D.xFn (u+s*t)) (E.xFn (v+(α+β*s)*t))

/-- Translation by an integer preserves the ray value if the slope
moves with the point. The translating vector is `(1, D.tau, 1)`. -/
theorem ray_translate (c : Table L) (u v α β s t : ℂ)
    (hp : α + β*D.tau = 1) (n : ℕ) (ht : t ≠ (n:ℂ)) :
    D.ray E c u v α β s t =
      D.ray E c u v α β (s + n*(s-D.tau)/(t-n)) (t-n) := by
  let q := s + n*(s-D.tau)/(t-n)
  have hq : q*(t-n) = s*t - n*D.tau := by
    unfold q
    rw [add_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr ht)]
    ring
  have h (F : Curve) : (n:ℂ) ∈ F.L.lattice := by
    simpa [nsmul_eq_mul, F.first] using F.L.lattice.nsmul_mem F.L.ω₁_mem_lattice n
  have h' : (n:ℂ)*D.tau ∈ D.L.lattice := by
    simpa only [nsmul_eq_mul, tau] using D.L.lattice.nsmul_mem D.L.ω₂_mem_lattice n
  have e₁ : u+t = u+(t-n)+n := by ring
  have e₂ : u+s*t = u+q*(t-n)+n*D.tau := by rw [hq]; ring
  have e₃ : v+(α+β*s)*t = v+(α+β*q)*(t-n)+n := by
    linear_combination (n:ℂ)*hp - β*hq
  unfold ray
  rw [e₁, e₂, e₃, D.x_add _ (h D), D.x_add _ h', E.x_add _ (h E)]

private theorem countable_poles (F : Curve) {u : ℂ} (hu : u ∉ F.L.lattice) (s : ℂ) :
    {t : ℂ | u+s*t ∈ F.L.lattice}.Countable := by
  by_cases hs : s = 0
  · simp [hs, hu]
  exact (countable_lattice F.L).preimage
    (f := fun t => u+s*t) (fun _ _ h => mul_left_cancel₀ hs (add_left_cancel h))

variable {c : Table L} {u v α β s t : ℂ}

/-- Analytic continuation includes the slopes at which a component is constant. -/
theorem ray_eq_zero (hu : u ∉ D.L.lattice) (hv : v ∉ E.L.lattice)
    (hz : ∀ k, iteratedDeriv k (D.ray E c u v α β s) 0 = 0)
    (h₁ : u+t ∉ D.L.lattice) (h₂ : u+s*t ∉ D.L.lattice) (h₃ : v+(α+β*s)*t ∉ E.L.lattice) :
    D.ray E c u v α β s t = 0 := by
  let S := {t : ℂ | u+t ∈ D.L.lattice} ∪
    ({t : ℂ | u+s*t ∈ D.L.lattice} ∪ {t : ℂ | v+(α+β*s)*t ∈ E.L.lattice})
  have hc : S.Countable := by
    simpa only [S,one_mul] using
      (countable_poles D hu 1).union ((countable_poles D hu s).union (countable_poles E hv (α+β*s)))
  have h0 : (0:ℂ) ∈ Sᶜ := by simp [S,hu,hv]
  have ht : t ∈ Sᶜ := by simp [S,h₁,h₂,h₃]
  have hf : AnalyticOnNhd ℂ (D.ray E c u v α β s) Sᶜ := by
    intro z h
    have hx : AnalyticAt ℂ (fun x => D.xFn (u+x)) z :=
      (D.x_analytic (fun he => h (.inl he))).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
    have hy := D.line_analytic (u := u) (β := s) (z := z) (fun he => h (.inr (.inl he)))
    have hw := E.line_analytic (u := v) (β := α+β*s) (z := z) (fun he => h (.inr (.inr he)))
    unfold ray planeValue
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      Finset.analyticAt_fun_sum _ fun k _ => (((analyticAt_const.mul (hx.pow _)).mul (hy.pow _)).mul (hw.pow _))
  exact hf.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const)
    (hc.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected h0
    (Fuchsian.FilteredLine.DifferentialTests.germ_zero (hf _ h0) hz) ht

theorem correspondence_of_jets (hu : u ∉ D.L.lattice) (hv : v ∉ E.L.lattice)
    (hs : α ≠ 0 ∨ β ≠ 0) (hc : c ≠ 0)
    (hj : ∀ s k, iteratedDeriv k (D.ray E c u v α β s) 0 = 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L^4 ∧ Correspondence N (Delta.J D.tau + 768) (Delta.J E.tau + 768) := by
  let w := v - (α+β)*u
  have h (p q : ℂ) (hne : p ≠ u) (hp : p ∉ D.L.lattice) (hq : q ∉ D.L.lattice)
      (he : w + α*p + β*q ∉ E.L.lattice) :
      planeValue c (D.xFn p) (D.xFn q) (E.xFn (w + α*p + β*q)) = 0 := by
    let t := p - u
    let s := (q-u)/t
    have ht : s*t = q-u := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    have h₁ : u+t = p := by unfold t; ring
    have h₂ : u+s*t = q := by rw [ht]; ring
    have h₃ : v+(α+β*s)*t = w+α*p+β*q := by
      rw [add_mul, mul_assoc, ht]
      unfold t w
      ring
    have hz := ray_eq_zero D E (t := t) hu hv (hj s) (by rwa [h₁]) (by rwa [h₂]) (by rwa [h₃])
    rwa [ray,h₁,h₂,h₃] at hz
  obtain ⟨r,b,P,hr,hP,hd,hd',he⟩ := relation_of_plane D E hs hc h
  exact correspondence_of_relation D E hr hP hd hd' he

end
end ZilberPink.Schneider.Curve

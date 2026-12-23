import ZilberPink.HiggsScalarEndGauge
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import ZilberPink.FirstMonodromyTransfer
import ZilberPink.GaugeLineMeromorphic

/-!
# Logarithmic frames under perturbation of a meromorphic connection
-/

/-!
## Lower bounds for orders of meromorphic vector germs

The Euler derivative preserves a lower bound. An analytic
representative at order zero has a well-defined value at zero.
-/

namespace ZilberPink.Fuchsian
open Filter Set Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "l" => 𝓝[≠] (0:ℂ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A zero of order at least k. Negative k allows a pole. -/
def OrderAtLeast (f : ℂ → E) (k : ℤ) : Prop :=
  ∃ g, AnalyticAt ℂ g 0 ∧ ∀ᶠ t in l, f t = t^k • g t

namespace OrderAtLeast
variable {f g : ℂ → E} {k m : ℤ}

omit [CompleteSpace E] in
theorem congr (h : OrderAtLeast f k) (he : f =ᶠ[l] g) : OrderAtLeast g k :=
  ⟨h.choose, h.choose_spec.1, he.symm.trans h.choose_spec.2⟩

omit [CompleteSpace E] in
theorem of_analytic (h : AnalyticAt ℂ f 0) : OrderAtLeast f 0 :=
  ⟨f, h, by simp⟩

omit [CompleteSpace E] in
theorem of_mero (h : MeromorphicAt f 0) : ∃ m : ℕ, OrderAtLeast f (-(m:ℤ)) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, _, hn, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [zpow_neg, smul_smul, (show t ≠ 0 from ht)]

omit [CompleteSpace E] in
theorem mono (h : OrderAtLeast f k) (hm : m ≤ k) : OrderAtLeast f m := by
  obtain ⟨g, ha, he⟩ := h
  let n := (k-m).toNat
  have hn : k = m + (n:ℤ) := by unfold n; omega
  refine ⟨fun t => t^n • g t, (analyticAt_id.pow n).fun_smul ha, ?_⟩
  filter_upwards [self_mem_nhdsWithin, he] with t ht he
  rw [he, hn, zpow_add₀ ht, zpow_natCast, mul_smul]

omit [CompleteSpace E] in
theorem mero (h : OrderAtLeast f k) : MeromorphicAt f 0 := by
  obtain ⟨g, hg, he⟩ := h
  exact (((MeromorphicAt.id 0).zpow k).smul hg.meromorphicAt).congr (he.mono fun _ h => h.symm)

omit [CompleteSpace E] in
theorem add (h : OrderAtLeast f k) (h' : OrderAtLeast g k) :
    OrderAtLeast (fun t => f t + g t) k := by
  obtain ⟨F, ha, he⟩ := h
  obtain ⟨G, hb, hf⟩ := h'
  refine ⟨_, ha.add hb, ?_⟩
  filter_upwards [he, hf] with t hu hv
  simp [hu, hv, smul_add]

omit [CompleteSpace E] in
theorem neg (h : OrderAtLeast f k) : OrderAtLeast (fun t => -f t) k := by
  obtain ⟨F, ha, he⟩ := h
  exact ⟨_, ha.neg, he.mono fun t ht => by simp [ht]⟩

omit [CompleteSpace E] in
theorem smul {a : ℂ → ℂ} (ha : OrderAtLeast a k) (h : OrderAtLeast f m) :
    OrderAtLeast (fun t => a t • f t) (k+m) := by
  obtain ⟨A, hA, h₁⟩ := ha
  obtain ⟨F, hF, h₂⟩ := h
  refine ⟨_, hA.fun_smul hF, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h₁, h₂] with t ht hu hv
  rw [hu, hv, zpow_add₀ ht, smul_eq_mul, smul_smul, smul_smul, mul_right_comm]

theorem near {P : ℂ → Prop} (h : ∀ᶠ t in l, P t) : ∀ᶠ t in l, ∀ᶠ s in 𝓝 t, P s := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_nhdsWithin_iff.mp h).eventually_nhds.filter_mono nhdsWithin_le_nhds] with t ht he
  filter_upwards [he, eventually_ne_nhds ht] with s hs hn
  exact hs hn

theorem euler (h : OrderAtLeast f k) : OrderAtLeast (fun t => t • deriv f t) k := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨fun t => t • deriv g t + (k:ℂ) • g t,
    (analyticAt_id.fun_smul hg.deriv).add (analyticAt_const.fun_smul hg), ?_⟩
  filter_upwards [self_mem_nhdsWithin, near he, hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
    with t ht he hd
  have h₁ := (hasDerivAt_zpow k t (.inl ht)).fun_smul hd.differentiableAt.hasDerivAt
  have h₂ : f =ᶠ[𝓝 t] (fun s => s^k • g s) := he
  rw [h₂.deriv_eq, h₁.deriv, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have hk : t * t^(k-1) = t^k := by rw [zpow_sub₀ ht, zpow_one, mul_div_cancel₀ _ ht]
  rw [mul_comm t (t^k), mul_left_comm t (k:ℂ), hk, mul_comm (k:ℂ)]

theorem of_bounded (hd : ∀ᶠ t in l, DifferentiableAt ℂ f t) {C : ℝ}
    (hb : ∀ᶠ t in l, ‖f t‖ ≤ C) : OrderAtLeast f 0 := by
  let W := {z : ℂ | z ≠ 0 → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ C}
  have hw : W ∈ 𝓝 0 := eventually_nhdsWithin_iff.mp (hd.and hb)
  have ha : DifferentiableOn ℂ f (W \ {0}) := fun z hz => (hz.1 hz.2).1.differentiableWithinAt
  have hc : BddAbove ((norm ∘ f) '' (W \ {0})) := ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact (hz.1 hz.2).2⟩
  apply (of_analytic ((Complex.differentiableOn_update_limUnder_of_bddAbove hw ha hc).analyticAt hw)).congr
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact Function.update_of_ne hz _ _

omit [CompleteSpace E] in
theorem bounded (h : OrderAtLeast f 0) : ∃ C : ℝ, ∀ᶠ t in l, ‖f t‖ ≤ C := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨‖g 0‖ + 1, ?_⟩
  filter_upwards [he, (hg.continuousAt.norm.eventually_lt_const (lt_add_one _)).filter_mono
    nhdsWithin_le_nhds] with t ht hu
  simpa only [ht, zpow_zero, one_smul] using hu.le

variable {r : ℕ} {F G : ℂ → Mat r}

theorem mul (h : OrderAtLeast F k) (h' : OrderAtLeast G m) :
    OrderAtLeast (fun t => F t * G t) (k+m) := by
  obtain ⟨A, hA, h₁⟩ := h
  obtain ⟨B, hB, h₂⟩ := h'
  refine ⟨_, hA.fun_mul hB, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h₁, h₂] with t ht hu hv
  rw [hu, hv, zpow_add₀ ht, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem entries (h : ∀ i j, OrderAtLeast (fun t => F t i j) k) : OrderAtLeast F k := by
  choose g ha he using h
  refine ⟨fun t i j => g i j t, PlaneVariation.analytic_entries ha, ?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with t ht
  exact Matrix.ext (ht · ·)

theorem entry (h : OrderAtLeast F k) (i j) : OrderAtLeast (fun t => F t i j) k :=
  ⟨_, LogDegree.analytic_entry h.choose_spec.1 i j,
    h.choose_spec.2.mono fun _ ht => congrArg (fun M : Mat r => M i j) ht⟩

omit [CompleteSpace E] in
theorem sum {I : Type*} (s : Finset I) (f : I → ℂ → E) (h : ∀ i ∈ s, OrderAtLeast (f i) k) :
    OrderAtLeast (fun t => ∑ i ∈ s, f i t) k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, analyticAt_const, by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

omit [CompleteSpace E] in
theorem clear {n : ℕ} (h : OrderAtLeast f (-(n:ℤ))) :
    ∃ g, AnalyticAt ℂ g 0 ∧ ∀ᶠ t in l, g t = t^n • f t := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨g, hg, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with t he ht
  rw [he, zpow_neg, zpow_natCast, smul_smul, mul_inv_cancel₀ (pow_ne_zero n ht), one_smul]

end OrderAtLeast
end
end ZilberPink.Fuchsian

/-!
## A basis of meromorphic columns at a puncture

After clearing a common pole, select a nonzero determinant of
least order. Divisibility of all the other determinants gives
analytic coordinates for every column by Cramer's rule.
-/

namespace ZilberPink.Coordinates.Descent
open Matrix Filter
open scoped Topology
noncomputable section

private theorem least_order {I : Type*} (D : I → ℂ → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (D i) 0) (h : ∃ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), D i z ≠ 0) :
    ∃ i, (∀ᶠ z in 𝓝[≠] (0 : ℂ), D i z ≠ 0) ∧
      ∀ j, ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), f z * D i z = D j z := by
  classical
  have hex : ∃ n : ℕ, ∃ i, analyticOrderAt (D i) 0 = n := by
    obtain ⟨i, hi⟩ := h
    have ht : analyticOrderAt (D i) 0 ≠ ⊤ := by
      intro he
      obtain ⟨_, hn, hz⟩ := (hi.and ((analyticOrderAt_eq_top.mp he).filter_mono nhdsWithin_le_nhds)).exists
      exact hn hz
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
    exact ⟨n, i, hn.symm⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  obtain ⟨u, hu, hu₀, he⟩ := (ha i).analyticOrderAt_eq_natCast.mp hi
  have hn := hu.continuousAt.eventually_ne hu₀
  refine ⟨i, ?_, fun j => ?_⟩
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds, hn.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hu ht
    rw [hz, sub_zero, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ ht) hu
  have hj : ↑(Nat.find hex) ≤ analyticOrderAt (D j) 0 := by
    by_cases ht : analyticOrderAt (D j) 0 = ⊤
    · rw [ht]; exact le_top
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
    rw [←hn, ENat.coe_le_coe]
    exact Nat.find_min' hex ⟨j, hn.symm⟩
  obtain ⟨v, hv, hv'⟩ := (natCast_le_analyticOrderAt (ha j)).mp hj
  refine ⟨fun z => v z / u z, hv.div hu hu₀, ?_⟩
  filter_upwards [he, hv', hn] with z h₁ h₂ h₃
  rw [h₁, h₂, smul_eq_mul, smul_eq_mul, mul_left_comm, div_mul_cancel₀ _ h₃]

variable {r m : ℕ}

def selectedColumns (w : ℕ → ℂ → Mat r) (j : Fin r → ℕ × Fin r) (t : ℂ) : Mat r :=
  fun a b => w (j b).1 t a (j b).2

private theorem replace_det {f : ℕ → ℂ → Mat r} {j : Fin r → ℕ × Fin r}
    {t : ℂ} {k : ℕ} {X : Mat r} (h : selectedColumns f j t * X = f k t) (i q : Fin r) :
    (selectedColumns f (Function.update j i (k, q)) t).det = X i q * (selectedColumns f j t).det := by
  let B := selectedColumns f j t
  have he : selectedColumns f (Function.update j i (k, q)) t =
      B.updateCol i (B.mulVec (fun l => X l q)) := by
    ext a b
    rw [updateCol_apply]
    by_cases hh : b = i
    · subst b
      simp only [selectedColumns, Function.update_self, ↓reduceIte]
      exact (congrFun (congrFun h a) q).symm
    simp [B, selectedColumns, hh]
  rw [he, PlaneBundle.Atlas.RegularMatrix.update_mulVec]

/-- The chosen basis works for every member as a germ. The punctured
neighborhood of agreement may depend on the member. -/
theorem exists_minimal_frame {w : ℕ → ℂ → Mat r} (h₀ : ∀ᶠ t in 𝓝[≠] (0 : ℂ), w 0 t = 1)
    (h : ∀ k, ∃ f : ℂ → Mat r, (∀ i q, AnalyticAt ℂ (fun t => f t i q) 0) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = t^m • w k t) :
    ∃ j, let L := selectedColumns w j
      (∀ i q, MeromorphicAt (fun t => L t i q) 0) ∧ (∀ᶠ t in 𝓝[≠] (0 : ℂ), (L t).det ≠ 0) ∧
      ∀ k, ∃ f : ℂ → Mat r, (∀ i q, AnalyticAt ℂ (fun t => f t i q) 0) ∧
        ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = (L t)⁻¹ * w k t := by
  choose f hf he using h
  let D := fun j t => (selectedColumns f j t).det
  have ha (j) : AnalyticAt ℂ (D j) 0 := by
    simp_rw [D, Matrix.det_apply']
    exact Finset.analyticAt_fun_sum _ (fun σ _ => analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun i _ => hf (j i).1 (σ i) (j i).2))
  have hd : ∃ j, ∀ᶠ t in 𝓝[≠] (0 : ℂ), D j t ≠ 0 := by
    refine ⟨fun i => (0, i), ?_⟩
    filter_upwards [h₀, he 0, self_mem_nhdsWithin] with t ht hft ht₀
    change (f 0 t).det ≠ 0
    rw [hft, ht, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (pow_ne_zero _ ht₀)
  obtain ⟨j, hj, hD⟩ := least_order D ha hd
  let L := selectedColumns w j
  have hl : ∀ᶠ t in 𝓝[≠] (0 : ℂ), selectedColumns f j t = t^m • L t := by
    filter_upwards [eventually_all.mpr (fun i => he (j i).1)] with t ht
    exact Matrix.ext fun a b => congrFun (congrFun (ht b) a) (j b).2
  have hdet : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (L t).det ≠ 0 := by
    filter_upwards [hl, hj] with t ht hn
    change (selectedColumns f j t).det ≠ 0 at hn
    rw [ht, det_smul] at hn
    exact (mul_ne_zero_iff.mp hn).2
  refine ⟨j, ?_, hdet, fun k => ?_⟩
  · intro i q
    apply ((hf (j q).1 i (j q).2).meromorphicAt.div ((MeromorphicAt.id 0).pow m)).congr
    filter_upwards [hl, self_mem_nhdsWithin] with t ht hn
    apply (div_eq_iff (pow_ne_zero _ hn)).mpr
    exact (congrFun (congrFun ht i) q).trans (mul_comm _ _)
  choose g hg hp using fun i q => hD (Function.update j i (k, q))
  refine ⟨fun t i q => g i q t, hg, ?_⟩
  have hh := eventually_all.mpr fun i => eventually_all.mpr (hp i)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds, he k, hl, hdet, hj] with t hgt hk ht hn hdt
  have hb : selectedColumns f j t * ((L t)⁻¹ * w k t) = f k t := by
    rw [ht, smul_mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn), hk]
  ext i q
  exact mul_right_cancel₀ hdt ((hgt i q).trans (replace_det hb i q))

end
end ZilberPink.Coordinates.Descent

/-!
## Generators for a residue action

If the iterates of the residue generate all columns, powers up to
the rank suffice by Cayley–Hamilton.
-/

namespace ZilberPink.Coordinates.Descent
open Matrix Polynomial
noncomputable section

variable {r : ℕ} {A : Mat r} {b : ℕ → Mat r} {j : Fin r → ℕ × Fin r}

theorem residue_generators (h : ∀ k, b (k+1) = A * b k)
    (hj : (fun x y => b (j y).1 x (j y).2) = (1 : Mat r)) :
    ∃ c : Fin (r+1) → Mat r, (∑ i, b i.val * c i) = 1 := by
  have hb (k : ℕ) : b k = A^k * b 0 := by
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => rw [h, ih, pow_succ', mul_assoc]
  let p := fun k : ℕ => X^k %ₘ A.charpoly
  have he (k : ℕ) : b k = ∑ i : Fin (r+1), (p k).coeff i.val • b i.val := by
    have hd : (p k).natDegree < r+1 := by
      have ht := natDegree_modByMonic_le (X^k) A.charpoly_monic
      rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at ht
      exact Nat.lt_succ_of_le ht
    rw [hb, A.pow_eq_aeval_mod_charpoly k, aeval_eq_sum_range' hd, ←Fin.sum_univ_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc, ←hb]
  let c (i : Fin (r+1)) : Mat r := fun x y =>
    (p (j y).1).coeff i.val * (Pi.single (j y).2 1 : Vec r) x
  refine ⟨c, Matrix.ext fun x y => ?_⟩
  rw [←congrFun (congrFun hj x) y, he, Matrix.sum_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (b i.val).mulVec ((p (j y).1).coeff i.val • Pi.single (j y).2 1) x = _
  rw [mulVec_smul, mulVec_single_one]
  rfl

end
end ZilberPink.Coordinates.Descent

/-!
## Iterating the Euler covariant derivative

In a logarithmic frame all iterates of each initial column
have a common pole bound. Among the columns of all iterates
choose a frame of minimal determinant order.
-/

namespace ZilberPink.Fuchsian.Saturation
open Filter Set Matrix Coordinates Coordinates.Descent
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "l" => 𝓝[≠] (0:ℂ)
variable {r : ℕ} {A F G : ℂ → Mat r}

def act (A F : ℂ → Mat r) (t : ℂ) := t • (deriv F t - A t * F t)

def columns (A : ℂ → Mat r) : ℕ → ℂ → Mat r
  | 0 => fun _ => 1
  | k+1 => act A (columns A k)

theorem order_act {k m : ℤ} (hk : k ≤ 0)
    (h : OrderAtLeast (fun t => t • A t) k) (hf : OrderAtLeast F m) :
    OrderAtLeast (act A F) (k+m) := by
  apply ((hf.euler.mono (show k+m ≤ m by omega)).add (h.mul hf).neg).congr
  exact .of_forall fun t => by
    simp [act, sub_eq_add_neg]
    rfl

theorem order_columns {m : ℕ} (h : OrderAtLeast (fun t => t • A t) (-(m:ℤ))) (k : ℕ) :
    OrderAtLeast (columns A k) (-((k*m:ℕ):ℤ)) := by
  induction k with
  | zero => simpa [columns] using OrderAtLeast.of_analytic (f := fun _ => (1 : Mat r)) analyticAt_const
  | succ k ih =>
    rw [columns, Nat.succ_mul, Nat.cast_add, neg_add_rev]
    exact order_act (by omega) h ih

theorem act_mul (ha : MeromorphicAt F 0) (hb : MeromorphicAt G 0) :
    act A (fun t => F t * G t) =ᶠ[l]
      fun t => act A F t * G t + F t * (t • deriv G t) := by
  filter_upwards [ha.eventually_analyticAt, hb.eventually_analyticAt] with t ht hu
  unfold act
  have he : deriv (fun t => F t * G t) t = deriv F t * G t + F t * deriv G t :=
    (ht.differentiableAt.hasDerivAt.fun_mul hu.differentiableAt.hasDerivAt).deriv
  rw [he]
  simp only [smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, sub_mul, mul_assoc]
  abel

theorem act_congr (h : F =ᶠ[l] G) : act A F =ᶠ[l] act A G := by
  filter_upwards [OrderAtLeast.near h] with t ht
  change F =ᶠ[𝓝 t] G at ht
  have he : deriv F t = deriv G t := ht.deriv_eq
  rw [act, act, he, ht.self_of_nhds]

private theorem uniform_columns (ha : MeromorphicAt A 0) (h : LogFrameAt A 0) :
    ∃ N : ℕ, ∀ k, OrderAtLeast (columns A k) (-(N:ℤ)) := by
  obtain ⟨C, T, K, hc, hc', he⟩ := h
  have ht : MeromorphicAt T 0 := by
    refine (meromorphic_product (hc.deriv.add (meromorphic_product hc ha)) hc').congr ?_
    filter_upwards [he] with t ht
    change (deriv C t + C t * A t) * (C t)⁻¹ = T t
    have hd : deriv C t = T t * C t - C t * A t := ht.2.1.deriv
    rw [hd, sub_add_cancel, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.1), mul_one]
  have hb : OrderAtLeast (fun t => t • T t) 0 := by
    apply OrderAtLeast.of_bounded (C := K)
      (((MeromorphicAt.id 0).smul ht).eventually_analyticAt.mono fun _ h => h.differentiableAt)
    filter_upwards [he] with t h
    change ‖t • T t‖ ≤ K
    simpa only [norm_smul, sub_zero] using h.2.2
  obtain ⟨b, hb'⟩ := OrderAtLeast.of_mero ((MeromorphicAt.id 0).smul ha)
  obtain ⟨m, hm⟩ := OrderAtLeast.of_mero hc
  obtain ⟨n, hn⟩ := OrderAtLeast.of_mero hc'
  have hu (k : ℕ) : OrderAtLeast (fun t => C t * columns A k t) (-(m:ℤ)) := by
    induction k with
    | zero => simpa [columns] using hm
    | succ k ih =>
      have hh := order_act le_rfl hb ih
      rw [zero_add] at hh
      apply hh.congr
      filter_upwards [act_mul (A := T) hc (order_columns hb' k).mero, he] with t hv hw
      have hd : deriv C t = T t * C t - C t * A t := hw.2.1.deriv
      rw [hv, columns, act, act, hd]
      simp only [smul_mul_assoc, mul_smul_comm, smul_sub, sub_mul, mul_sub, mul_assoc]
      abel
  refine ⟨m+n, fun k => ?_⟩
  rw [Nat.cast_add, neg_add_rev]
  apply (hn.mul (hu k)).congr
  filter_upwards [he] with t ht
  exact nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr ht.1)

structure Frame (A : ℂ → Mat r) where
  j : Fin r → ℕ × Fin r
  H : ℕ → ℂ → Mat r
  mero : MeromorphicAt (selectedColumns (columns A) j) 0
  unit : ∀ᶠ t in l, (selectedColumns (columns A) j t).det ≠ 0
  hol : ∀ k, AnalyticAt ℂ (H k) 0
  coord : ∀ k, H k =ᶠ[l] fun t => (selectedColumns (columns A) j t)⁻¹ * columns A k t

theorem exists_frame (ha : MeromorphicAt A 0) (h : LogFrameAt A 0) : Nonempty (Frame A) := by
  obtain ⟨N, hN⟩ := uniform_columns ha h
  have he (k : ℕ) : ∃ f : ℂ → Mat r, (∀ i j, AnalyticAt ℂ (fun t => f t i j) 0) ∧
      ∀ᶠ t in l, f t = t^N • columns A k t := by
    obtain ⟨f, hf, hg⟩ := (hN k).clear
    exact ⟨f, LogDegree.analytic_entry hf, hg⟩
  obtain ⟨j, hj, hu, ha⟩ := exists_minimal_frame (.of_forall fun _ => rfl) he
  choose H hh hv using ha
  exact ⟨⟨j, H, PlaneVariation.meromorphic_entries hj, hu, fun k => PlaneVariation.analytic_entries (hh k), hv⟩⟩

namespace Frame
variable (D : Frame A)
def L := selectedColumns (columns A) D.j
def residual : ℂ → Mat r := selectedColumns (fun k => D.H (k+1)) D.j

theorem analytic_residual : AnalyticAt ℂ D.residual 0 :=
  PlaneVariation.analytic_entries fun a b => LogDegree.analytic_entry (D.hol ((D.j b).1+1)) a (D.j b).2

theorem inv_order : OrderAtLeast (fun t => (D.L t)⁻¹) 0 := by
  apply (OrderAtLeast.of_analytic (D.hol 0)).congr
  simpa only [L, columns, mul_one] using D.coord 0

theorem eval (k : ℕ) : (fun t => D.L t * D.H k t) =ᶠ[l] columns A k := by
  filter_upwards [D.unit, D.coord k] with t ht he
  rw [L, he, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr ht)]

theorem act_frame (ha : MeromorphicAt A 0) :
    act A D.L =ᶠ[l] fun t => D.L t * D.residual t := by
  obtain ⟨m, hm⟩ := OrderAtLeast.of_mero ((MeromorphicAt.id 0).smul ha)
  have hb (b : Fin r) : ∀ᶠ t in l, ∀ a, act A D.L t a b = (D.L t * D.residual t) a b := by
    let k := (D.j b).1
    let i := (D.j b).2
    filter_upwards [D.mero.eventually_analyticAt, (order_columns hm k).mero.eventually_analyticAt,
      D.eval (k+1)] with t ht hk he a
    have hv : deriv D.L t a b = deriv (columns A k) t a i := by
      rw [←ArithmeticDerivation.deriv_entry (F := D.L) ht.differentiableAt,
        ←ArithmeticDerivation.deriv_entry hk.differentiableAt]
      rfl
    change t * (deriv D.L t a b - (A t * columns A k t) a i) =
      (D.L t * D.H (k+1) t) a i
    rw [hv, he]
    rfl
  filter_upwards [eventually_all.mpr hb] with t ht
  exact Matrix.ext fun i j => ht j i

end Frame
end
end ZilberPink.Fuchsian.Saturation

/-!
## A finite precision test for regular singularity

The saturation argument of Gérard and Levelt uses the residue
on a stable lattice. Here the columns of a minimal determinant
give its basis. The Cayley-Hamilton identity on the reduction
modulo the parameter bounds the poles of that basis by r*m.
-/

namespace ZilberPink.Fuchsian.Saturation
open Filter Set Matrix Coordinates Coordinates.Descent
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "l" => 𝓝[≠] (0:ℂ)
variable {r : ℕ} {A B F G : ℂ → Mat r}

private theorem eq_zero (hf : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ G 0) (he : F =ᶠ[l] G) :
    F 0 = G 0 :=
  tendsto_nhds_unique ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

namespace Frame
variable (D : Frame A)

theorem selected : selectedColumns D.H D.j 0 = 1 := by
  apply eq_zero (PlaneVariation.analytic_entries fun a b =>
    LogDegree.analytic_entry (D.hol (D.j b).1) a (D.j b).2) (G := fun _ => 1) analyticAt_const
  filter_upwards [D.unit, eventually_all.mpr fun b : Fin r => D.coord (D.j b).1] with t ht hu
  ext a b
  change D.H (D.j b).1 t a (D.j b).2 = (1 : Mat r) a b
  rw [hu b]
  exact congrArg (fun M : Mat r => M a b) (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht))

theorem recurrence (ha : MeromorphicAt A 0) (k : ℕ) :
    D.H (k+1) 0 = D.residual 0 * D.H k 0 := by
  let G := fun t => D.residual t * D.H k t + t • deriv (D.H k) t
  have hg : AnalyticAt ℂ G 0 := (D.analytic_residual.fun_mul (D.hol k)).add
    (analyticAt_id.fun_smul (D.hol k).deriv)
  suffices he : D.H (k+1) =ᶠ[l] G by simpa [G] using eq_zero (D.hol _) hg he
  have hm : MeromorphicAt D.L 0 := D.mero
  filter_upwards [D.unit, D.eval (k+1), act_congr (A := A) (D.eval k),
    act_mul (A := A) hm (D.hol k).meromorphicAt, D.act_frame ha] with t ht he hf hh hj
  have hl : D.L t * D.H (k+1) t = D.L t * G t := by
    rw [he, columns, ←hf, hh, hj, mul_assoc, ←mul_add]
  have hu : IsUnit (D.L t).det := isUnit_iff_ne_zero.mpr ht
  simpa only [nonsing_inv_mul_cancel_left _ _ hu] using congrArg (fun T => (D.L t)⁻¹ * T) hl

/-- The pole bound depends only on the pole order of the equation
and the rank. No bound on the initial logarithmic gauge is used. -/
theorem order (ha : MeromorphicAt A 0) {m : ℕ}
    (hm : OrderAtLeast (fun t => t • A t) (-(m:ℤ))) :
    OrderAtLeast D.L (-((r*m:ℕ):ℤ)) := by
  obtain ⟨c, hc⟩ := residue_generators (b := fun k => D.H k 0) (j := D.j)
    (D.recurrence ha) D.selected
  let X := fun t => ∑ i, D.H (i : Fin (r+1)).val t * c i
  let Y := fun t => ∑ i, columns A (i : Fin (r+1)).val t * c i
  have hx : AnalyticAt ℂ X 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => (D.hol _).fun_mul analyticAt_const
  have hd : (X 0).det ≠ 0 := by rw [show X 0 = 1 from hc, det_one]; exact one_ne_zero
  have hdet : ContinuousAt (fun t => (X t).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp hx.continuousAt
  have hi := Infinitesimal.analytic_inv_family hx hd
  have hy : OrderAtLeast Y (-((r*m:ℕ):ℤ)) := by
    apply OrderAtLeast.sum
    intro i _
    have hj : i.val ≤ r := Nat.le_of_lt_succ i.isLt
    have ht := (order_columns hm i.val).mul
      (OrderAtLeast.of_analytic (f := fun _ => c i) analyticAt_const)
    apply ht.mono
    rw [add_zero]
    exact neg_le_neg (Nat.cast_le.mpr (Nat.mul_le_mul_right m hj))
  have hh := hy.mul (OrderAtLeast.of_analytic hi)
  rw [add_zero] at hh
  apply hh.congr
  filter_upwards [eventually_all.mpr fun i : Fin (r+1) => D.eval i.val,
    (hdet.eventually_ne hd).filter_mono nhdsWithin_le_nhds] with t he hu
  have heq : Y t = D.L t * X t := by
    unfold Y X
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [←mul_assoc, he i]
  rw [heq, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu), mul_one]

end Frame

/-- If tA has pole order at most m and A is regular singular,
changing tA by a term of order at least r*m preserves regular
singularity. The same saturated lattice works for both equations. -/
theorem perturbation {m : ℕ} (ha : MeromorphicAt A 0)
    (hm : OrderAtLeast (fun t => t • A t) (-(m:ℤ)))
    (he : OrderAtLeast (fun t => t • (B t - A t)) ((r*m:ℕ):ℤ))
    (h : LogFrameAt A 0) : LogFrameAt B 0 := by
  obtain ⟨D⟩ := exists_frame ha h
  let Y := fun t => (D.L t)⁻¹ * (t • (B t - A t)) * D.L t - D.residual t
  let T := fun t => t⁻¹ • Y t
  have hy : OrderAtLeast Y 0 := by
    have hh := (D.inv_order.mul he).mul (D.order ha hm)
    rw [zero_add, add_neg_cancel] at hh
    simpa only [Y, sub_eq_add_neg] using hh.add (OrderAtLeast.of_analytic D.analytic_residual).neg
  obtain ⟨K, hk⟩ := hy.bounded
  have hb : LogFrameAt T 0 := by
    apply logFrameAt_of_bound (K := K)
    filter_upwards [self_mem_nhdsWithin, hk] with t ht hu
    simpa only [T, sub_zero, norm_smul, norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr ht)] using hu
  have hf : MeromorphicAt D.L 0 := D.mero
  apply hb.transfer hf D.inv_order.mero (D.unit.mono fun t ht =>
    nonsing_inv_mul (D.L t) (isUnit_iff_ne_zero.mpr ht))
  filter_upwards [self_mem_nhdsWithin, D.unit, D.act_frame ha, hf.eventually_analyticAt] with t ht hu hv hw
  have hd : deriv D.L t = B t * D.L t - D.L t * T t := by
    have hl : IsUnit (D.L t).det := isUnit_iff_ne_zero.mpr hu
    have hx : t⁻¹ • (D.L t * D.residual t) = deriv D.L t - A t * D.L t := by
      rw [←hv, act, inv_smul_smul₀ ht]
    unfold T Y
    rw [mul_smul_comm, mul_sub, ←mul_assoc, mul_nonsing_inv_cancel_left _ _ hl,
      smul_mul_assoc, smul_sub, inv_smul_smul₀ ht, hx, sub_mul]
    abel
  exact ArithmeticDerivation.inverse_between (A := T) (B := B)
    (hw.differentiableAt.hasDerivAt.congr_deriv hd) hu

end
end ZilberPink.Fuchsian.Saturation

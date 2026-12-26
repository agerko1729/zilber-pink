import Mathlib.Topology.Instances.Real.Lemmas
import ZilberPink.Spectrum.Local.Norms
import ZilberPink.Spectrum.DirectSum
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Subadditive cost in a fixed tensor format

Take the infimum of the total cost of finite decompositions by ordinary
addition of arrays. The empty decomposition gives cost zero at zero.
No decomposition attaining the infimum is required.
-/

namespace ZilberPink.Spectrum.Local
noncomputable section

variable {ι : Type} {K : Type*} [Field K] (c : Raw ι K → ℝ) (A : Raw ι K)

/-- Costs of all finite decompositions in the given format. -/
def costs : Set ℝ :=
  {z | ∃ l : List (A.Index → K), l.sum = A.val ∧
    (l.map fun u => c { A with val := u }).sum = z}

def r : ℝ := sInf (costs c A)

private theorem cost_mem : c A ∈ costs c A := by
  refine ⟨[A.val], by simp, ?_⟩
  simp

variable {c}

private theorem costs_nonneg (hc : ∀ B, 0 ≤ c B) {z : ℝ} (hz : z ∈ costs c A) : 0 ≤ z := by
  obtain ⟨l, _, rfl⟩ := hz
  apply List.sum_nonneg
  intro a ha
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
  exact hc _

theorem r_le_of_mem (hc : ∀ B, 0 ≤ c B) {z : ℝ} (hz : z ∈ costs c A) : r c A ≤ z :=
  csInf_le ⟨0, fun _ h => costs_nonneg A hc h⟩ hz

theorem r_nonneg (hc : ∀ B, 0 ≤ c B) : 0 ≤ r c A :=
  le_csInf ⟨_, cost_mem c A⟩ (fun _ h => costs_nonneg A hc h)

theorem r_le (hc : ∀ B, 0 ≤ c B) : r c A ≤ c A :=
  r_le_of_mem A hc (cost_mem c A)

theorem r_zero (hc : ∀ B, 0 ≤ c B) (hA : A.val = 0) : r c A = 0 :=
  le_antisymm (r_le_of_mem A hc ⟨[], hA.symm, rfl⟩) (r_nonneg A hc)

theorem r_of_cost_zero (hc : ∀ B, 0 ≤ c B) (hA : c A = 0) : r c A = 0 :=
  le_antisymm ((r_le A hc).trans_eq hA) (r_nonneg A hc)

theorem exists_decomposition {z : ℝ} (h : r c A < z) :
    ∃ l : List (A.Index → K), l.sum = A.val ∧
      (l.map fun u => c { A with val := u }).sum < z := by
  obtain ⟨_, ⟨l, hl, rfl⟩, hz⟩ := exists_lt_of_csInf_lt ⟨_, cost_mem c A⟩ h
  exact ⟨l, hl, hz⟩

/-- A subadditive minorant need only be defined on this format. -/
theorem le_r (p : (A.Index → K) → ℝ) (hp : p 0 ≤ 0)
    (ha : ∀ u v, p (u + v) ≤ p u + p v)
    (hle : ∀ u, p u ≤ c { A with val := u }) : p A.val ≤ r c A := by
  have bound (l : List (A.Index → K)) : p l.sum ≤ (l.map fun u => c { A with val := u }).sum := by
    induction l with
    | nil => exact hp
    | cons a l ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (ha a l.sum).trans (add_le_add (hle a) ih)
  apply le_csInf ⟨_, cost_mem c A⟩
  rintro _ ⟨l, hl, rfl⟩
  rw [← hl]
  exact bound l

/-- Concatenation of decompositions controls ordinary addition. -/
theorem r_add (hc : ∀ B, 0 ≤ c B) (u v : A.Index → K) :
    r c { A with val := u + v } ≤ r c { A with val := u } + r c { A with val := v } := by
  let t := r c { A with val := u + v }
  have bound {s z : ℝ} (hs : s ∈ costs c { A with val := u })
      (hz : z ∈ costs c { A with val := v }) : t ≤ s + z := by
    obtain ⟨a, ha, he⟩ := hs
    obtain ⟨b, hb, hf⟩ := hz
    apply r_le_of_mem _ hc
    refine ⟨a ++ b, ?_, ?_⟩
    · rw [List.sum_append, ha, hb]
    rw [List.map_append, List.sum_append, he, hf]
  apply sub_le_iff_le_add.mp
  apply le_csInf ⟨_, cost_mem c { A with val := u }⟩
  intro s hs
  apply sub_le_iff_le_add.mpr
  apply sub_le_iff_le_add'.mp
  exact le_csInf ⟨_, cost_mem c { A with val := v }⟩
    (fun _ hz => sub_le_iff_le_add'.mpr (bound hs hz))

theorem r_sum (hc : ∀ B, 0 ≤ c B) {α : Type*} (s : Finset α) (u : α → A.Index → K) :
    r c { A with val := ∑ i ∈ s, u i } ≤ ∑ i ∈ s, r c { A with val := u i } := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (r_zero { A with val := 0 } hc rfl).le
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (r_add A hc _ _).trans (add_le_add le_rfl ih)

theorem r_idempotent (hc : ∀ B, 0 ≤ c B) : r (r c) A = r c A := by
  refine le_antisymm (r_le A fun B => r_nonneg B hc) ?_
  exact le_r A (fun u => r c { A with val := u }) (r_zero _ hc rfl).le (r_add A hc) (fun _ => le_rfl)

/-- If every nonzero array costs at least one, the same is true of the
projective cost. This gives a positive lower bound before taking logs. -/
theorem one_le_r (hc : ∀ T, 0 ≤ c T) (hu : ∀ T, T.val ≠ 0 → 1 ≤ c T)
    (hA : A.val ≠ 0) : 1 ≤ r c A := by
  classical
  let p : (A.Index → K) → ℝ := fun u => if u = 0 then 0 else 1
  have ha (u v : A.Index → K) : p (u + v) ≤ p u + p v := by
    by_cases h : u = 0
    · simp [p, h]
    have hp : p (u + v) ≤ 1 := by dsimp only [p]; split <;> simp
    have hv : 0 ≤ p v := by dsimp only [p]; split <;> simp
    exact hp.trans (by simpa only [p, if_neg h] using (le_add_of_nonneg_right hv : 1 ≤ 1 + p v))
  have h (u : A.Index → K) : p u ≤ c { A with val := u } := by
    by_cases h : u = 0
    · simpa only [p, if_pos h] using hc { A with val := u }
    simpa only [p, if_neg h] using hu { A with val := u } h
  simpa only [p, if_neg hA] using le_r A p (by simp [p]) ha h

theorem r_mono {d : Raw ι K → ℝ} (hc : ∀ T, 0 ≤ c T) (h : ∀ T, c T ≤ d T) :
    r c A ≤ r d A :=
  le_r A (fun u => r c { A with val := u }) (r_zero _ hc rfl).le (r_add A hc)
    (fun _ => (r_le _ hc).trans (h _))

variable {τ : Type} {F : Type*} [Field F] {d : Raw τ F → ℝ}

/-- An additive map can change the field, legs and format. It suffices to
control the infimal target cost by the original source cost. -/
theorem r_map_le_of_r (B : Raw τ F) (hd : ∀ T, 0 ≤ d T)
    (L : (A.Index → K) →+ (B.Index → F)) (hv : B.val = L A.val)
    {k : ℝ} (hk : 0 ≤ k) (h : ∀ u, r d { B with val := L u } ≤ k * c { A with val := u }) :
    r d B ≤ k * r c A := by
  have he : { B with val := L A.val } = B := by rw [← hv]
  rcases hk.eq_or_lt with rfl | hk
  · simpa only [he, zero_mul] using h A.val
  let p := fun u => r d { B with val := L u } / k
  have h₀ : p 0 ≤ 0 := by
    unfold p
    rw [map_zero, r_zero _ hd rfl, zero_div]
  have ha (u v) : p (u + v) ≤ p u + p v := by
    unfold p
    rw [map_add, ← add_div]
    exact div_le_div_of_nonneg_right (r_add B hd _ _) hk.le
  have hb (u) : p u ≤ c { A with val := u } := (div_le_iff₀' hk).mpr (h u)
  have ht := le_r A p h₀ ha hb
  unfold p at ht
  rw [he] at ht
  exact (div_le_iff₀' hk).mp ht

/-- A uniform cost bound transfers with the same constant, including zero. -/
theorem r_map_le (B : Raw τ F) (hd : ∀ T, 0 ≤ d T)
    (L : (A.Index → K) →+ (B.Index → F)) (hv : B.val = L A.val)
    {k : ℝ} (hk : 0 ≤ k) (h : ∀ u, d { B with val := L u } ≤ k * c { A with val := u }) :
    r d B ≤ k * r c A :=
  r_map_le_of_r A B hd L hv hk (fun u => (r_le _ hd).trans (h u))

private def leftFactor (B : Raw ι K) : (A.Index → K) →+ ((A.times B).Index → K) where
  toFun u := ({ A with val := u }.times B).val
  map_zero' := funext fun _ => zero_mul _
  map_add' _ _ := funext fun _ => add_mul _ _ _

private def rightFactor (B : Raw ι K) : (B.Index → K) →+ ((A.times B).Index → K) where
  toFun u := (A.times { B with val := u }).val
  map_zero' := funext fun _ => mul_zero _
  map_add' _ _ := funext fun _ => mul_add _ _ _

/-- First vary the left factor, then the right. Submultiplicativity
alone suffices, even when the infimum is zero. -/
theorem r_times_le (B : Raw ι K) (hc : ∀ T, 0 ≤ c T)
    (hm : ∀ S T, c (Raw.times S T) ≤ c S * c T) :
    r c (A.times B) ≤ r c A * r c B := by
  have h (T : Raw ι K) : r c (A.times T) ≤ r c A * c T := by
    rw [mul_comm]
    apply r_map_le A (A.times T) hc (leftFactor A T) rfl (hc T)
    intro u
    rw [mul_comm]
    exact hm { A with val := u } T
  exact r_map_le_of_r B (A.times B) hc (rightFactor A B) rfl (r_nonneg A hc)
    (fun u => h { B with val := u })

variable (B : Raw ι K) (hc : ∀ T, 0 ≤ c T)
  (he : ∀ (S T : Raw ι K) (e : ∀ i, S.site i ≃ T.site i),
    (∀ x, S.val x = T.val (fun i => e i (x i))) → c S = c T)
include hc he

private theorem reindex_le (e : ∀ i, A.site i ≃ B.site i)
    (hv : ∀ x, A.val x = B.val (fun i => e i (x i))) : r c A ≤ r c B := by
  let L : (B.Index → K) →+ (A.Index → K) :=
    { toFun := fun u x => u (fun i => e i (x i)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h (u : B.Index → K) : c { A with val := L u } ≤ 1 * c { B with val := u } := by
    rw [one_mul]
    exact (he { A with val := L u } { B with val := u } e (fun _ => rfl)).le
  simpa only [one_mul] using r_map_le B A hc L (funext hv) zero_le_one h

theorem r_reindex (e : ∀ i, A.site i ≃ B.site i)
    (hv : ∀ x, A.val x = B.val (fun i => e i (x i))) : r c A = r c B := by
  refine le_antisymm (reindex_le A B hc he e hv) (reindex_le B A hc he (fun i => (e i).symm) ?_)
  intro y
  rw [hv]
  exact congrArg B.val (funext fun i => ((e i).apply_symm_apply _).symm)

end
end ZilberPink.Spectrum.Local

/-!
## Combining a spectral point and a local norm

Use the weighted geometric mean before taking the infimum over
ordinary decompositions. Extracting a nonzero coordinate gives
a uniform lower bound on multiplication by a fixed factor.
-/

namespace ZilberPink.Spectrum.Local
open Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) (F : LocalNorm ι K)

def cost (q : ℝ) (A : Raw ι K) := f (ofRaw A) ^ (1-q) * F.norm A ^ q

theorem cost_one (q : ℝ) : cost f F q .one = 1 := by simp [cost, Tensor.one, F.one]

theorem cost_relabel (q : ℝ) {A B : Raw ι K} (h : A.Relabel B) : cost f F q A = cost f F q B := by
  rw [cost, cost, Tensor.eq_iff.mpr h.same, h.elim (F.reindex A B)]

private theorem norm_zero (A : Raw ι K) (h : A.val = 0) : F.norm A = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (F.nonneg A)
  rw [F.pos, h]
  simp

variable [Nonempty ι]
include hf

private theorem eval_nonneg (A : Raw ι K) : 0 ≤ f (ofRaw A) := by
  simpa using hf _ _ (Tensor.bounded.zero (ofRaw A))

theorem cost_nonneg (q : ℝ) (A : Raw ι K) : 0 ≤ cost f F q A :=
  mul_nonneg (Real.rpow_nonneg (eval_nonneg f hf A) _) (Real.rpow_nonneg (F.nonneg A) _)

theorem cost_times (q : ℝ) (A B : Raw ι K) :
    cost f F q (A.times B) = cost f F q A * cost f F q B := by
  unfold cost
  rw [Tensor.times, map_mul, F.times, Real.mul_rpow (eval_nonneg f hf _) (eval_nonneg f hf _),
    Real.mul_rpow (F.nonneg _) (F.nonneg _), mul_mul_mul_comm]

variable {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
include hq hq'

theorem norm_le_cost (A : Raw ι K) : F.norm A ^ q ≤ cost f F q A := by
  rcases (F.nonneg A).eq_or_lt with hz | hp
  · simp [cost, ← hz, Real.zero_rpow hq.ne']
  have h : 1 ≤ f (ofRaw A) := by
    simpa using hf _ _ (Tensor.bounded.one ((Tensor.nonzero_iff A).mpr ((F.pos A).mp hp)))
  exact le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) (Real.one_le_rpow h (sub_nonneg.mpr hq'))

/-- The norm bound survives ordinary decompositions. -/
theorem norm_le_r (A : Raw ι K) : F.norm A ^ q ≤ r (cost f F q) A := by
  refine le_r A (fun u => F.norm {A with val := u} ^ q) ?_ ?_ (fun u => norm_le_cost f hf F hq hq' _)
  · dsimp only
    rw [norm_zero F {A with val := 0} rfl, Real.zero_rpow hq.ne']
  intro u v
  exact (Real.rpow_le_rpow (F.nonneg _) (F.add A u v) hq.le).trans
    (Real.rpow_add_le_add_rpow (F.nonneg _) (F.nonneg _) hq.le hq')

/-- Any additive transformation realized by restrictions inherits
its local norm bound, raised to the norm exponent. -/
theorem r_restr_le (A B : Raw ι K) (L : (A.Index → K) →+ (B.Index → K))
    (he : B.val = L A.val) {M : ℝ} (hM : 0 ≤ M)
    (hl : ∀ u, Raw.Restr {B with val := L u} {A with val := u})
    (hn : ∀ u, F.norm {B with val := L u} ≤ M * F.norm {A with val := u}) :
    r (cost f F q) B ≤ M^q * r (cost f F q) A := by
  apply r_map_le A B (cost_nonneg f hf F q) L he (Real.rpow_nonneg hM _)
  intro u
  have hs := hf _ _ (Tensor.restricts.mpr (hl u))
  have ht := Real.rpow_le_rpow (eval_nonneg f hf _) hs (sub_nonneg.mpr hq')
  have hu := Real.rpow_le_rpow (F.nonneg _) (hn u) hq.le
  rw [Real.mul_rpow hM (F.nonneg _)] at hu
  unfold cost
  rw [mul_left_comm (M^q)]
  exact mul_le_mul ht hu (Real.rpow_nonneg (F.nonneg _) _) (Real.rpow_nonneg (eval_nonneg f hf _) _)

theorem r_extract (A B : Raw ι K) (u : (A.times B).Index → K) (y : B.Index) :
    r (cost f F q) {A with val := fun x => u (fun i => (x i,y i))} ≤
      r (cost f F q) {A.times B with val := u} := by
  let L : ((A.times B).Index → K) →+ (A.Index → K) :=
    { toFun := fun v x => v (fun i => (x i,y i)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h := r_restr_le f hf F hq hq' {A.times B with val := u} {A with val := L u} L rfl zero_le_one
    (fun v => Raw.restr_of_val (fun i x => (x,y i)) (fun _ => rfl))
    (fun v => (F.extract A B v y).trans_eq (one_mul _).symm)
  simpa only [Real.one_rpow,one_mul] using h

open private Raw.scale_restr from ZilberPink.Spectrum.DirectSum in
private theorem r_scale_le (A : Raw ι K) (c : K) :
    r (cost f F q) {A with val := fun x => c*A.val x} ≤ F.a c ^ q * r (cost f F q) A := by
  let L : (A.Index → K) →+ (A.Index → K) :=
    { toFun := fun v x => c * v x, map_zero' := funext fun _ => mul_zero _,
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _ }
  exact r_restr_le f hf F hq hq' A {A with val := L A.val} L rfl (F.a.nonneg c)
    (fun u => Raw.scale_restr A (L u) u c (fun _ => rfl)) (fun u => (F.scale {A with val := u} c).le)

theorem r_scale (A : Raw ι K) (c : K) :
    r (cost f F q) {A with val := fun x => c*A.val x} = F.a c ^ q * r (cost f F q) A := by
  refine le_antisymm (r_scale_le f hf F hq hq' A c) ?_
  rcases eq_or_ne c 0 with rfl | h
  · rw [F.a.map_zero,Real.zero_rpow hq.ne',zero_mul]
    exact r_nonneg _ (cost_nonneg f hf F q)
  let B := {A with val := fun x => c*A.val x}
  have he : {B with val := fun x => c⁻¹*B.val x} = A := by
    simp only [B,inv_mul_cancel_left₀ h]
  have hl := r_scale_le f hf F hq hq' B c⁻¹
  rw [he,map_inv₀,Real.inv_rpow (F.a.nonneg _),le_inv_mul_iff₀ (Real.rpow_pos_of_pos (F.a.pos h) _)] at hl
  exact hl

theorem valid_weighted : ValidCost (r (cost f F q)) where
  one := by
    apply le_antisymm ((r_le _ (cost_nonneg f hf F q)).trans_eq (cost_one f F q))
    simpa only [F.one,Real.one_rpow] using norm_le_r f hf F hq hq' Raw.one
  nonneg A := r_nonneg A (cost_nonneg f hf F q)
  zero A := r_zero A (cost_nonneg f hf F q)
  relabel h := h.elim (r_reindex _ _ (cost_nonneg f hf F q)
    (fun _ _ e ht => cost_relabel f F q ⟨e,ht⟩))
  add A := r_add A (cost_nonneg f hf F q)
  growth B := by
    obtain ⟨y,hy⟩ := B.property
    refine ⟨F.a (B.val.val y)^q,Real.rpow_pos_of_pos (F.a.pos hy) _,fun A => ⟨?_,?_⟩⟩
    · have h := r_extract f hf F hq hq' A B.val (A.times B.val).val y
      have he : (fun x : A.Index => (A.times B.val).val (fun i => (x i,y i))) =
          (fun x => B.val.val y * A.val x) := funext fun _ => mul_comm _ _
      rwa [he,r_scale f hf F hq hq'] at h
    rw [mul_comm]
    exact r_times_le _ _ (cost_nonneg f hf F q) (fun X Y => (cost_times f hf F q X Y).le)

end
end ZilberPink.Spectrum.Local

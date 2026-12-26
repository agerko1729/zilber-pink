import ZilberPink.Spectrum.Local.Arrays
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ZilberPink.Spectrum.Local.Compactness

/-!
# The growth rate of a nonzero array

The lower bound for multiplication by a fixed array bounds
its normalized log costs from below. Subadditivity identifies
their infimum with their limit.

The target is the finite-set envelope in OpenAI,
*Adelic comparison for tensors and Hodge filtrations*, §A7.
-/

namespace ZilberPink.Spectrum.Local
open Filter Set
noncomputable section
variable {ι : Type} {K : Type*} [Field K]

def rate (R : Raw ι K → ℝ) (A : Regular ι K) :=
  Real.exp (sInf ((fun n : ℕ => Real.log (R (A.val.power n)) / n) '' Ici 1))

theorem rate_pos (R : Raw ι K → ℝ) (A : Regular ι K) : 0 < rate R A := Real.exp_pos _

variable {R : Raw ι K → ℝ} (h : ValidCost R) (A : Regular ι K)
include h

private theorem lower : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c^n ≤ R (A.val.power n) := by
  obtain ⟨c, hc, hl⟩ := h.growth A
  refine ⟨c, hc, fun n => ?_⟩
  induction n with
  | zero => rw [pow_zero, h.relabel (Raw.Relabel.power_zero _), h.one]
  | succ n ih =>
    rw [pow_succ', h.relabel (Raw.Relabel.power_succ _ _)]
    exact (mul_le_mul_of_nonneg_left ih hc.le).trans (hl _).1

private theorem pow_pos_cost (n : ℕ) : 0 < R (A.val.power n) := by
  obtain ⟨c, hc, hl⟩ := lower h A
  exact (pow_pos hc n).trans_le (hl n)

private theorem subadd : Subadditive (fun n : ℕ => Real.log (R (A.val.power n))) := by
  intro m n
  obtain ⟨_, _, hu⟩ := h.growth (A.power n)
  rw [← Real.log_mul (pow_pos_cost h A m).ne' (pow_pos_cost h A n).ne']
  apply Real.log_le_log (pow_pos_cost h A _)
  rw [h.relabel (Raw.Relabel.power_add _ _ _), mul_comm]
  exact (hu _).2

private theorem log_bounded : BddBelow (range fun n : ℕ => Real.log (R (A.val.power n)) / n) := by
  obtain ⟨c, hc, hl⟩ := lower h A
  refine ⟨min 0 (Real.log c), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  refine (min_le_right _ _).trans ((le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_)
  rw [mul_comm, ← Real.log_pow]
  exact Real.log_le_log (pow_pos hc n) (hl n)

private theorem log_rate : Real.log (rate R A) = (subadd h A).lim := by
  rw [rate, Real.log_exp, Subadditive.lim]

theorem tendsto_rate :
    Tendsto (fun n : ℕ => Real.log (R (A.val.power n)) / n) atTop (nhds (Real.log (rate R A))) := by
  rw [log_rate h A]
  exact (subadd h A).tendsto_lim (log_bounded h A)

theorem rate_pow_le (n : ℕ) : (rate R A)^n ≤ R (A.val.power n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [pow_zero, h.relabel (Raw.Relabel.power_zero _), h.one]
  apply (Real.log_le_log_iff (pow_pos (rate_pos R A) n) (pow_pos_cost h A n)).mp
  rw [Real.log_pow, mul_comm, ← le_div_iff₀ (Nat.cast_pos.mpr hn), log_rate h A]
  exact (subadd h A).lim_le_div (log_bounded h A) hn.ne'

theorem le_rate {c : ℝ} (hc : ∀ n : ℕ, c^n ≤ R (A.val.power n)) : c ≤ rate R A := by
  rcases le_or_gt c 0 with hl | hl
  · exact hl.trans (rate_pos R A).le
  apply (Real.log_le_log_iff hl (rate_pos R A)).mp
  refine ge_of_tendsto (tendsto_rate h A) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm, ← Real.log_pow]
  exact Real.log_le_log (pow_pos hl n) (hc n)

end
end ZilberPink.Spectrum.Local

/-!
## The multiplicative form of the local tensor envelope

The exponentiated functionals are zero on zero tensors. They
inherit every comparison with a nonnegative factor that holds
for the cost under tensoring with arbitrary arrays.
-/

namespace ZilberPink.Spectrum.Local
open Raw.Relabel
noncomputable section
variable {ι : Type} {K : Type*} [Field K] {R : Raw ι K → ℝ}
local notation "X" => Regular ι K

theorem ValidCost.envelope (h : ValidCost R) :
    Envelope.Cost Regular.times Regular.one (fun A : X => R A.val) := by
  refine ⟨h.one, fun _ => h.relabel (times_one _), fun _ _ _ => h.relabel (times_assoc _ _ _).symm,
    fun _ _ _ => h.relabel ((refl _).times (times_comm _ _)), ?_, ?_⟩
  · intro a b x y
    exact h.relabel ((refl y.val).times (((times_assoc _ _ _).symm.trans
      ((times_comm a.val b.val).times (refl x.val))).trans (times_assoc _ _ _)))
  intro x
  obtain ⟨t, ht, hb⟩ := h.growth x
  exact ⟨t, ht, fun a => hb a.val⟩

structure Character (R : Raw ι K → ℝ) where
  value : X → ℝ
  mem : value ∈ Envelope.state Regular.times Regular.one (fun A : X => R A.val)
  mult : ∀ a b, value (a.times b) = value a * value b

theorem ValidCost.at_rate (h : ValidCost R) (A : X) (t : ℝ) (ht : 0 < t)
    (hl : ∀ n, t^n ≤ R (A.val.power n)) :
    ∃ f : Character R, t ≤ f.value A := by
  obtain ⟨f, hf, hh, hm⟩ := h.envelope.attains A A.power (fun n x =>
    h.relabel ((times_assoc _ _ _).symm.trans
      ((power_succ A.val n).symm.times (refl x.val)))) t ht hl
  exact ⟨⟨f, hf, hm⟩, hh⟩

private theorem ne_zero_val (A : X) : A.val.val ≠ 0 := by
  obtain ⟨x, hx⟩ := A.property
  exact fun he => hx (congrFun he x)

private def regular (A : Raw ι K) (h : A.val ≠ 0) : X :=
  ⟨A, by by_contra! hv; exact h (funext hv)⟩

namespace Character
variable (f : Character R)

open Classical in
def eval (A : Raw ι K) : ℝ :=
  if h : A.val = 0 then 0 else f.value (regular A h)

theorem zero (A : Raw ι K) (h : A.val = 0) : f.eval A = 0 := dif_pos h

theorem applies (A : X) : f.eval A.val = f.value A := dif_neg (ne_zero_val A)

theorem one : f.eval .one = 1 := (f.applies .one).trans f.mem.1

theorem times (A B : Raw ι K) : f.eval (A.times B) = f.eval A * f.eval B := by
  by_cases ha : A.val = 0
  · rw [f.zero A ha, zero_mul, f.zero]
    funext x
    simp [Raw.times, ha]
  by_cases hb : B.val = 0
  · rw [f.zero B hb, mul_zero, f.zero]
    funext x
    simp [Raw.times, hb]
  let a := regular A ha
  let b := regular B hb
  change f.eval (a.times b).val = f.eval a.val * f.eval b.val
  rw [f.applies, f.applies, f.applies, f.mult]

variable (h : ValidCost R)
include h

theorem positive (A : X) : 0 < f.value A := (h.envelope.bounds f.mem A).1

theorem bounds (A : Raw ι K) : 0 ≤ f.eval A ∧ f.eval A ≤ R A := by
  by_cases ha : A.val = 0
  · rw [f.zero A ha]; exact ⟨le_rfl, h.nonneg A⟩
  obtain ⟨hp, hu⟩ := h.envelope.bounds f.mem (regular A ha)
  rw [eval, dif_neg ha]
  exact ⟨hp.le, hu⟩

theorem inherits {A B : Raw ι K} {u : ℝ} (hu : 0 ≤ u)
    (hg : ∀ x : Raw ι K, R (x.times A) ≤ u*R (x.times B)) : f.eval A ≤ u*f.eval B := by
  by_cases ha : A.val = 0
  · rw [f.zero A ha]; exact mul_nonneg hu (f.bounds h B).1
  by_cases hb : B.val = 0
  · have hv := hg .one
    rw [h.relabel ((times_comm _ _).trans (times_one A)),
      h.relabel ((times_comm _ _).trans (times_one B)), h.zero B hb, mul_zero] at hv
    exact ((h.envelope.pos (regular A ha)).not_ge hv).elim
  rw [eval, dif_neg ha, eval, dif_neg hb]
  exact Envelope.inherit_le f.mem (fun x => hg x.val)

theorem relabel {A B : Raw ι K} (he : A.Relabel B) : f.eval A = f.eval B := by
  have aux {A B : Raw ι K} (he : A.Relabel B) : f.eval A ≤ f.eval B := by
    simpa only [one_mul] using f.inherits h zero_le_one fun x => by
      rw [h.relabel ((refl x).times he), one_mul]
  exact le_antisymm (aux he) (aux he.symm)

theorem power (A : Raw ι K) (n : ℕ) : f.eval (A.power n) = (f.eval A)^n := by
  induction n with
  | zero => rw [f.relabel h (power_zero A), f.one, pow_zero]
  | succ n ih => rw [f.relabel h (power_succ A n), f.times, ih, pow_succ]


theorem add (A : Raw ι K) (u v : A.Index → K) :
    f.eval {A with val := u+v} ≤ f.eval {A with val := u} + f.eval {A with val := v} := by
  by_cases hu : u = 0
  · rw [hu, zero_add, f.zero {A with val := 0} rfl, zero_add]
  by_cases hv : v = 0
  · rw [hv, add_zero, f.zero {A with val := 0} rfl, add_zero]
  by_cases hw : u+v = 0
  · rw [f.zero {A with val := u+v} hw]
    exact add_nonneg (f.bounds h _).1 (f.bounds h _).1
  let B := regular {A with val := u} hu
  let D := regular {A with val := v} hv
  let E := regular {A with val := u+v} hw
  have ht (a : X) : R (a.times E).val ≤ 1*R (a.times B).val + 1*R (a.times D).val := by
    let G := a.val.times A
    let x : G.Index → K := (a.times B).val.val
    let y : G.Index → K := (a.times D).val.val
    have he : (a.times E).val.val = x+y := funext fun _ => mul_add _ _ _
    change R {G with val := (a.times E).val.val} ≤ 1*R {G with val := x} + 1*R {G with val := y}
    rw [he, one_mul, one_mul]
    exact h.add G _ _
  change f.eval E.val ≤ f.eval B.val + f.eval D.val
  simpa only [f.applies, one_mul] using f.mem.2 E B D 1 1 ht


theorem le_rate (A : X) : f.value A ≤ rate R A := by
  refine Local.le_rate h A fun n => ?_
  rw [← f.applies, ← f.power h]
  exact (f.bounds h _).2


omit h

instance : TopologicalSpace (Character R) :=
  TopologicalSpace.induced value inferInstance

private theorem embeds : Topology.IsEmbedding (value : Character R → X → ℝ) :=
  ⟨⟨rfl⟩, fun ⟨_, _, _⟩ ⟨_, _, _⟩ he => by cases he; rfl⟩

instance : T2Space (Character R) := embeds.t2Space

theorem continuous_value (A : X) : Continuous (fun g : Character R => g.value A) :=
  (continuous_apply A).comp embeds.continuous

theorem continuous_eval (A : Raw ι K) : Continuous (fun g : Character R => g.eval A) := by
  by_cases ha : A.val = 0
  · simp only [eval, dif_pos ha]; exact continuous_const
  simp only [eval, dif_neg ha]
  exact continuous_value _

include h

theorem compact : CompactSpace (Character R) := by
  constructor
  rw [embeds.isCompact_iff, Set.image_univ]
  let D := {p : X → ℝ | ∀ a b, p (a.times b) = p a * p b}
  have hc : IsClosed D := by
    apply isClosed_of_closure_subset
    intro p hp a b
    exact closure_minimal (s := D) (t := {u | u (a.times b) = u a * u b})
      (fun _ hu => hu a b) (isClosed_eq (continuous_apply (a.times b))
        ((continuous_apply a).mul (continuous_apply b))) hp
  have he : Set.range (value : Character R → X → ℝ) =
      Envelope.state Regular.times Regular.one (fun A : X => R A.val) ∩ D := by
    ext p
    exact ⟨fun ⟨g, hg⟩ => hg ▸ ⟨g.mem, g.mult⟩, fun hp => ⟨⟨p, hp.1, hp.2⟩, rfl⟩⟩
  rw [he]
  exact h.envelope.compact_state.inter_right hc

end Character

/-- The rate is the pointwise maximum over a single class of
multiplicative functionals. The maximizer can depend on the array. -/
theorem envelope (h : ValidCost R) (A : X) :
    IsGreatest (Set.range (fun f : Character R => f.value A)) (rate R A) := by
  obtain ⟨f, hf⟩ := h.at_rate A _ (rate_pos R A) (rate_pow_le h A)
  exact ⟨⟨f, le_antisymm (f.le_rate h A) hf⟩, fun _ ⟨g, hg⟩ => hg ▸ g.le_rate h A⟩

end
end ZilberPink.Spectrum.Local

import ZilberPink.ADEMatch

/-!
# Polynomial growth and rapid decay relative to a diverging height
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Filter
open scoped Topology

variable {α : Type*} {l : Filter α} {x y : α → ℝ} {f g : α → ℂ}

def Moderate (l : Filter α) (x : α → ℝ) (f : α → ℂ) : Prop :=
  ∃ k : ℕ, Tendsto (fun b => (x b:ℂ)⁻¹^k * f b) l (𝓝 0)

def Rapid (l : Filter α) (x : α → ℝ) (f : α → ℂ) : Prop :=
  ∀ k : ℕ, Tendsto (fun b => (x b:ℂ)^k * f b) l (𝓝 0)

theorem inverse_height (hx : Tendsto x l atTop) : Tendsto (fun b => (x b:ℂ)⁻¹) l (𝓝 0) := by
  simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv] using
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hx)

theorem Moderate.of_tendsto (hx : Tendsto x l atTop) {b : ℂ} (hf : Tendsto f l (𝓝 b)) : Moderate l x f := by
  exact ⟨1,by simpa only [pow_one,zero_mul] using (inverse_height hx).mul hf⟩

theorem Moderate.const (hx : Tendsto x l atTop) (c : ℂ) : Moderate l x (fun _ => c) :=
  of_tendsto hx tendsto_const_nhds

theorem Moderate.mul (hf : Moderate l x f) (hg : Moderate l x g) : Moderate l x (fun b => f b * g b) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  have hh := hj.mul hk
  rw [zero_mul] at hh
  exact ⟨j+k,hh.congr' (Eventually.of_forall fun _ => by dsimp; rw [pow_add]; ring)⟩

theorem Moderate.expansion (hx : Tendsto x l atTop) {j : ℕ}
    (hj : Tendsto (fun b => (x b:ℂ)⁻¹^j * f b) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun b => (x b:ℂ)⁻¹^(k+j) * f b) l (𝓝 0) := by
  simpa only [pow_add,mul_assoc,mul_zero] using ((inverse_height hx).pow k).mul hj

theorem Moderate.add (hx : Tendsto x l atTop) (hf : Moderate l x f) (hg : Moderate l x g) :
    Moderate l x (fun b => f b + g b) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  have hh := expansion hx hj k
  rw [Nat.add_comm] at hh
  exact ⟨j+k,by simpa only [mul_add,zero_add] using hh.add (expansion hx hk j)⟩

theorem Moderate.sum {I : Type*} (hx : Tendsto x l atTop) (s : Finset I) {f : I → α → ℂ}
    (hf : ∀ i, Moderate l x (f i)) : Moderate l x (fun b => ∑ i ∈ s, f i b) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using const hx 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using add hx (hf i) ih

theorem Moderate.pow (hx : Tendsto x l atTop) (hf : Moderate l x f) (k : ℕ) :
    Moderate l x (fun b => f b ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using const hx 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem Moderate.transfer (hf : Moderate l x f) (hx : Tendsto x l atTop) {c : ℝ}
    (h : Tendsto (fun b => x b / y b) l (𝓝 c)) : Moderate l y f := by
  obtain ⟨k,hk⟩ := hf
  have hs := (((Complex.continuous_ofReal.tendsto c).comp h).pow k).mul hk
  rw [mul_zero] at hs
  refine ⟨k,hs.congr' ?_⟩
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with b hb
  rw [Function.comp_apply,Complex.ofReal_div,← mul_assoc,← mul_pow,div_eq_mul_inv,
    mul_right_comm (x b:ℂ),mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne'),one_mul]

theorem Rapid.zero (hf : Rapid l x f) : Tendsto f l (𝓝 0) := by simpa only [pow_zero,one_mul] using hf 0

theorem Rapid.mul (hx : Tendsto x l atTop) (hf : Rapid l x f) (hg : Moderate l x g) :
    Rapid l x (fun b => f b * g b) := by
  obtain ⟨k,hk⟩ := hg
  intro j
  have ht := (hf (j+k)).mul hk
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with b hb
  have hs : (x b:ℂ)^k * (x b:ℂ)⁻¹^k = 1 := by
    rw [← mul_pow,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne'),one_pow]
  rw [pow_add]
  calc
    _ = (x b:ℂ)^j * (f b * g b) * ((x b:ℂ)^k * (x b:ℂ)⁻¹^k) := by ring
    _ = _ := by rw [hs,mul_one]

theorem Rapid.sum {I : Type*} (s : Finset I) {f : I → α → ℂ} (hf : ∀ i, Rapid l x (f i)) :
    Rapid l x (fun b => ∑ i ∈ s, f i b) := fun k => by
  simpa only [Finset.mul_sum,Finset.sum_const_zero] using tendsto_finsetSum s fun i _ => hf i k

end ZilberPink.Coordinates.SplitLimit.GradedEnd

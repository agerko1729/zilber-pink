import ZilberPink.WeilTraceNearby

/-!
# Integral trace estimates on varying Hodge systems

The size controls the number of punctures, the logarithmic
configuration height and the length of one ordinary word
in an alphabet with the disk chains of the planar construction.
-/

namespace ZilberPink.Energy.Characters

open Set PathCover Cut

def HodgeReading (r k : ℕ) (u : ℤ) : Prop :=
  ∃ (X : Plane) (χ : X.G → ℤ) (t : ℝ) (S : Set X.G) (w : List X.G),
    χ ∈ X.nearHodge r ∧ PuncturedLine X.cover X.P (PathCover.point X.w) t ∧
      Generators X.cover X.P (PathCover.point X.w) (sizeScale X.P.card t) (gapScale X.P.card t) S ∧
      X.P.card ≤ k ∧ t ≤ k ∧ w.length ≤ k ∧ (∀ a ∈ w, a ∈ Hermitian.alphabet S) ∧ χ w.prod = u

theorem exists_hodgeReading_bound (r : ℕ) :
    ∃ N : ℕ, ∀ (k : ℕ) (u : ℤ), HodgeReading r k u → |u| ≤ (2:ℤ)^(N*(k+1)^4) := by
  obtain ⟨C,hC,h⟩ := Plane.exists_nearHodge_bound r
  let B := Real.sqrt (16*C)
  let A := Real.log (1+(r:ℝ))+2000000000*B
  have htwo := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (A/Real.log 2)
  have hA := (div_lt_iff₀ htwo).mp hN
  refine ⟨N,?_⟩
  rintro k u ⟨X,χ,t,S,w,hχ,W,hS,hq,ht,hw,ha,rfl⟩
  let K := (k:ℝ)+1
  have hk : 1 ≤ K := by unfold K; linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hk' : 0 ≤ K := zero_le_one.trans hk
  have hq' : (X.P.card : ℝ) ≤ (k:ℝ) := by exact_mod_cast hq
  have hq'' : (X.P.card : ℝ) ≤ K := hq'.trans (le_add_of_nonneg_right zero_le_one)
  have hw' : (w.length : ℝ) ≤ K :=
    (show (w.length:ℝ) ≤ (k:ℝ) by exact_mod_cast hw).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨ρ,hρ,_,hne,he⟩ := h X hχ
  have hb : scalarEnergy X.cover ρ X.P t ≤ (16*C)*K^2 := calc
    _ ≤ compactEnergy X.cover ρ X.P t := W.scalar_le ρ
    _ ≤ (16*C)*(X.P.card:ℝ)^2 := by
      unfold wholeEnergy at he
      linarith only [W.compact_le_whole hne,he]
    _ ≤ _ := by gcongr
  have hs : Real.sqrt (scalarEnergy X.cover ρ X.P t) ≤ B*K := by
    simpa only [Real.sqrt_mul (by positivity : 0 ≤ 16*C),Real.sqrt_sq hk'] using Real.sqrt_le_sqrt hb
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (X.P.card:ℝ)+1 by positivity)
  have h₁ : 1+t+Real.log ((X.P.card:ℝ)+1) ≤ 2*K := by unfold K; linarith only [hlog,hq',ht]
  have h₂ : coefficient X.P.card t ≤ 2000000000*K^2 := by
    have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) X.P.card)
    have h₄ := mul_le_mul_of_nonneg_right hq'' hk'
    unfold coefficient
    linarith only [h₃,h₄,sq_nonneg K]
  have h₃ := W.scalar_traces ρ hS w ha
  rw [hρ.tr,Complex.norm_intCast] at h₃
  have h₄ := coefficient_nonneg X.P.card W.scale
  have hv : Real.log (1+|(χ w.prod : ℝ)|) ≤ (N*(k+1)^4:ℕ)*Real.log 2 := calc
    _ ≤ _ := h₃
    _ ≤ Real.log (1+(r:ℝ))+K*(2000000000*K^2)*(B*K) := by gcongr
    _ ≤ A*K^4 := by
      have hr : 0 ≤ Real.log (1+(r:ℝ)) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      unfold A
      linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hk (n := 4)) hr]
    _ ≤ ((N:ℝ)*Real.log 2)*K^4 := mul_le_mul_of_nonneg_right hA.le (by positivity)
    _ = _ := by unfold K; push_cast; ring
  have hh := Real.exp_le_exp.mpr hv
  rw [Real.exp_log (by positivity),Real.exp_nat_mul,Real.exp_log (by norm_num)] at hh
  exact_mod_cast (show |(χ w.prod:ℝ)| ≤ (2:ℝ)^(N*(k+1)^4) by linarith only [hh])

end ZilberPink.Energy.Characters

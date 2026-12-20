import ZilberPink.CuspBranchesEquation

/-!
# A separation condition at mixed finite and infinite limits
-/

namespace ZilberPink.Legendre.CuspFace

open Filter Set Polynomial AtInfinity
open scoped Topology
noncomputable section

open CM Delta CuspBalance CuspBranches

def Distant (f : ℂ → ℝ) : Prop := ∀ A : ℝ, ∃ B : ℕ, ∀ᶠ n : ℕ in atTop, ∀ y ∈ exceptional,
  B < discIndex y → discIndex y ≤ n → A < ‖modulus n‖ * f (jInvariant y)

def Avoids (c : ℂ) : Prop := ∀ k : ℕ, Distant (fun z => ‖z-c‖^k)

theorem distant_axis {P : Polynomial ℂ} (hP : Axis P) : Distant (fun z => ‖P.eval z‖) := by
  obtain ⟨B,C,hC,h⟩ := hP.bound
  intro A
  let M := max 1 A
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨B,?_⟩
  filter_upwards [principal_large 768 (M*C) (6*P.natDegree)] with n hn y hy h₁ h₂
  have hb := (one_le_pow₀ (one_le_size _)).trans (h y hy n h₁ h₂)
  have hp : 0 < ‖P.eval (jInvariant y)‖ := by
    by_contra! hh
    rw [le_antisymm hh (norm_nonneg _),mul_zero] at hb
    linarith
  calc
    _ ≤ M := le_max_right ..
    _ ≤ M * (C*(n:ℝ)^(6*P.natDegree)*‖P.eval (jInvariant y)‖) := le_mul_of_one_le_right hM.le hb
    _ < _ := by rw [← mul_assoc,← mul_assoc]; exact mul_lt_mul_of_pos_right hn hp

theorem avoids_singular {c : ℂ} (hc : c ∈ jInvariant '' exceptional) : Avoids c := by
  intro k
  let P := (X-C c)^k
  have hp : Axis P := by
    refine ⟨pow_ne_zero _ (X_sub_C_ne_zero c),fun z hz => ?_⟩
    have he : (z-c)^k = 0 := by simpa [P] using hz
    have ht : z = c := sub_eq_zero.mp (by by_contra hn; exact pow_ne_zero _ hn he)
    rwa [ht]
  simpa [P] using distant_axis hp

private theorem distant_mul {f g : ℂ → ℝ} (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (ha : Distant (fun z => f z ^ 2)) (hb : Distant (fun z => g z ^ 2)) :
    Distant (fun z => f z*g z) := by
  intro A
  obtain ⟨B,hB⟩ := ha A
  obtain ⟨C,hC⟩ := hb A
  refine ⟨max B C,?_⟩
  filter_upwards [hB,hC] with n hB hC y hy h₁ h₂
  let z := jInvariant y
  rcases le_total (f z) (g z) with h | h
  · refine (hB y hy (by omega) h₂).trans_le ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (hf z)) (norm_nonneg _)
  refine (hC y hy (by omega) h₂).trans_le ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (hg z)) (norm_nonneg _)

private theorem distant_product (s : Multiset ℂ) (hs : ∀ c ∈ s, Avoids c) (k : ℕ) :
    Distant (fun z => ‖(s.map (z-·)).prod‖^k) := by
  induction s using Multiset.induction_on generalizing k with
  | empty => simpa using distant_axis axis_one
  | @cons c s ih =>
    have h := hs c (by simp) (k*2)
    have h' := ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw)) (k*2)
    simp only [pow_mul] at h h'
    simpa only [Multiset.map_cons,Multiset.prod_cons,norm_mul,mul_pow] using
      distant_mul (f:=fun z => ‖z-c‖^k) (g:=fun z => ‖(s.map (z-·)).prod‖^k)
        (fun _ => by positivity) (fun _ => by positivity) h h'

theorem distant_of_roots {P : Polynomial ℂ} (hP : P ≠ 0) (h : ∀ c ∈ P.roots, Avoids c) :
    Distant (fun z => ‖P.eval z‖) := by
  intro A
  have hp := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP)
  obtain ⟨B,hB⟩ := distant_product P.roots h 1 (A/‖P.leadingCoeff‖)
  refine ⟨B,?_⟩
  filter_upwards [hB] with n hn y hy h₁ h₂
  have he := (div_lt_iff₀ hp).mp (hn y hy h₁ h₂)
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots,norm_mul]
  simpa only [pow_one,mul_assoc,mul_comm ‖P.leadingCoeff‖] using he

end
end ZilberPink.Legendre.CuspFace

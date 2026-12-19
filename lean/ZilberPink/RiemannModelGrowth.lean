import ZilberPink.RiemannModelFinite
import ZilberPink.PolynomialExtension

/-!
# Polynomial growth over a specified plane coordinate
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
variable {X : Type} {z : X → ℂ} {f g : X → ℂ}

def Grows (z f : X → ℂ) : Prop := ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
  ∀ x, ‖f x‖ ≤ C * (1 + ‖z x‖)^N

namespace Grows

theorem of_bound {C : ℝ} {N : ℕ} (h : ∀ x, ‖f x‖ ≤ C * (1 + ‖z x‖)^N) : Grows z f :=
  ⟨|C|,N,abs_nonneg _,fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))⟩

theorem const (z : X → ℂ) (c : ℂ) : Grows z (fun _ => c) :=
  ⟨‖c‖,0,norm_nonneg _,by simp⟩

theorem coord (z : X → ℂ) : Grows z z := ⟨1,1,zero_le_one,by simp⟩

theorem pull {Y : Type} (h : Grows z f) (u : Y → X) : Grows (z ∘ u) (f ∘ u) := by
  obtain ⟨C,N,hC,hf⟩ := h
  exact ⟨C,N,hC,fun y => hf (u y)⟩

theorem add (hf : Grows z f) (hg : Grows z g) : Grows z (fun x => f x + g x) := by
  obtain ⟨C,N,hC,hf⟩ := hf
  obtain ⟨D,M,hD,hg⟩ := hg
  refine ⟨C+D,N+M,add_nonneg hC hD,fun x => (norm_add_le _ _).trans ?_⟩
  have h : 1 ≤ 1 + ‖z x‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [add_mul]
  exact add_le_add
    ((hf x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by omega)) hC))
    ((hg x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by omega)) hD))

theorem mul (hf : Grows z f) (hg : Grows z g) : Grows z (fun x => f x * g x) := by
  obtain ⟨C,N,hC,hf⟩ := hf
  obtain ⟨D,M,hD,hg⟩ := hg
  refine ⟨C*D,N+M,mul_nonneg hC hD,fun x => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hf x) (hg x) (norm_nonneg _) (by positivity)

theorem polynomial {ι : Type} {v : X → ι → ℂ} (h : ∀ i, Grows z (fun x => v x i))
    (p : MvPolynomial ι ℂ) : Grows z (fun x => MvPolynomial.eval (v x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using const z c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (h i)

end Grows

end
end ZilberPink.RiemannCover

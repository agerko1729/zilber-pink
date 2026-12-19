import ZilberPink.QTIterate

/-!
# Polynomial dependence of the derivative estimate
-/

namespace ZilberPink.Separation

open Filter

def jetBudget (d b k : ℕ) :=
  k^b + (2*k)^2 * (2*k+1)^d + (2*k+1)^d + (2*k)^2 + k + 2*k + k*(2*k)

def jetCost (n d b k : ℕ) :=
  let B := jetBudget d b k
  B*B + derivativeCost n B

private def PowerBound (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ᶠ k in atTop, f k ≤ k^c

private theorem bound_const (j : ℕ) : PowerBound (fun _ => j) :=
  ⟨1,by simpa only [pow_one] using eventually_ge_atTop j⟩

private theorem bound_k : PowerBound (fun k => k) :=
  ⟨1, .of_forall fun _ => by simp⟩

private theorem PowerBound.add {f g : ℕ → ℕ} (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun k => f k + g k) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b + 1,?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 2] with k hk hl ht
  rw [pow_succ']
  have h₁ : f k ≤ k^(max a b) := hk.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  have h₂ : g k ≤ k^(max a b) := hl.trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
  exact (show f k + g k ≤ 2 * k^(max a b) by omega).trans (Nat.mul_le_mul_right _ ht)

private theorem PowerBound.mul {f g : ℕ → ℕ} (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun k => f k * g k) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with k hk hl
  rw [pow_add]
  exact Nat.mul_le_mul hk hl

private theorem PowerBound.pow {f : ℕ → ℕ} (hf : PowerBound f) (i : ℕ) :
    PowerBound (fun k => f k ^ i) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a*i,?_⟩
  filter_upwards [ha] with k hk
  rw [pow_mul]
  exact Nat.pow_le_pow_left hk _

private theorem bound_budget (d b : ℕ) : PowerBound (jetBudget d b) := by
  have h := (bound_const 2).mul bound_k
  have ht := (h.add (bound_const 1)).pow d
  have he := ((bound_k.pow b).add ((h.pow 2).mul ht)).add ht
  exact (((he.add (h.pow 2)).add bound_k).add h).add (bound_k.mul h)

theorem jetCost_polynomial (n d b : ℕ) : ∃ c : ℕ, b ≤ c ∧ ∀ᶠ k in atTop, jetCost n d b k ≤ k^c := by
  have h := bound_budget d b
  have t := (h.add (bound_const 1)).mul h
  have u := h.add (h.mul (((bound_const 3).mul h).add t))
  have hD := h.add (h.mul (h.add t))
  have hH := (u.add (h.mul t)).add ((t.add (bound_const 1)).pow n)
  have hc : PowerBound (jetCost n d b) := (h.mul h).add ((h.add ((hD.add hH).mul h)).add (bound_const 1))
  obtain ⟨a,ha⟩ := hc
  refine ⟨max b a,le_max_left ..,?_⟩
  filter_upwards [ha,eventually_ge_atTop 1] with k hk hk'
  exact hk.trans (Nat.pow_le_pow_right hk' (le_max_right ..))

end ZilberPink.Separation

import ZilberPink.ScottAction

/-!
# A product-one generating tuple and Scott's inequality
-/

namespace ZilberPink.Scott

open Function Module Set

variable {K G : Type} [Field K] [Group G] {r n : ℕ}
local notation "W" => Mat K r

/-- The partial products generate the group. Each step uses its letter in either orientation. -/
structure Circuit (a : Fin n → G) where
  stops : Fin (n+1) → G
  start : stops 0 = 1
  finish : stops (Fin.last n) = 1
  step : ∀ i, stops i.succ = stops i.castSucc * a i ∨ stops i.castSucc = stops i.succ * a i
  generates : Subgroup.closure (range stops) = ⊤

private theorem constant_of_steps {E : Type} (f : Fin (n+1) → E)
    (h : ∀ i : Fin n, f i.succ = f i.castSucc) (i : Fin (n+1)) : f i = f 0 :=
  Fin.induction rfl (fun j e => (h j).trans e) i

variable {a : Fin n → G} (c : Circuit a) (ρ τ : G →* Mat K r)

include c in
theorem Circuit.bound
    (h : ∀ X : W, (∀ g, τ g * X = X * ρ g) → X = 0)
    (h' : ∀ Y : W, (∀ g, ρ g * Y = Y * τ g) → Y = 0) :
    2 * (r*r) ≤ ∑ i, finrank K (commutator (τ (a i)) (ρ (a i))).range := by
  let T := fun i => act ρ τ (c.stops i)
  let D := fun i : Fin n => T i.succ - T i.castSucc
  have hz (X : W) : ∑ i, D i X = 0 := by
    have ht := (Fin.sum_univ_succ (fun i => T i X)).symm.trans
      (Fin.sum_univ_castSucc (fun i => T i X))
    have he : T 0 X = T (Fin.last n) X := by simp [T,c.start,c.finish]
    rw [← he,add_comm _ (T 0 X)] at ht
    simp only [D,LinearMap.sub_apply,Finset.sum_sub_distrib,add_left_cancel ht,sub_self]
  have hk (X : W) (he : ∀ i, D i X = 0) : X = 0 := by
    apply h X
    apply act_fixed ρ τ c.generates
    rintro _ ⟨i,rfl⟩
    have ht := constant_of_steps (fun i => T i X) (fun j => sub_eq_zero.mp (he j)) i
    simpa only [T,c.start,act_one] using ht
  have hd (f : W →ₗ[K] K) (he : ∀ i X, f (D i X) = 0) : f = 0 := by
    obtain ⟨Y,hY⟩ := exists_trace_form f
    have h₀ : Y = 0 := by
      apply h' Y
      apply act_fixed τ ρ c.generates
      rintro _ ⟨i,rfl⟩
      have hi : act τ ρ (c.stops i)⁻¹ Y = Y := by
        apply Matrix.ext_iff_trace_mul_left.mpr
        intro X
        rw [← act_trace,← hY,← hY]
        have ht (j : Fin n) : f (T j.succ X) = f (T j.castSucc X) := by
          rw [← sub_eq_zero,← map_sub]
          exact he j X
        simpa only [T,c.start,act_one] using constant_of_steps (fun j => f (T j X)) ht i
      simpa only [inv_inv] using act_inv τ ρ _ Y hi
    exact LinearMap.ext fun X => by simp [hY,h₀]
  have hh := changes_bound D hz hk hd
  simp only [Mat,finrank_matrix,finrank_self,Fintype.card_fin,mul_one] at hh
  refine hh.trans (Finset.sum_le_sum fun i _ => rank_le_of_kernel _ _ LinearMap.id injective_id ?_)
  intro X hX
  change T i.succ X - T i.castSucc X = 0
  have he := (act_eq_iff ρ τ (a i) X).mpr (mem_kernel.mp hX)
  rcases c.step i with hstep | hstep <;> simp [T,hstep,act_mul,he]

end ZilberPink.Scott

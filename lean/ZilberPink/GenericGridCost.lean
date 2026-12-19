import ZilberPink.GenericGridForms
import ZilberPink.AAOBudget

/-!
# Bounds for all tests of subpower arithmetic cost at a common moving center
-/

namespace ZilberPink.Precision.GenericGrid

open Filter Coordinates MvPolynomial Separation
noncomputable section

variable {n d : ℕ} {l : Filter ℕ} {u b r : ℕ → ℕ} {g : ℝ}

theorem moderate_gridCost (hu : 0 ≤ g ∧ Tendsto u l atTop) (hb : Subpower l b u)
    (hr : Moderate l u g (fun a => (2 : ℂ) ^ r a)) :
    Moderate l u g (fun a => (2 : ℂ) ^ gridCost (r a) d (b a)) := by
  have hc := subpower_const hu.2
  have h₁ := Subpower.add hu.2 ((Subpower.add hu.2 hb (hc 2)).pow (2+d)) ((hc 2).mul hb)
  have h₂ := Subpower.add hu.2 (Subpower.add hu.2 hb (hc 1)) ((hc d).mul (h₁.mul hb))
  have hm := ((moderate_const hu 2).pow_subpower hu h₂).mul hu (hr.pow_subpower hu ((hc d).mul hb))
  refine hm.congr (.of_forall fun a => ?_)
  dsimp only
  rw [← pow_mul, ← pow_add]
  congr 1
  unfold gridCost
  ring

theorem moderate_test_upper (hu : 0 ≤ g ∧ Tendsto u l atTop) (hb : Subpower l b u)
    {x : ℕ → Vec d} (hx : ∀ i, Moderate l u g (fun a => x a i)) :
    ∃ M : ℕ → ℝ, (∀ a, 0 ≤ M a) ∧ Moderate l u g (fun a => (M a : ℂ)) ∧
      ∀ a, ∀ p ∈ tests (Fin d) (b a), ‖eval (x a) p‖ ≤ M a := by
  classical
  let F := fun a => (tests_finite (Fin d) (b a)).toFinset
  have h (a) : ∃ q ∈ insert 0 (F a), ∀ p ∈ F a, ‖eval (x a) p‖ ≤ ‖eval (x a) q‖ := by
    obtain ⟨q,hq,hh⟩ := Finset.exists_max_image (insert 0 (F a)) (fun p => ‖eval (x a) p‖) (by simp)
    exact ⟨q,hq,fun p hp => hh p (Finset.mem_insert_of_mem hp)⟩
  choose q hq hh using h
  obtain ⟨k,hk,he⟩ := (lowHeight_zero (I:=Fin d) hu.2).exists_budget
  let c := fun a => max (b a) (k a)
  have hc := hb.max hk
  have hl : LowHeight l u q := by
    refine ⟨c,c,c,hc,hc,hc,?_⟩
    filter_upwards [he] with a ha
    rcases Finset.mem_insert.mp (hq a) with hz | ht
    · rw [hz]
      exact tests_mono _ (le_max_right ..) ha
    exact tests_mono _ (le_max_left ..) (by simpa [F] using ht)
  have hm := (hl.eval hu hx (w:=x) (fun i => by simpa using negligible_zero l u g)).1
  refine ⟨fun a => ‖eval (x a) (q a)‖,fun _ => norm_nonneg _,hm.of_norm_le ?_,fun a p hp => hh a p ?_⟩
  · exact .of_forall fun _ => by simp
  simpa [F] using hp

end
end ZilberPink.Precision.GenericGrid

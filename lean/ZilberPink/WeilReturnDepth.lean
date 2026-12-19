import ZilberPink.AAMDepth

/-!
# The index doubles at every digit beyond the first movement

Inside the substitution kernel, squaring a movement of exact
depth n gives a movement of exact depth n + 1. Thus every
subsequent inclusion of level stabilizers is strict.
-/

namespace ZilberPink.Trace.Markings

open Set

variable {W F H D T Γ : Type} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype H] [Fintype T] (M : Markings W F H D T Γ) (x : M.State)

noncomputable abbrev kernelLevel (m : ℕ) := M.stabilizer (MonoidHom.id M.kernel) x m

theorem index_growth_of_moved {g : M.kernel} (hg : g • x ≠ x) :
    ∃ n : ℕ, ∀ j : ℕ, 2^j ≤ (M.kernelLevel x (n+j)).index := by
  let v := fun y => entries M.u (M.ordinary y)
  have hd : v (g • x) ≠ v x := by
    intro he
    apply hg
    apply M.state_eq_of_unbounded_levels
    exact fun m => ⟨m,le_rfl,M.level_eq_iff.mpr (agree_iff.mpr (congrArg (digits m) he))⟩
  obtain ⟨n,hn⟩ := exists_depth hd
  have hp := (Trace.depth_powers (v := v) (Γ := M.kernel) M.displacement (agree_iff.mp (M.agree_four g x)) hn).2
  let J := M.kernelLevel x
  have hmem (k : M.kernel) (m : ℕ) : k ∈ J m ↔ digits m (v (k • x)) = digits m (v x) :=
    M.level_eq_iff.trans agree_iff
  have hj (j : ℕ) : 2*(J (n+j)).index ≤ (J (n+j+1)).index := by
    have hl : J (n+j+1) ≤ J (n+j) := fun k hk =>
      (hmem k _).mpr (digits_mono (Nat.le_succ _) ((hmem k _).mp hk))
    have hu : ¬ J (n+j) ≤ J (n+j+1) := by
      intro hu
      exact (hp j).2 ((hmem _ _).mp (hu ((hmem _ _).mpr (hp j).1)))
    have he := Subgroup.relIndex_mul_index hl
    have hpos := (J (n+j+1)).index_ne_zero_of_finite
    have hz : (J (n+j+1)).relIndex (J (n+j)) ≠ 0 := by
      intro hh
      exact hpos (by rw [← he,hh,zero_mul])
    have hne : (J (n+j+1)).relIndex (J (n+j)) ≠ 1 := Subgroup.relIndex_eq_one.not.mpr hu
    exact (Nat.mul_le_mul_right _ (show 2 ≤ (J (n+j+1)).relIndex (J (n+j)) by omega)).trans_eq he
  refine ⟨n,?_⟩
  intro j
  change 2^j ≤ (J (n+j)).index
  induction j with
  | zero => exact Nat.pos_of_ne_zero (J n).index_ne_zero_of_finite
  | succ j ih =>
    rw [pow_succ',← Nat.add_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (hj j)

end ZilberPink.Trace.Markings

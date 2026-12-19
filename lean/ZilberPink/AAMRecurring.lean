import ZilberPink.AAMFixed

/-!
# How varying groups can imply a fixed orbit bound

It suffices that every element of one finite-index
subgroup occur frequently. The quantifiers allow
different subsequences for different elements.
-/

namespace ZilberPink.Trace.Markings

open Filter Set

variable {W F H D T Γ I : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype H] [Fintype T] (M : Markings W F H D T Γ)
    {G : I → Type*} [∀ i, Group (G i)] (p : ∀ i, G i →* M.kernel) (x : M.State)

theorem rectangles_iff_orbit_of_frequently_mem (hd : (gram (M.ordinary x) M.w M.b).det ≠ 0)
    (hint : ∀ a ∈ tests M.u M.w, ∃ c : ℤ, coefficient (M.ordinary x) M.e a = c)
    (S : Subgroup Γ) [S.FiniteIndex] (hS : S ≤ M.kernel) {l : Filter I} {s q : I → ℕ} {r : I → ℝ}
    (hq : Tendsto q l atTop) (hr : Tendsto r l atTop) {δ : ℝ} (hδ : 0 < δ)
    (hlarge : ∀ᶠ i in l, 1 ≤ s i ∧ δ * r i ≤ (s i : ℝ))
    (hrec : ∀ g : S, ∃ᶠ i in l, (⟨g.val,hS g.property⟩ : M.kernel) ∈ range (p i)) :
    M.RectangleHypothesis p x l s q r ↔ (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite := by
  constructor
  · intro hc
    have he := M.eventual_congruence_of_rectangles p x l hd hint s q r hr δ hδ hlarge hc
    have hg (g : S) : (⟨g.val,hS g.property⟩ : M.kernel) • x = x := by
      apply M.state_eq_of_unbounded_levels
      intro n
      obtain ⟨i,⟨a,ha⟩,hi,hm⟩ := ((hrec g).and_eventually (he.and (hq.eventually (eventually_ge_atTop n)))).exists
      exact ⟨q i,hm,ha ▸ hi a⟩
    exact M.finite_orbit_of_precision x S hS (fun n => ⟨n,le_rfl,fun g => congrArg (M.level n) (hg g)⟩)
  · intro h
    have hf := (M.finite_orbit_iff_fixed x hd hint).mp h
    intro a _ v _ g t hv
    obtain ⟨i,hi⟩ := hv.exists
    exact (hi.2.2.2.1 (congrArg (fun y => coefficient (M.ordinary y) M.e a) (hf (p i (g i))))).elim

end ZilberPink.Trace.Markings

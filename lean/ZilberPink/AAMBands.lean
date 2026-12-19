import ZilberPink.YARectangle

/-!
# The rectangle implication when the coefficient orbit is finite

At any given word, a finite orbit permits only finitely many
valuations of differences from the initial coefficient.
No candidate then survives on a growing digit band.
-/

namespace ZilberPink.Trace.Markings

open Filter Set Entropy

variable {W F H D T Γ I : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype H] [Fintype T] (M : Markings W F H D T Γ)
    {G : I → Type*} [∀ i, Group (G i)] (p : ∀ i, G i →* M.kernel) (x : M.State)

/-- Exactly the comparison premise of `eventual_congruence_of_rectangles`. -/
def RectangleHypothesis (l : Filter I) (s q : I → ℕ) (r : I → ℝ) : Prop :=
  ∀ a ∈ tests M.u M.w, ∀ v : Ultrafilter I, (v : Filter I) ≤ l →
    ∀ (g : ∀ i, G i) (t : I → ℕ),
    (∀ᶠ i in (v : Filter I), M.Candidate p x a s q i (g i) (t i)) →
      RectangleBounds v r s (fun i => gateEntropy (markedGate (M.ordinary (p i (g i) • x)) a (t i) (s i)))

omit [Fintype H] in
theorem bounded_depth_of_finite (hf : (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite) (a : W) :
    ∃ N : ℕ, ∀ g : M.kernel,
      (coefficient (M.ordinary (g • x)) M.e a - coefficient (M.ordinary x) M.e a).valuation ≤ N := by
  let f := fun χ : F → ℤ_[2] => (χ (M.ι a) - coefficient (M.ordinary x) M.e a).valuation
  obtain ⟨N,hN⟩ := (hf.image f).bddAbove
  refine ⟨N,fun g => hN ⟨_,mem_range_self (g : Γ),?_⟩⟩
  change (coefficient x.full M.e (M.α (g : Γ)⁻¹ (M.ι a)) - _).valuation =
    (coefficient (g • x).full M.e (M.ι a) - _).valuation
  rw [M.coefficient_smul]

theorem eventually_no_candidate_of_finite (hf : (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite)
    {l : Filter I} {s : I → ℕ} (hs : Tendsto s l atTop) (q : I → ℕ) (a : W) :
    ∀ᶠ i in l, ∀ (g : G i) (t : ℕ), ¬ M.Candidate p x a s q i g t := by
  obtain ⟨N,hN⟩ := M.bounded_depth_of_finite x hf a
  filter_upwards [hs.eventually (eventually_gt_atTop N)] with i hi g t hc
  have he := hN (p i g)
  rw [hc.2.2.2.2.1] at he
  exact (not_lt_of_ge (hc.2.1.trans he)) hi

theorem rectangles_of_finite (hf : (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite)
    {l : Filter I} {s : I → ℕ} (hs : Tendsto s l atTop) (q : I → ℕ) (r : I → ℝ) :
    M.RectangleHypothesis p x l s q r := by
  intro a _ v hv g t h
  obtain ⟨i,hi,hbad⟩ := (((M.eventually_no_candidate_of_finite p x hf hs q a).filter_mono hv).and h).exists
  exact (hi (g i) (t i) hbad).elim

end ZilberPink.Trace.Markings

import ZilberPink.AAMFixed

/-!
# The alternative to a finite coefficient orbit

Failure of kernel invariance produces a candidate at every
sufficiently high target precision, even if the band width
is prescribed independently. This algebraic alternative
uses the Gram determinant but no integer trace assumption.
-/

namespace ZilberPink.Trace.Markings

open Set Filter

variable {W F H D T Γ I : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype H] [Fintype T] (M : Markings W F H D T Γ) (x : M.State)
    (hd : (gram (M.ordinary x) M.w M.b).det ≠ 0)

include hd

theorem candidate_of_level_ne (s q : I → ℕ) {i : I} (hs : 1 ≤ s i)
    (hh : ∃ g : M.kernel, M.level (q i) (g • x) ≠ M.level (q i) x) :
    ∃ a ∈ tests M.u M.w, ∃ (g : M.kernel) (t : ℕ),
      M.Candidate (fun _ : I => MonoidHom.id M.kernel) x a s q i g t := by
  obtain ⟨g,hg⟩ := hh
  obtain ⟨n,hn,_,_,j,_,a,ha,t,ht,hu,he,hv,hb⟩ := discrepancy_and_orbit_bound
    (Γ := M.kernel) (X := M.ordinary) (z := x) M.generates (fun k => M.ordinary_normalized (k • x))
    hd (fun k => M.agree_four k x) M.displacement (s i) (q i) ⟨g,M.level_eq_iff.not.mp hg⟩
  refine ⟨a,ha,j,t,hs,(le_max_left _ _).trans ht,?_,he,hv,?_⟩
  · exact hu.trans (Nat.add_le_add_right (max_le_max_left (s i) hn.le) _)
  · rw [M.stabilizer_index]
    exact hb

theorem eventually_candidate_of_not_fixed (hh : ¬ ∀ g : M.kernel, g • x = x)
    {l : Filter I} {s q : I → ℕ} (hs : ∀ᶠ i in l, 1 ≤ s i) (hq : Tendsto q l atTop) :
    ∀ᶠ i in l, ∃ a ∈ tests M.u M.w, ∃ (g : M.kernel) (t : ℕ),
      M.Candidate (fun _ : I => MonoidHom.id M.kernel) x a s q i g t := by
  push Not at hh
  obtain ⟨g,hg⟩ := hh
  have hb : ¬ ∀ n, ∃ m ≥ n, M.level m (g • x) = M.level m x :=
    fun h => hg (M.state_eq_of_unbounded_levels h)
  push Not at hb
  obtain ⟨n,hn⟩ := hb
  filter_upwards [hs,hq.eventually (eventually_ge_atTop n)] with i hi hq'
  exact M.candidate_of_level_ne x hd s q hi ⟨g,hn _ hq'⟩

theorem finite_orbit_iff_fixed_of_gram :
    (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite ↔ ∀ g : M.kernel, g • x = x := by
  refine ⟨fun h => ?_,M.finite_orbit_of_fixed x⟩
  by_contra hh
  have he := M.eventually_candidate_of_not_fixed x hd hh (s := id) (q := id) (eventually_ge_atTop 1) tendsto_id
  have ht : ∀ᶠ n : ℕ in atTop, ∀ a ∈ tests M.u M.w, ∀ (g : M.kernel) (t : ℕ),
      ¬ M.Candidate (fun _ : ℕ => MonoidHom.id M.kernel) x a id id n g t :=
    (eventually_all_finset _).mpr fun a _ => M.eventually_no_candidate_of_finite _ x h tendsto_id id a
  obtain ⟨n,⟨a,ha,g,t,hc⟩,hn⟩ := (he.and ht).exists
  exact hn a ha g t hc

end ZilberPink.Trace.Markings

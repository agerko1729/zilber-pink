import ZilberPink.NAEnergy
import ZilberPink.FAFirstTerm

/-!
# Joint expansion of finitely many horizontal sections

Factor a common complex power from the variations of all
sections. Horizontality puts every leading coefficient in
the preceding Hodge layer, with at least one nonzero.
-/

namespace ZilberPink.Coordinates.FixedPart.Pencil

open Matrix SplitAnalytic FiniteMonodromy Filter
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} (D : Pencil w a)
    {Q : Matrix (Fin r) (Fin r) ℚ} {v : Vec r} {f : ℤ → ℂ → Vec r}

private theorem factor_sections (hf : ∀ p ∈ D.edges, AnalyticAt ℂ (f p) 0)
    (hc : ¬ ∀ᶠ z in 𝓝 0, ∀ p ∈ D.edges, f p z = f p 0) :
    ∃ (n : ℕ) (g : ℤ → ℂ → Vec r), 0 < n ∧ (∀ p ∈ D.edges, AnalyticAt ℂ (g p) 0) ∧
      (∃ p ∈ D.edges, g p 0 ≠ 0) ∧ (∀ᶠ z in 𝓝 0, ∀ p ∈ D.edges, f p z - f p 0 = z ^ n • g p z) := by
  let s := fun z (p : D.edges) => f p z - f p 0
  have hs : AnalyticAt ℂ s 0 := analyticAt_pi_iff.mpr fun p => (hf _ p.property).sub analyticAt_const
  have hs₀ : s 0 = 0 := funext fun _ => sub_self _
  obtain ⟨n, G, hG, hG₀, he⟩ := hs.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by
    intro he
    apply hc
    exact he.mono fun _ h p hp => sub_eq_zero.mp (congrFun h ⟨p, hp⟩))
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro h
    have hh := he.self_of_nhds
    rw [h, pow_zero, one_smul, hs₀] at hh
    exact hG₀ hh.symm
  have he' : ∀ᶠ z in 𝓝 0, s z = z ^ n • G z := by simpa only [sub_zero] using he
  let g := fun p z => if hp : p ∈ D.edges then G z ⟨p, hp⟩ else 0
  have h (p) (hp : p ∈ D.edges) : g p = fun z => G z ⟨p, hp⟩ := funext fun _ => dif_pos hp
  refine ⟨n, g, hn, fun p hp => ?_, ?_, ?_⟩
  · rw [h p hp]
    exact analyticAt_pi_iff.mp hG ⟨p, hp⟩
  · by_contra! hc
    apply hG₀
    funext p
    have he := hc p.val p.property
    rwa [h _ p.property] at he
  filter_upwards [he'] with z hz p hp
  rw [h p hp]
  exact congrFun hz ⟨p, hp⟩

variable {D} {F H : ℂ → Mat r}

theorem Good.arc_expansion (hD : D.Good) (hF : ContinuousAt F 0) (h₀ : F 0 = H 0)
    (hflag : ∀ᶠ z in 𝓝 0, (F z).det ≠ 0 ∧ ∀ q, step a (F z) q = step a (H z) q)
    (hpol : ∀ᶠ z in 𝓝 0, Polarized w a Q (H z)) (hv : star v = v) (hn : v ≠ 0)
    (hf : ∀ p ∈ D.edges, AnalyticAt ℂ (f p) 0)
    (hf₀ : ∀ p ∈ D.edges, f p 0 = (projector a (H 0) p).mulVec v)
    (hu : ∀ p ∈ D.edges, ∀ᶠ z in 𝓝 0,
      f p z ∈ step a (H z) p ∧ f p z - f p 0 ∈ columnSpace (H 0) {i | a i < p})
    (ht : ∀ p ∈ D.edges, ∀ᶠ z in 𝓝 0, deriv (f p) z ∈ step a (F z) (p - 1))
    (hc : ¬ ∀ᶠ z in 𝓝 0, ∀ p ∈ D.edges, f p z = f p 0) :
    ∃ (n : ℕ) (A : ℂ → ℂ) (R : ℂ × ℂ → ℝ), 0 < n ∧ AnalyticAt ℂ A 0 ∧
      (∀ c : ℂ, ‖c‖ = 1 → ContinuousAt R (0, c)) ∧
      (∀ c : ℂ, ‖c‖ = 1 → (1 + 2 * D.e) * ‖A 0‖ ^ 2 < 4 * D.total Q (H 0) v * R (0, c)) ∧
      (∀ᶠ z in 𝓝 0, z ≠ 0 → ∃ c : ℂ, ‖c‖ = 1 ∧
        D.total Q (H z) v - D.total Q (H 0) v = (z ^ n * A z).re + ‖z ^ n‖ ^ 2 * R (z, c)) := by
  obtain ⟨n, g, hn', hg, hne, he⟩ := D.factor_sections hf hc
  have hB := hpol.self_of_nhds
  have hP (p) (_ : p ∈ D.edges) := continuousAt_projector hF hflag hpol p
  have hm (p) (hp : p ∈ D.edges) : g p 0 ∈ piece a (H 0) (p - 1) := by
    rw [← h₀]
    apply first_term hn' (hg p hp) (he.mono fun _ h => h p hp) hF hflag.self_of_nhds.1 _ (ht p hp)
    rw [h₀]
    exact (hu p hp).mono fun _ h => h.2
  let A := fun z => D.linearTerm Q v (fun p => g p z)
  let R := fun b : ℂ × ℂ => D.quadTerm Q (H b.1) (fun p => g p b.1) b.2
  refine ⟨n, A, R, hn', D.analyticAt_linearTerm hg, fun c _ => D.continuousAt_quadTerm hP hg c, ?_, ?_⟩
  · intro c hc
    change (1 + 2 * D.e) * ‖A 0‖ ^ 2 < 4 * D.total Q (H 0) v * D.quadTerm Q (H 0) (fun p => g p 0) c
    rw [D.quadTerm_eq hB hm hc]
    exact (hD _ _ hB v hv hn).2 _ hm hne
  filter_upwards [hpol, (eventually_all_finset D.edges).mpr hu, he] with z hb hu he hz
  have hnz := pow_ne_zero n hz
  let c := star (z ^ n) / z ^ n
  refine ⟨c, by simp only [c, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hnz)], ?_⟩
  refine D.total_change (f := fun p => f p z) hB hb hv ?_ (mul_div_cancel₀ _ hnz) ?_
  · intro p hp
    rw [← hf₀ p hp]
    exact hu p hp
  intro p hp
  rw [← hf₀ p hp]
  exact he p hp

end ZilberPink.Coordinates.FixedPart.Pencil

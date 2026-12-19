import ZilberPink.Energy.Words
import ZilberPink.MetricCompact

/-!
# Finiteness of integral characters bounded on short words

The matrices themselves need not have integral entries.
-/

namespace ZilberPink.Energy

open Set

variable {F : Type*} [Monoid F] {r : ℕ}

def tests (S : Set F) (n : ℕ) : Set F :=
  {x | ∃ w : List F, (∀ a ∈ w, a ∈ S) ∧ w.length ≤ n ∧ w.prod = x}

theorem finite_tests {S : Set F} (h : S.Finite) (n : ℕ) : (tests S n).Finite := by
  induction n with
  | zero =>
    refine (finite_singleton 1).subset ?_
    rintro _ ⟨w, _, hw, rfl⟩
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw), List.prod_nil]
    rfl
  | succ n ih =>
    refine ((finite_singleton 1).union ((h.prod ih).image (fun p => p.1 * p.2))).subset ?_
    rintro _ ⟨_ | ⟨a, w⟩, ha, hw, rfl⟩
    · exact .inl rfl
    exact .inr ⟨(a, w.prod), ⟨ha _ (List.mem_cons_self ..), w, fun b hb => ha b (List.mem_cons_of_mem _ hb),
      Nat.le_of_succ_le_succ hw, rfl⟩, rfl⟩

def boundedCharacters (S : Set F) (r : ℕ) (B : ℝ) : Set (F → ℤ) :=
  {χ | (∃ ρ : F →* Matrix (Fin r) (Fin r) ℂ, ∀ g, (ρ g).trace = (χ g : ℂ)) ∧
    ∀ g ∈ tests S (2 * r ^ 2), Real.log (1 + |(χ g : ℝ)|) ≤ B}

theorem boundedCharacters_finite {S : Set F} (hs : S.Finite) (hg : Submonoid.closure S = ⊤)
    (r : ℕ) (B : ℝ) : (boundedCharacters S r B).Finite := by
  classical
  let W := tests S (2 * r ^ 2)
  letI : Fintype W := (finite_tests hs _).fintype
  let f := fun (χ : F → ℤ) (g : W) => (χ g.val : ℂ)
  refine Set.Finite.of_injOn (f := f) ?_ ?_ (MetricCompact.finite_integral_norm_le (I := ↥W) (Real.exp B))
  · rintro χ ⟨_, hc⟩
    refine ⟨fun g => ⟨χ g.val, rfl⟩, (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun g => ?_⟩
    have hh := Real.exp_le_exp.mpr (hc _ g.property)
    rw [Real.exp_log (by positivity)] at hh
    rw [show f χ g = (χ g.val : ℂ) from rfl, Complex.norm_intCast]
    linarith
  rintro χ ⟨⟨ρ, hρ⟩, _⟩ ψ ⟨⟨τ, hτ⟩, _⟩ he
  funext g
  have hat := trace_eq_of_short ρ τ hg (fun w hw hl => by
    rw [hρ, hτ]
    exact congrFun he ⟨_, w, hw, hl, rfl⟩) g
  rw [hρ, hτ] at hat
  exact Int.cast_injective hat

end ZilberPink.Energy

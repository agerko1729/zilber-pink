import ZilberPink.GramLeakRegister
import ZilberPink.GramLeakUniform

namespace ZilberPink.GramField

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover GramLeak FrameTaylor CauchyGate
open scoped Matrix.Norms.L2Operator
variable {P : Finset ℂ} {K : Set ℂ}

/-- The intermediate centers are arbitrary. Only explicit changes
of labels must come from the deck group. -/
def admitted {n : ℕ} {M : Model P n} {G I : Type} [Group G] (K : Set ℂ)
    (ρ : G →* Equiv.Perm I) (a : Step M I) := a.centers K ∧ a.ideal ∈ range ρ

theorem word_estimate (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (X : Frame I) (E : ℝ), 0 ≤ E → (∀ g, ‖relative ((ρ g)⁻¹.permMatrix ℂ) X X‖ ≤ Real.exp E) →
          ∀ (s : List (Step M I)), (∀ a ∈ s, admitted K ρ a) → ∀ d l,
            expense (Step.actual A ρ d l) (fun _ => copies d X) s ≤
              s.length * (Fintype.card (Modes I d) * (E + B + (4*(d:ℝ)+2*(l:ℝ))*C)) := by
  obtain ⟨C,hC,ht⟩ := uniform_transport hK hP
  refine ⟨C,hC,fun n M _ G _ _ D h A => ?_⟩
  obtain ⟨B,hB,hg⟩ := ht n M G D h A
  let b := max B (Real.log 2/2)
  refine ⟨b,hB.trans (le_max_left ..),fun I _ _ ρ X E hE he s hs d l => ?_⟩
  let L := Fintype.card (Modes I d) * (E + b + (4*(d:ℝ)+2*(l:ℝ))*C)
  have hstep (a : Step M I) (ha : admitted K ρ a) :
      leak (Step.actual A ρ d l a) (copies d X) (copies d X) ≤ L := by
    cases a with
    | path x y γ =>
      refine (hg I ρ x y ha.1.1 ha.1.2 X X E hE he d l).trans ?_
      unfold L b
      gcongr
      exact le_max_left ..
    | perm e =>
      obtain ⟨g,hg⟩ := ha.2
      change ρ g = e at hg
      rw [Step.actual,leak_register,← hg]
      have hh : Real.log 2/2 ≤ b := le_max_right ..
      have hp : 0 ≤ (4*(d:ℝ)+2*(l:ℝ))*C := by positivity
      calc
        _ ≤ d*(Fintype.card I * (E + Real.log 2/2)) :=
          mul_le_mul_of_nonneg_left (leak_bound hE (he g)) (Nat.cast_nonneg d)
        _ ≤ L := by
          simp only [L,Modes,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change _ ≤ s.length * L
  induction s with
  | nil => simp [expense]
  | cons a s ih =>
    have h₁ := hstep a (hs a (List.mem_cons_self ..))
    have h₂ := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    simp only [expense,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [h₁,h₂]

end
end ZilberPink.GramField

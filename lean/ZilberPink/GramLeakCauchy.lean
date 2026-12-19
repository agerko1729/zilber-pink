import ZilberPink.GramLeakLoops
import ZilberPink.CauchyGateSteps

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open CauchyGate RiemannCover FrameTaylor
variable {P : Finset ℂ} {n : ℕ} {M : Model P n}
    {G : Type} [Group G] {D : ArithmeticFrame.Deck M G} {h : M.IsArithmetic}
    (A : ArithmeticFrame.Frame D h) {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)

/-- The total two-way volume increase for any two closed lists of
Cauchy and permutation steps. There is no short-path assumption. -/
theorem cauchy_loops (d l : ℕ) (s t : List (Step M I)) (X Y : ℕ → Frame (Modes I d))
    (hs : X s.length = X 0) (ht : Y t.length = X 0) (h₀ : Y 0 = X 0) :
    let U := gate (product A ρ d l s) (product A ρ d l t)
    let Z := double (X 0)
    let F := Step.actual A ρ d l
    leak U⁻¹ Z Z = leak U Z Z ∧
      leak U Z Z ≤ 11*slack (Modes I d) + 2*expense F X s + expense F Y t :=
  leak_loops _ X Y s t hs ht h₀

/-- The scale may include both normalization by dimension and
conversion to the target units. -/
theorem vanishing {J S : ℕ → Type} [∀ d, Fintype (J d)] [∀ d, DecidableEq (J d)]
    (a : ∀ d, S d → Matrix (J d) (J d) ℂ) (X Y : ∀ d, ℕ → Frame (J d))
    (s t : ∀ d, List (S d)) (b : ℕ → ℝ) (f : Filter ℕ)
    (hc : ∀ᶠ d in f, X d (s d).length = X d 0 ∧ Y d (t d).length = X d 0 ∧ Y d 0 = X d 0 ∧ 0 ≤ b d)
    (h₀ : Tendsto (fun d => b d * Fintype.card (J d)) f (𝓝 0))
    (h₁ : Tendsto (fun d => b d * expense (a d) (X d) (s d)) f (𝓝 0))
    (h₂ : Tendsto (fun d => b d * expense (a d) (Y d) (t d)) f (𝓝 0)) :
    let U := fun d => gate ((s d).map (a d)).prod ((t d).map (a d)).prod
    let Z := fun d => double (X d 0)
    Tendsto (fun d => b d * leak (U d) (Z d) (Z d)) f (𝓝 0) ∧
      Tendsto (fun d => b d * leak (U d)⁻¹ (Z d) (Z d)) f (𝓝 0) := by
  let U := fun d => gate ((s d).map (a d)).prod ((t d).map (a d)).prod
  let Z := fun d => double (X d 0)
  have ha (d) : leak (U d)⁻¹ (Z d) (Z d) = leak (U d) (Z d) (Z d) :=
    leak_inv _ _ (det_gate ..)
  have hb : Tendsto (fun d => b d * Fintype.card (J d) * (11*Real.log 3 / 2) +
      2*(b d * expense (a d) (X d) (s d)) + b d * expense (a d) (Y d) (t d)) f (𝓝 0) := by
    simpa using ((h₀.mul_const (11*Real.log 3/2)).add (h₁.const_mul 2)).add h₂
  have hu : Tendsto (fun d => b d * leak (U d) (Z d) (Z d)) f (𝓝 0) := by
    refine squeeze_zero' (hc.mono fun d hd => mul_nonneg hd.2.2.2 (leak_nonneg ..)) ?_ hb
    filter_upwards [hc] with d hd
    have hl := (leak_loops (a d) (X d) (Y d) (s d) (t d) hd.1 hd.2.1 hd.2.2.1).2
    refine (mul_le_mul_of_nonneg_left hl hd.2.2.2).trans_eq ?_
    unfold slack
    ring
  exact ⟨hu,hu.congr' (.of_forall fun d => congrArg (b d * ·) (ha d).symm)⟩

end
end ZilberPink.GramLeak

import ZilberPink.GramLeakRegister
import ZilberPink.GramLeakComparison

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open CauchyGate RiemannCover FrameTaylor
open scoped Matrix.Norms.L2Operator

/-- The two-way expansion of the actual register permutation,
measured by the sum of positive logarithms of singular values. -/
def displacement {I : Type} [Fintype I] [DecidableEq I] (e : Equiv.Perm I) (Z : Frame I) : ℝ :=
  positive (relative (e⁻¹.permMatrix ℂ) Z Z) + positive (relative (e.permMatrix ℂ) Z Z)

theorem displacement_le {I : Type} [Fintype I] [DecidableEq I] (e : Equiv.Perm I) (Z : Frame I) :
    0 ≤ displacement e Z ∧ displacement e Z ≤ movement e Z :=
  ⟨add_nonneg (positive_nonneg _) (positive_nonneg _),add_le_add (positive_le _) (positive_le _)⟩

/-- The intermediate ellipsoids of the two paths need not be
uniformly conditioned. The error term only uses the common endpoint. -/
theorem permutation_bound {P : Finset ℂ} {K : Set ℂ} (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ (δ : ℝ) (m : ℕ), 0 < δ ∧ 0 < m ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h) (k : ℕ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (s t : List (Step M I)), s.length ≤ k → t.length ≤ k →
        (∀ a ∈ s, a.short K δ) → (∀ a ∈ t, a.short K δ) → permutation t = (permutation s)⁻¹ →
        ∀ (d : ℕ) (r : ℝ) (Z : Frame I) (X Y : ℕ → Frame (Modes I d)),
          X 0 = copies d Z → X s.length = X 0 → Y t.length = X 0 → Y 0 = X 0 →
          ‖((double (X 0))⁻¹).val‖ * ‖(double (X 0)).val‖ ≤ r^d →
          let F := Step.actual A ρ d (m*d)
          d * displacement (permutation s) Z ≤ 2 * expense F X s + expense F Y t +
            Fintype.card (Modes I d) * (11 * Real.log 3/2 + Real.log 2 + 2*C*(r/2)^d) := by
  obtain ⟨δ,m,hδ,hm,H⟩ := short_gates hK hP
  refine ⟨δ,m,hδ,hm,fun n M _ G _ _ D h A k => ?_⟩
  obtain ⟨C,hC,hA⟩ := H n M G D h A k
  refine ⟨C,hC,fun I _ _ ρ s t hs ht hsk htk he d r Z X Y h₀ hx hy hy' hZ => ?_⟩
  let R := double (X 0)
  let p := permutation s
  obtain ⟨hu,hv⟩ := hA I ρ s t hs ht hsk htk he d r R hZ
  have ha := (abs_le.mp (comparison (det_gate ..) (permFrame d p) R hu hv)).2
  have hh := (cauchy_loops A ρ d (m*d) s t X Y hx hy hy').2
  have hd := mul_le_mul_of_nonneg_left (displacement_le p Z).2 (Nat.cast_nonneg (α := ℝ) d)
  have he' : leak (permFrame d p).val R R = d*movement p Z := by
    change leak (ideal d p) (double (X 0)) (double (X 0)) = _
    rw [h₀,leak_ideal]
  rw [he',Fintype.card_sum,Nat.cast_add] at ha
  dsimp only [p,R,slack] at ha hh hd
  dsimp only
  linarith only [ha,hh,hd]

end
end ZilberPink.GramLeak

import ZilberPink.GramLeakReplica
import ZilberPink.GramLeakMovement

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open CauchyGate RiemannCover FrameTaylor
open scoped Matrix.Norms.L2Operator

/-- Control of an ideal permutation without any condition number
assumption on the starting state. The last term sees only singular
logarithms outside a band of width proportional to the mode count. -/
theorem spectral_bound {P : Finset ℂ} {K : Set ℂ} (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ (δ : ℝ) (m : ℕ), 0 < δ ∧ 0 < m ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h) (k : ℕ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (s t : List (Step M I)), s.length ≤ k → t.length ≤ k →
        (∀ a ∈ s, a.short K δ) → (∀ a ∈ t, a.short K δ) → permutation t = (permutation s)⁻¹ →
        ∀ (d : ℕ) (Z : Frame I) (X Y : ℕ → Frame (Modes I d)),
          X 0 = copies d Z → X s.length = X 0 → Y t.length = X 0 → Y 0 = X 0 →
          let F := Step.actual A ρ d (m*d)
          d * displacement (permutation s) Z ≤ 2 * expense F X s + expense F Y t +
            Fintype.card (Modes I d) * C + 2*d*tails Z (cap d) := by
  obtain ⟨δ,m,hδ,hm,H⟩ := uniform_gates hK hP
  refine ⟨δ,m,hδ,hm,fun n M _ G _ _ D h A k => ?_⟩
  obtain ⟨C,hC,hA⟩ := H n M G D h A k
  have hc := Real.log_nonneg hC
  refine ⟨13*Real.log 3/2 + 3*Real.log 2 + 2*Real.log C,by positivity,
    fun I _ _ ρ s t hs ht hsk htk he d Z X Y h₀ hx hy hy' => ?_⟩
  let U := gate (product A ρ d (m*d) s) (product A ρ d (m*d) t)
  let R := double (X 0)
  let p := permutation s
  obtain ⟨hu,hv⟩ := hA I ρ s t hs ht hsk htk he d
  rw [he] at hv
  have hf : ‖U⁻¹-((permFrame d p)⁻¹).val‖ ≤ C*Real.exp (-(2*cap d)) := by
    rw [← decay_cap]
    exact hv.error.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))
  have ha := compare_tail (T := U) (det_gate ..) (permFrame d p) R hC hu.norm_le hf
  have hh := (cauchy_loops A ρ d (m*d) s t X Y hx hy hy').2
  have hd := mul_le_mul_of_nonneg_left (displacement_le p Z).2 (Nat.cast_nonneg (α := ℝ) d)
  have hb := mul_le_mul_of_nonneg_left (attenuatedVolume_le Z (cap d)) (by positivity : (0:ℝ) ≤ 2*d)
  have he' : leak (permFrame d p).val R R = d*movement p Z := by
    change leak (ideal d p) (double (X 0)) (double (X 0)) = _
    rw [h₀,leak_ideal]
  have hh' : attenuatedVolume R (cap d) = 2*d*attenuatedVolume Z (cap d) := by
    unfold R
    rw [h₀,attenuatedVolume_repeat]
  rw [he',hh',Fintype.card_sum,Nat.cast_add] at ha
  dsimp only [p,R,U,slack] at ha hh hd
  dsimp only
  simp only [Modes,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at ha hh ⊢
  linarith only [ha,hh,hd,hb]

end
end ZilberPink.GramLeak

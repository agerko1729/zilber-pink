import ZilberPink.GramLeakRegular
import ZilberPink.GramLeakGroupModes
import ZilberPink.CauchyGateCompactGrowth

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor Matrix
open scoped Matrix.Norms.L2Operator
variable {P : Finset ℂ} {K : Set ℂ}

/-- A bound at arbitrary endpoints, including coincident basepoints
on distinct sheets. L measures the worst expansion of a single deck
permutation between the two register states. -/
theorem uniform_transport (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h),
      ∃ E : ℝ, 0 ≤ E ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (x y : M.Ω), (M.π x).val ∈ K → (M.π y).val ∈ K →
        ∀ (X Y : Frame I) (L : ℝ), 0 ≤ L → (∀ g, ‖relative ((ρ g)⁻¹.permMatrix ℂ) X Y‖ ≤ Real.exp L) →
        ∀ d l, leak (A.cauchyTransport ρ x y d l) (copies d X) (copies d Y) ≤
          Fintype.card (Modes I d) * (L + E + (4*(d:ℝ)+2*(l:ℝ))*C) := by
  classical
  obtain ⟨R,hR,ha⟩ := CauchyGate.uniform_growth hK hP
  have hC : 0 ≤ Real.log (2*R) := Real.log_nonneg (by linarith)
  refine ⟨Real.log (2*R),hC,fun n M _ G _ _ D h A => ?_⟩
  letI := Fintype.ofFinite G
  obtain ⟨B,hB,hb⟩ := ha n M G D h A
  have hN : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  let E := Real.log (Fintype.card G * B)
  have hE : 0 ≤ E := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hN hB)
  refine ⟨E + Real.log 2/2,by positivity,fun I _ _ ρ x y hx hy X Y L hL hg d l => ?_⟩
  let k := 4*d+2*l
  have ht := regular_bound (groupTransport A x y d l) ρ X Y hg
  rw [operator_transport,operator_transport] at ht
  have hT : ‖relative (A.cauchyTransport ρ x y d l) (copies d X) (copies d Y)‖ ≤
      Real.exp (L+E+(k:ℝ)*Real.log (2*R)) := by
    refine ht.trans ?_
    rw [Real.exp_add,Real.exp_add,show Real.exp E = Fintype.card G * B from Real.exp_log (by positivity),
      ← Real.log_pow,Real.exp_log (by positivity),mul_pow]
    calc
      _ ≤ (2:ℝ)^k * (Fintype.card G * ((B*R^k)*Real.exp L)) := by
        have he := hb G (MulAction.toPermHom G G) x y hx hy d l
        have hk : d+d ≤ k := by unfold k;omega
        gcongr
        norm_num
      _ = _ := by ring
  refine (leak_bound (by positivity) hT).trans_eq ?_
  unfold k
  push_cast
  ring

end
end ZilberPink.GramLeak

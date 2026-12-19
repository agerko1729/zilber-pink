import ZilberPink.FrameConjugateLift
import ZilberPink.FrameConjugateEmbeddings
import ZilberPink.FrameConjugateGrowth

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover ArithmeticFrame CauchyGate FrameTaylor
open scoped Matrix.Norms.L2Operator
variable {P T : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω] {h : M.IsArithmetic}
    {G : Type} [Group G] [Finite G] {D : Deck M G} (A : Frame D h)

/-- A single field, integer and real constant control both directions
of every doubled gate between the given algebraic parameters. No
approximation to inverse permutations is assumed. -/
theorem all_places (hT : ∀ t ∈ T, IsAlgebraic ℚ t) (hu : (T : Set ℂ) ⊆ PathCover.punctured P) :
    ∃ (L : FieldOfConstants) (_ : NumberField L) (N : ℕ) (C : ℝ), 0 < N ∧ 0 ≤ C ∧
      {w : NumberField.FinitePlace L | w (N:L) ≠ 1}.Finite ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (s t : List (Step M I)), (∀ a ∈ s, a.centers T) → (∀ a ∈ t, a.centers T) →
        ∀ k, s.length ≤ k → t.length ≤ k → ∀ d l,
        let U := gate (product A ρ d l s) (product A ρ d l t)
        ∃ V : Matrix (Modes I d ⊕ Modes I d) (Modes I d ⊕ Modes I d) L,
          V.map (algebraMap L ℂ) = U ∧ (V⁻¹).map (algebraMap L ℂ) = U⁻¹ ∧ V.det = 1 ∧
          (∀ i j (w : NumberField.FinitePlace L),
            w (V i j) ≤ (w (N:L))⁻¹ ^ (6*(d+l)*k) ∧ w (V⁻¹ i j) ≤ (w (N:L))⁻¹ ^ (6*(d+l)*k)) ∧
          ∀ τ : L →+* ℂ, let H := Real.log 8 + 3*(k:ℝ)*(1+4*(d:ℝ)+2*(l:ℝ))*C
            |Real.log ‖V.map τ‖| ≤ H ∧ |Real.log ‖(V⁻¹).map τ‖| ≤ H := by
  obtain ⟨L,N,hL,hN,H⟩ := gate_denominator A hT
  haveI := hL
  haveI := finite_embeddings L
  choose σ hσ using exists_extension L
  choose C hC hG using fun τ => growth A hT hu (σ τ)
  obtain ⟨B,hB⟩ := (finite_range C).bddAbove
  have hb (τ) : C τ ≤ B := hB (mem_range_self τ)
  refine ⟨L,hL,N,B,hN,(hC (algebraMap L ℂ)).trans (hb _),finite_exceptions L N hN,
    fun I _ _ ρ s t hs ht k hsk htk d l => ?_⟩
  obtain ⟨hf,hg⟩ := H I ρ s t hs ht k hsk htk d l
  obtain ⟨V,hV,hW,hd,hw⟩ := lift_inverse hN (det_gate ..) hf hg
  refine ⟨V,hV,hW,hd,hw,fun τ => ?_⟩
  obtain ⟨h₁,h₂⟩ := hG τ I ρ s t hs ht k hsk htk d l
  rw [lift_map hV (hσ τ),lift_map hW (hσ τ)]
  have hc : Real.log 8 + 3*(k:ℝ)*(1+4*(d:ℝ)+2*(l:ℝ))*C τ ≤
      Real.log 8 + 3*(k:ℝ)*(1+4*(d:ℝ)+2*(l:ℝ))*B := by gcongr; exact hb τ
  exact ⟨h₁.trans hc,h₂.trans hc⟩

end
end ZilberPink.FrameConjugate

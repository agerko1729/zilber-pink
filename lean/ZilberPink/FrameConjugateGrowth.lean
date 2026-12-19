import ZilberPink.FrameConjugateExistence
import ZilberPink.FrameConjugateGates
import ZilberPink.CauchyGateGrowth

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover ArithmeticFrame CauchyGate
open scoped Matrix.Norms.L2Operator
variable {P T : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω] {h : M.IsArithmetic}
    {G : Type} [Group G] [Finite G] {D : Deck M G} (A : Frame D h)
    (hT : ∀ t ∈ T, IsAlgebraic ℚ t) (hu : (T : Set ℂ) ⊆ PathCover.punctured P)
include hT hu

/-- Norm control on conjugate gates, including a conjugate that
moves the deleted points. The path choices need not correspond. -/
theorem growth (σ : ℂ ≃+* ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
      (s t : List (Step M I)), (∀ a ∈ s, a.centers T) → (∀ a ∈ t, a.centers T) →
      ∀ k, s.length ≤ k → t.length ≤ k → ∀ d l,
      let U := gate (product A ρ d l s) (product A ρ d l t)
      let L := Real.log 8 + 3*(k:ℝ)*(1+4*(d:ℝ)+2*(l:ℝ))*C
      |Real.log ‖U.map σ.toRingHom‖| ≤ L ∧ |Real.log ‖(U⁻¹).map σ.toRingHom‖| ≤ L := by
  let Q := P.image σ
  have hσ (z) : z ∈ P ↔ σ z ∈ Q := by simp [Q,σ.injective.eq_iff]
  obtain ⟨N,c⟩ := exists_model M σ hσ
  haveI := c.pathConnected
  have hU : σ '' (T : Set ℂ) ⊆ PathCover.punctured Q := by
    rintro _ ⟨z,hz,rfl⟩
    exact fun hq => hu hz ((hσ z).mpr hq)
  obtain ⟨C,hC,H⟩ := uniform_log_growth (T.finite_toSet.image σ).isCompact hU
  obtain ⟨E,_,hE⟩ := H n N G _ _ (frame c A)
  refine ⟨max C E,hC.trans (le_max_left ..),fun I _ _ ρ s t hs ht k hsk htk d l => ?_⟩
  have ha (v : List (Step M I)) (hv : ∀ a ∈ v, a.centers T) :
      ∀ a ∈ v.map (step c), a.centers (σ '' (T : Set ℂ)) := by
    intro a h'
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h'
    exact centers c b (hv b hb)
  have hb (v : List (Step M I)) (hv : ∀ a ∈ v, a.centers T) :
      ∀ a ∈ v, a.centers {z | IsAlgebraic ℚ z} := by
    intro a h'
    specialize hv a h'
    rcases a with e|⟨x,y,γ⟩
    · exact True.intro
    exact ⟨hT _ hv.1,hT _ hv.2⟩
  obtain ⟨hf,hg⟩ := hE I ρ _ _ (ha s hs) (ha t ht) k (by simpa using hsk) (by simpa using htk) d l
  obtain ⟨he,he'⟩ := gates c A ρ d l s t (hb s hs) (hb t ht)
  rw [he] at hf
  rw [he'] at hg
  have hl : Real.log 8 + 3*(k:ℝ)*(E + (4*(d:ℝ)+2*(l:ℝ))*C) ≤
      Real.log 8 + 3*(k:ℝ)*(1+4*(d:ℝ)+2*(l:ℝ))*max C E := by
    calc
      _ ≤ Real.log 8 + 3*(k:ℝ)*(max C E + (4*(d:ℝ)+2*(l:ℝ))*max C E) := by
        gcongr
        · exact le_max_right ..
        · exact le_max_left ..
      _ = _ := by ring
  exact ⟨hf.trans hl,hg.trans hl⟩

end
end ZilberPink.FrameConjugate

import ZilberPink.CauchyGateGrowth
import ZilberPink.ArithmeticJets.Heights

/-!
# Archimedean growth in terms of the parameters at each place

The conjugate punctures and centers are controlled using their
coordinates in a common number field. Only the additive term in
the logarithmic estimate depends on the arithmetic frame.
-/

namespace ZilberPink.FrameConjugate

open Set Function RiemannCover ArithmeticFrame CauchyGate FrameTaylor
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {P T : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
  {h : M.IsArithmetic} {G : Type} [Group G] [Finite G] {D : Deck M G}
  {L : FieldOfConstants} [NumberField L]

/-- A bound on both directions of all gates of one conjugate frame. -/
def ArchBound (A : Frame D h) (T : Finset ℂ) (C E : ℝ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (s t : List (Step M I)), (∀ a ∈ s, a.centers T) → (∀ a ∈ t, a.centers T) →
    ∀ k, s.length ≤ k → t.length ≤ k → ∀ d l,
    let U := gate (product A ρ d l s) (product A ρ d l t)
    let F := Real.log 8 + 3*(k:ℝ)*(E + (4*(d:ℝ) + 2*(l:ℝ))*C)
    |Real.log ‖U.map σ.toRingHom‖| ≤ F ∧ |Real.log ‖(U⁻¹).map σ.toRingHom‖| ≤ F

private theorem arch_of_growth (A : Frame D h) (hT : ∀ z ∈ T, IsAlgebraic ℚ z)
    (σ : ℂ ≃+* ℂ) {R : ℝ} (hR : 1 ≤ R)
    (H : TransportGrowth (P.image σ) (σ '' (T : Set ℂ)) R) :
    ∃ E : ℝ, 0 ≤ E ∧ ArchBound A T (Real.log R) E σ := by
  have hσ (z) : z ∈ P ↔ σ z ∈ P.image σ := by simp [σ.injective.eq_iff]
  obtain ⟨Y,c⟩ := exists_model M σ hσ
  haveI := c.pathConnected
  obtain ⟨E,hE,he⟩ := H.log_bound hR n Y G _ _ (frame c A)
  refine ⟨E,hE,fun I _ _ ρ s t hs ht k hsk htk d l => ?_⟩
  have ha (v : List (Step M I)) (hv : ∀ a ∈ v, a.centers T) :
      ∀ a ∈ v.map (step c), a.centers (σ '' (T : Set ℂ)) := by
    intro a h'
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h'
    exact centers c b (hv b hb)
  have hd (v : List (Step M I)) (hv : ∀ a ∈ v, a.centers T) :
      ∀ a ∈ v, a.centers {z | IsAlgebraic ℚ z} := by
    intro a h'
    specialize hv a h'
    rcases a with e|⟨x,y,γ⟩
    · exact True.intro
    exact ⟨hT _ hv.1,hT _ hv.2⟩
  obtain ⟨hf,hg⟩ := he I ρ _ _ (ha s hs) (ha t ht) k (by simpa using hsk) (by simpa using htk) d l
  obtain ⟨hx,hy⟩ := gates c A ρ d l s t (hd s hs) (hd t ht)
  rw [hx] at hf
  rw [hy] at hg
  exact ⟨hf,hg⟩

/-- Both signs have the same explicit logarithmic slope. Extra
representatives in the field can only enlarge the scale. -/
theorem separated_arch (A : Frame D h) (p t : Finset L)
    (hP : ∀ z ∈ P, ∃ y ∈ p, (y:ℂ) = z) (hT : ∀ z ∈ T, ∃ y ∈ t, (y:ℂ) = z)
    (hu : (T : Set ℂ) ⊆ PathCover.punctured P) (τ : L →+* ℂ)
    (σ : ℂ ≃+* ℂ) (he : ∀ x : L, σ (x:ℂ) = τ x) :
    ∃ E : ℝ, 0 ≤ E ∧ ArchBound A T (Real.log (8*scale (factors p t) (NumberField.InfinitePlace.mk τ))) E σ := by
  have ht (z) (hz : z ∈ T) : IsAlgebraic ℚ z := by
    obtain ⟨y,_,rfl⟩ := hT z hz
    exact IsAlgebraic.algHom (algebraMap L ℂ).toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic y)
  let w := NumberField.InfinitePlace.mk τ
  have heq (x) : ‖τ x‖ = w x := rfl
  have hZ := scale_one_le (factors p t) w
  apply arch_of_growth A ht σ (by linarith)
  apply separated_growth (T.finite_toSet.image σ).isCompact hZ
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hT z hz
    rw [he,heq]
    exact le_scale _ _ (center_mem hx)
  rintro y hy _ ⟨z,hz,rfl⟩
  obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hy
  have hne : u ≠ z := fun h => hu hz (h ▸ hu')
  have hd : 0 < dist (σ u) (σ z) := dist_pos.mpr (σ.injective.ne hne)
  apply (inv_le_comm₀ (zero_lt_one.trans_le hZ) hd).mpr
  obtain ⟨b,hb,rfl⟩ := hP u hu'
  obtain ⟨x,hx,rfl⟩ := hT z hz
  rw [dist_eq_norm,he,he,← map_sub,heq,← map_inv₀]
  exact le_scale _ _ (difference_mem hb hx)

end
end ZilberPink.FrameConjugate

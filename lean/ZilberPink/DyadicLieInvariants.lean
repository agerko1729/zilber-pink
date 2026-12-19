import ZilberPink.DyadicLieDegree
import ZilberPink.ACCRowDefs
import ZilberPink.ABWOrbit

/-!
# Integral invariance is detected in the coefficient degree

For integral frames the test for preservation of a coordinate
space under right translation in degree d is itself a family
of integral polynomial equations of degree at most d.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open ShortRows MvPolynomial
noncomputable section
local notation "R" => ℤ_[2]

variable {r d : ℕ}

def coefficientTest (u v : ZVec (Poly.width r d)) : Poly ℤ r d := by
  refine ⟨∑ i, C (u i) * ∑ j, Poly.universal i j * C (v j), (mem_restrictTotalDegree _ _ _).mpr ?_⟩
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,add_zero]
  exact Poly.totalDegree_universal _ _

variable {Γ Λ : Type} [Group Γ] [Group Λ] {τ : Γ →* Matrix (Fin r) (Fin r) R}
    {σ : Λ →* Matrix (Fin r) (Fin r) R} {G : Set (Coordinates.Mat r)}

theorem eval_coefficientTest (τ : Γ →* Matrix (Fin r) (Fin r) R) (g : Γ) (u v : ZVec (Poly.width r d)) :
    eval₂ (Int.castRingHom R) (coordinates (τ g)) (coefficientTest u v).val =
      test u ((coefficientAction τ d).ρ g (column v)) := by
  change eval₂ _ _ (∑ i, C (u i) * ∑ j, Poly.universal i j * C (v j)) =
    ∑ i, (u i : R) * (coefficientAction τ d).ρ g (column v) i
  simp only [eval₂_sum,eval₂_mul,eval₂_C,Poly.eval_universal,coefficient_apply]
  rfl

theorem stable_of_equations (hτ : EquationsAgree τ d G) (hσ : EquationsAgree σ d G)
    {F : Frame (Poly.width r d)} {J : Finset (Fin (Poly.width r d))}
    (h : (coefficientAction τ d).Stable (F.space J)) : (coefficientAction σ d).Stable (F.space J) := by
  intro g
  change F.space J ≤ (F.space J).comap ((coefficientAction σ d).ρ g).toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  refine F.mem_space.mpr fun i hi => ?_
  let p := coefficientTest (F.cov i) (F.vec j)
  have he (t : Γ) : eval₂ (Int.castRingHom R) (coordinates (τ t)) p.val = 0 := by
    rw [show p = coefficientTest _ _ from rfl,eval_coefficientTest]
    exact F.mem_space.mp (h t _ (F.vec_mem hj)) i hi
  have ht := (hσ p).mpr ((hτ p).mp he) g
  rw [show p = coefficientTest _ _ from rfl,eval_coefficientTest] at ht
  exact ht

theorem invariantDetection_of_equations {Γ Λ : ℕ → Type} [∀ i, Group (Γ i)] [∀ i, Group (Λ i)]
    {τ : ∀ i, Γ i →* Matrix (Fin r) (Fin r) R} {σ : ∀ i, Λ i →* Matrix (Fin r) (Fin r) R}
    {G : ℕ → Set (Coordinates.Mat r)} {I : Ultrafilter ℕ} {u m : ℕ → ℕ}
    (ht : ∀ᶠ i in (I : Filter ℕ), Set.range (τ i) ⊆ Set.range (σ i) ∧
      EquationsAgree (τ i) d (G i) ∧ EquationsAgree (σ i) d (G i))
    (h : InvariantDetection I u m (fun i => coefficientAction (τ i) d)) :
    InvariantDetection I u m (fun i => coefficientAction (σ i) d) := by
  intro F J Δ hF hΔ hl
  have he : ∀ᶠ i in (I : Filter ℕ), (coefficientAction (τ i) d).Stable (Δ i) := by
    filter_upwards [ht,hΔ] with i hi hd
    intro g v hv
    obtain ⟨s,hs⟩ := hi.1 (Set.mem_range_self g)
    have e : (coefficientAction (τ i) d).ρ g v = (coefficientAction (σ i) d).ρ s v := by
      funext j
      rw [coefficient_apply,coefficient_apply,hs]
    rw [e]
    exact hd.2.2 s v hv
  have ha := h F J Δ hF ((hΔ.and he).mono fun _ hi => ⟨hi.1.1,hi.1.2.1,hi.2⟩) hl
  filter_upwards [ht,ha] with i hi hb
  exact stable_of_equations hi.2.1 hi.2.2 hb

end
end ZilberPink.DyadicOrbit.MatrixRows

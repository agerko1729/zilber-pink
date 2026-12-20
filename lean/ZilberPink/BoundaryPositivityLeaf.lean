import ZilberPink.BoundaryPositivityArithmetic
import ZilberPink.BoundaryPositivityMarked

/-! A family in the arithmetic relation chart inherits the rank test
even if the parameter map into the chart is only continuous. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Set ArithmeticKernel WeightEstimate HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r n d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E} {c : ℂ}
  {A B G F : ℂ × E → Mat r} {x : Vec n} {C : Specialization.Chart x d}
  {R L : Vec d → Mat r} {p : E → Vec d}

omit [NormedSpace ℂ E] in
theorem stratum_along (hp : Tendsto p (𝓝 s) (𝓝 0)) (hR : Regular C R) (hL : Regular C L)
    (he : ∀ᶠ t in 𝓝 s, ∀ k, step a (F (0,t)) k = step a (L (p t)) k) :
    ∀ᶠ t in 𝓝 s, Stratum a (R (p s)) (F (0,s)) (R (p t)) (F (0,t)) := by
  have hi : ∀ᶠ t in 𝓝 s, ∀ i k, k ∈ Finset.Ioo (-(r:ℤ)) r →
      intersectionDim a (R (p t)) (F (0,t)) (a i) k = intersectionDim a (R 0) (L 0) (a i) k := by
    filter_upwards [hp.eventually (stratum_regular a hR hL),he] with t ht hu i k hk
    have hh : stepSpace a (F (0,t)) (a i) = stepSpace a (L (p t)) (a i) := SetLike.coe_injective (hu _)
    rw [ht i k hk,intersectionDim,intersectionDim,hh]
  exact hi.mono fun _ h i k hk => (hi.self_of_nhds i k hk).trans (h i k hk).symm

theorem Comparisons.positive_on_leaf (h : Comparisons s A B G) (P : LogPencil w a Q)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix P.N = P.N) (hc : c ≠ 0)
    (hp : Tendsto p (𝓝 s) (𝓝 0)) (hR : Regular C R) (hL : Regular C L)
    (hA : Residues A s (R ∘ p)) (hB : Residues B s (fun _ => c • P.N))
    (ha : ∀ᶠ t in 𝓝 (0,s), t.1 ≠ 0 → AnalyticAt ℂ G t)
    (hf : AnalyticAt ℂ F (0,s)) (hd : (F (0,s)).det ≠ 0)
    (he : ∀ᶠ y in 𝓝 s, ∀ k, step a (F (0,y)) k = step a (L (p y)) k)
    (h₀ : ∀ᶠ q in 𝓝[≠] (0:ℂ), ∀ k, step a (G (q,s) * F (q,s)) k = step a (P.A q) k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ y in 𝓝 s, ∀ z, ‖disk z‖ < ε →
      Isotropic w a Q (G (disk z,y)*F (disk z,y)) →
        phase P.N z * (G (disk z,y)*F (disk z,y)) ∈ polarizedFrames w a Q := by
  obtain ⟨ε,hε,ht⟩ := h.positive P hr hc hA hB ha hf hd h₀
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht,stratum_along hp hR hL he] with y ht hr
  exact ht hr

end
end ZilberPink.Coordinates.BoundaryPositivity

import ZilberPink.DiskMomentsCost

/-!
# Returns on every listed sheet, conditional on moment realization
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

open Separation Filter Metric
open scoped Topology
variable {d q : ℕ} {ι : Type*}

def Saving (E : CoeffField) (T : ι → Set (Vec q)) (π : Fin d → Fin q) (U : Set (Vec d))
    (b : ℕ) (A C R : ℝ) (i₀ : ι) : Prop :=
  ∃ (P : Point E q) (H : ℕ), P.val ∈ T i₀ ∧ P.val ∘ π ∈ U ∧ P.heights π H ∧
    ∀ (F : CoeffField) [NumberField F] (hf : P.field ≤ F) (i : ι),
      let μ := P.mass hf {v ∈ T i | v ∘ π ∈ U}
      0 < μ ∧ C*(1+H)+A ≤ b*R*μ

private theorem cost_le {A C R a D r μ : ℝ} {H b e : ℕ} (hC : 1 ≤ C) (hD : C ≤ D)
    (he : (e:ℝ) ≤ b*D) (hA : A ≤ a) (ha : 0 ≤ a) (hr : 0 ≤ r) (hμ : 0 ≤ μ)
    (hh : 1+H+a ≤ 20*e*r*μ) (hR : 20*D^2*r ≤ R) : C*(1+H)+A ≤ b*R*μ := by
  have hd : 0 ≤ D := by linarith
  calc
    _ ≤ C*(1+H+a) := by linarith [le_mul_of_one_le_left ha hC]
    _ ≤ D*(20*e*r*μ) := mul_le_mul hD hh (by positivity) hd
    _ ≤ D*(20*(b*D)*r*μ) := by gcongr
    _ = b*(20*D^2*r)*μ := by ring
    _ ≤ _ := by gcongr

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ K : ℝ} {x : ℕ → Vec d}

theorem returns_of_realization (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x)
    (hk : g < κ) (hK : κ ≤ K) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), ∀ k : ℝ, (u a:ℝ)^κ ≤ k → k ≤ (u a:ℝ)^K →
      ∀ (p : ZPoly d), p ≠ 0 →
        let U := ball (x a) (Real.exp (-k*Real.log k)) ∩ principal p
        ∀ (q : ℕ) (E : CoeffField) (ι : Type) (T : ι → Set (Vec q)) (π : Fin d → Fin q)
          (b e : ℕ) (C : ℝ), 0 < e → (e:ℝ) ≤ b*(u a:ℝ)^δ → 1 ≤ C → C ≤ (u a:ℝ)^δ →
          Realizes E T π U e → ∀ i₀ : ι, Saving E T π U b ((u a:ℝ)^ε) C (k^(1-ε)) i₀ := by
  obtain ⟨ξ,hξ,_,hh⟩ := exists_moments hu hm hi hk hK
  obtain ⟨ε,δ,he,hd,heξ,h⟩ := margin (hu.1.trans_lt hk) hξ
  have hv : Tendsto (fun a => (u a:ℝ)) (L : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu.2
  refine ⟨ε,δ,he,hd,?_⟩
  filter_upwards [hh,hv.eventually h,hv.eventually (eventually_ge_atTop 1)] with a hh h ha k hk₁ hk₂ p hp
  dsimp only
  intro q E ι T π b e C he he' hC hC' H i₀
  have hu' : 0 ≤ (u a:ℝ) := by linarith
  have hk' : 0 ≤ k := (Real.rpow_nonneg hu' _).trans hk₁
  obtain ⟨f,M,ρ,hf,hρ,hs⟩ := hh k hk₁ hk₂ p hp
  obtain ⟨P,N,hP,hU,hN,ht⟩ := H.cost he hf hρ (Real.one_le_rpow ha hξ.le) (Real.rpow_nonneg hk' _) hs.le i₀
  refine ⟨P,N,hP,hU,hN,?_⟩
  intro F hF hf i
  letI := hF
  obtain ⟨hμ,hm⟩ := ht F hf i
  exact ⟨hμ,cost_le hC hC' he' (Real.rpow_le_rpow_of_exponent_le ha heξ.le)
    (Real.rpow_nonneg hu' _) (Real.rpow_nonneg hk' _) hμ.le hm (h k hk₁)⟩

end
end ZilberPink.Precision.DiskMoments

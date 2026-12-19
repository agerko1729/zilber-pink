import ZilberPink.ACJNormalized
import ZilberPink.ACJDetection

/-!
# An entropy estimate sufficient for the hot marker

Each split reading may use its own section. The comparison
cost is evaluated with the same choice for both readings.
The final grading law concerns only the literal reading.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

open Readings Filter
open scoped Topology

variable {q : ℕ} {I : Ultrafilter ℕ} {J : ℕ → Finset (Fin q)} {s h b : ℕ → ℕ}
    {F : ℕ → Frame q} {t : ℕ} {Δ : Subgroups q} {left : Subgroups q → Prop}

def ReadingTest.of_entropy (L : Unread I J s h b t) (ρ : ℕ → ℝ)
    (hp : ∀ᶠ i in (I : Filter ℕ), 0 < ρ i)
    (hg : Tendsto (fun i => (b i:ℝ) / ρ i) (I : Filter ℕ) (𝓝 0))
    {Θ : Type} (d : Θ → Reading J h b → ℕ → ℝ)
    (hs : ∀ x, Split I F J h b Δ x → ∃ θ, Tendsto (d θ x) (I : Filter ℕ) (𝓝 0))
    (hc : ∀ x θ, ∃ (C : ℝ) (e : ℕ → ℝ), Tendsto e (I : Filter ℕ) (𝓝 0) ∧ ∀ᶠ i in (I : Filter ℕ),
      ‖d θ L.read i - d θ x i‖ ≤ C * Real.sqrt (entropyGap ρ L.read x i) + e i)
    (ha : ∀ θ, Tendsto (d θ L.read) (I : Filter ℕ) (𝓝 0) →
      left (fun i => thick ((F i).space (J i)) (h i))) :
    ReadingTest I F J s h t Δ left where
  copies := b
  unread := L
  accepts x := ∃ θ, Tendsto (d θ x) (I : Filter ℕ) (𝓝 0)
  split := hs
  grade := fun ⟨θ,hθ⟩ => ha θ hθ
  compare x hx hh := by
    obtain ⟨θ,hθ⟩ := hh
    obtain ⟨C,e,he,hC⟩ := hc x θ
    have hz := hx.entropy (hp.mono fun _ hi => hi.le) hg
    have ht : Tendsto (fun i => C * Real.sqrt (entropyGap ρ L.read x i) + e i) (I : Filter ℕ) (𝓝 0) := by
      simpa only [Real.sqrt_zero,mul_zero,zero_add] using (hz.sqrt.const_mul C).add he
    refine ⟨θ,?_⟩
    simpa only [sub_add_cancel,zero_add] using (squeeze_zero_norm' hC ht).add hθ

end SubspaceDetection

end
end ZilberPink.DyadicOrbit

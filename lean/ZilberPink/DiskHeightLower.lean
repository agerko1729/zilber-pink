import ZilberPink.DiskHeightProbe
import ZilberPink.DiskHeightNeighborhood

/-!
# Approximating an open-set test from below by a local height difference
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

variable [CommRing R] {E : CoeffField} [NumberField E] (e : E →+* R) (i : E) {q : ℕ}
    (y : Fin q → R) (f : (R →+* ℂ) → ℝ)

structure Lower : Prop where
  imaginary : (i:ℂ) = Complex.I
  bound : ∀ σ, f σ ∈ Set.Icc 0 1
  mirrors : ∀ σ, f (mirror σ) = f σ
  near : ∀ σ, Oriented e i σ → ∀ b, b < f σ →
    ∃ V : Set (Vec q), IsOpen V ∧ σ ∘ y ∈ V ∧ ∀ τ : R →+* ℂ, τ.comp e = σ.comp e → τ ∘ y ∈ V → b < f τ

def Below (p : Probe R) : Prop := ∀ σ, p.value (sizes σ) ∈ Set.Icc 0 (f σ)

private theorem fraction {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ a b : ℕ, 0 < b ∧ x < (a:ℝ)/b ∧ (a:ℝ)/b < y := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((y-x)⁻¹)
  obtain ⟨a,ha,ha'⟩ := exists_div_btwn h hb
  have h₁ : (0:ℝ) < b := (inv_pos.mpr (sub_pos.mpr h)).trans hb
  have h₂ : (0:ℝ) ≤ a := (mul_nonneg hx h₁.le).trans ((lt_div_iff₀ h₁).mp ha).le
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (Int.cast_nonneg_iff.mp h₂)
  exact ⟨m,b,Nat.cast_pos.mp h₁,by simpa using ha,by simpa using ha'⟩

variable {e i y f}

theorem Lower.probe (h : Lower e i y f) (σ : R →+* ℂ) (b : ℝ) (hb : b < f σ) :
    ∃ p : Probe R, Below f p ∧ b < p.value (sizes σ) := by
  rcases lt_or_ge b 0 with hb₀|hb₀
  · refine ⟨.zero,fun τ => ?_,by rwa [Probe.zero_value]⟩
    rw [Probe.zero_value]
    exact ⟨le_rfl,(h.bound τ).1⟩
  have h' (σ : R →+* ℂ) (hs : Oriented e i σ) (hb : b < f σ) :
      ∃ p : Probe R, Below f p ∧ b < p.value (sizes σ) := by
    obtain ⟨a,c,hc,ha,ha'⟩ := fraction hb₀ hb
    obtain ⟨V,ho,hv,hv'⟩ := h.near σ hs _ ha'
    obtain ⟨t,ht,ht'⟩ := hs.packet ho hv
    let p := Probe.cap t a c hc
    have he (τ : R →+* ℂ) : p.value (sizes τ) =
        ((a:ℝ)/c) * (max (Real.log 2 - t.value (sizes τ)) 0 / Real.log 2) :=
      Probe.cap_value t a c hc _ (by norm_num [sizes,map_ofNat])
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hh (τ : R →+* ℂ) (hτ : Oriented e i τ) : p.value (sizes τ) ∈ Set.Icc 0 (f τ) := by
      rw [he]
      refine ⟨by positivity,?_⟩
      rcases lt_or_ge (t.value (sizes τ)) (Real.log 2) with hl|hl
      · obtain ⟨hh,hv⟩ := ht' τ hτ hl
        refine (mul_le_of_le_one_right (by positivity) ((div_le_one hp).mpr ?_)).trans (hv' τ hh hv).le
        exact max_le (sub_le_self _ (t.nonneg _)) hp.le
      rw [max_eq_right (sub_nonpos.mpr hl),zero_div,mul_zero]
      exact (h.bound τ).1
    refine ⟨p,fun τ => ?_,?_⟩
    · rcases orient e i h.imaginary τ with hτ|hτ
      · exact hh τ hτ
      simpa only [mirror_sizes,h.mirrors] using hh _ hτ
    rwa [he,ht,sub_zero,max_eq_left hp.le,div_self hp.ne',mul_one]
  rcases orient e i h.imaginary σ with hs|hs
  · exact h' σ hs hb
  simpa only [mirror_sizes] using h' _ hs (by rwa [h.mirrors])

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments

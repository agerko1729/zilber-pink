import ZilberPink.DiskHeightIntegral

/-!
# Sampling a finite family of lower tests from joint heights

The arithmetic input concerns only finitely many tuple heights of the
coordinate ring at a single number field point.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

open MeasureTheory Filter FunctionField
variable [CommRing R] {n : ℕ} {L : Type} [Field L] [Algebra (K n) L]
    {P : Distribution n} (A : System P L) (φ : R →+* L)

open scoped NumberField Topology

def Samples : Prop :=
  ∀ (s : Finset (Form R)) (δ : ℝ), 0 < δ →
    ∃ (F : CoeffField) (_ : NumberField F) (ψ : R →+* F),
      ∀ t ∈ s, |arithmetic ψ t - height A φ t| < δ

theorem arithmetic_le {F : CoeffField} [NumberField F] (ψ : R →+* F)
    {f : (R →+* ℂ) → ℝ} {p : Probe R} (h : Below f p) :
    (arithmetic ψ p.D.num - arithmetic ψ p.D.den) / p.factor ≤ avg (fun σ => f (σ.comp ψ)) := by
  rw [arithmetic_difference]
  unfold avg
  rw [div_right_comm,Finset.sum_div]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _ => (h (σ.comp ψ)).2)) (card_pos F).le

variable [FiniteDimensional (K n) L] [Countable R] {E : CoeffField} [NumberField E]
    {e : E →+* R} {i : E} {q : ℕ} {y : Fin q → R} {ι : Type} [Finite ι] {A φ}

theorem Samples.lower (H : Samples A φ) {f : ι → (R →+* ℂ) → ℝ} (hf : ∀ j, Lower e i y (f j))
    (s : Finset (Form R)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : CoeffField) (_ : NumberField F) (ψ : R →+* F),
      (∀ t ∈ s, |arithmetic ψ t - height A φ t| < δ) ∧
      ∀ j, (∫ z, total A φ (f j) z ∂P.μ) / Module.finrank (K n) L - δ < avg (fun σ => f j (σ.comp ψ)) := by
  classical
  letI := Fintype.ofFinite ι
  choose p hp hl using fun j => (lower_integral A φ (hf j)).2 (δ/2) (half_pos hδ)
  let a := fun j => (p j).D.num
  let b := fun j => (p j).D.den
  let t := s ∪ Finset.univ.image a ∪ Finset.univ.image b
  have h₀ j : ∀ᶠ v : ℝ in 𝓝 0, v < δ*(p j).factor/4 :=
    gt_mem_nhds (div_pos (mul_pos hδ (p j).factor_pos) (by norm_num))
  have hh : ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v ∧ v < δ ∧ ∀ j, v < δ*(p j).factor/4 :=
    eventually_mem_nhdsWithin.and (((gt_mem_nhds hδ).and (eventually_all.mpr h₀)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨v,hv,hv',hu⟩ := hh.exists
  obtain ⟨F,hF,ψ,hψ⟩ := H t v hv
  letI := hF
  refine ⟨F,hF,ψ,fun u hs => (hψ u (by simp [t,hs])).trans hv',fun j => ?_⟩
  refine lt_of_lt_of_le ?_ (arithmetic_le ψ (hp j))
  have h₁ := (abs_lt.mp (hψ (a j) (by simp [t]))).1
  have h₂ := (abs_lt.mp (hψ (b j) (by simp [t]))).2
  have h₃ := (lt_div_iff₀ (p j).factor_pos).mp (hl j)
  apply (lt_div_iff₀ (p j).factor_pos).mpr
  unfold a at h₁
  unfold b at h₂
  linarith only [h₁,h₂,h₃,hu j]

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments

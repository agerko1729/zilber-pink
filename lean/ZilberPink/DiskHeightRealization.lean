import ZilberPink.DiskHeightComparison
import ZilberPink.DiskHeightSheets

/-!
# Simultaneous sheet approximation from finitely many ordinary heights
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

open scoped NumberField

variable {E : CoeffField} [NumberField E] (e : E →+* R) {q : ℕ} (y : Fin q → R)
    (π : Fin n → Fin q) {U : Set (Vec n)}

def Inside (U : Set (Vec n)) (W T : Set (Vec q)) : Prop :=
  ∀ σ : R →+* ℂ, σ.comp e = algebraMap E ℂ → σ ∘ y ∈ W → σ ∘ y ∘ π ∈ U → σ ∘ y ∈ T

omit [NumberField E] in
theorem Inside.avg_le {W T : Set (Vec q)} (h : Inside e y π U W T) {F : CoeffField} [NumberField F]
    (ψ : R →+* F) (C : Cutoff U) :
    avg (weight C π (ψ.comp e) (ψ ∘ y) W) ≤ avg (weight C π (ψ.comp e) (ψ ∘ y) T) := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _ => ?_)) (card_pos F).le
  by_cases ha : weight C π (ψ.comp e) (ψ ∘ y) W σ = 0
  · rw [ha]; exact (weight_mem _ _ _ _ _ _).1
  obtain ⟨hb,hc⟩ := mem_of_weight ha
  have ht : σ ∈ packet (ψ.comp e) (ψ ∘ y) T := ⟨hb.1,h (σ.comp ψ) hb.1 hb.2 hc⟩
  simp only [weight,Set.indicator_of_mem hb,Set.indicator_of_mem ht,le_refl]

variable [FiniteDimensional (K n) L] [Countable R] {ι : Type} [Finite ι]

theorem realizes_of_samples {i : E} (hi : (i:ℂ) = Complex.I) (T W : ι → Set (Vec q))
    (hp : ∀ j, φ (y (π j)) = algebraMap (K n) L (coordinate j))
    (ho : ∀ j, IsOpen (W j)) (hs : ∀ j, Sheet φ e y π (W j) U) (ht : ∀ j, Inside e y π U (W j) (T j))
    (H : ∀ M : Distribution n, ∃ S : System M L, Samples S φ) :
    Realizes E T π U (Module.finrank (K n) L) := by
  classical
  apply (approximates_iff ..).mp
  intro C M δ hd
  obtain ⟨S,hS⟩ := H M
  let f := fun j => paired e y π C (W j)
  have hf j : Lower e i y (f j) := lower_paired e y π C (W j) hi (ho j)
  let u := fun j => Form.atom (y (π j))
  obtain ⟨F,hF,ψ,h₁,h₂⟩ := hS.lower hf (Finset.univ.image u) hd
  letI := hF
  refine ⟨F,hF,ψ.comp e,ψ ∘ y,fun j => ?_,fun j => ?_⟩
  · have ha := (abs_lt.mp (h₁ (u j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).2
    change arithmetic ψ (.atom _) - _ < _ at ha
    rw [arithmetic_atom] at ha
    change LineApprox.absoluteHeight (ψ (y (π j))) ≤ _
    exact (le_of_lt (sub_lt_iff_lt_add'.mp ha)).trans (add_le_add_left (height_coordinate S φ (hp j)) _)
  refine le_trans ?_ (Inside.avg_le e y π (ht j) ψ C)
  have hj := integral_paired S φ e y π C (W j) (hs j) (lower_integral S φ (hf j)).1
  have hl := div_le_div_of_nonneg_right hj (Nat.cast_nonneg (α:=ℝ) (Module.finrank (K n) L))
  rw [mul_div_assoc] at hl
  have hh := h₂ j
  unfold f at hh
  rw [paired_avg] at hh
  linarith only [hh,hl,hd]

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments

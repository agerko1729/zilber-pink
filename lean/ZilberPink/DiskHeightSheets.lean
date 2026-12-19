import ZilberPink.DiskHeightScore
import ZilberPink.DiskHeightIntegral

/-!
# Both complex orientations contribute to a joint height test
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

variable {E : CoeffField} (e : E →+* R) {q : ℕ} (y : Fin q → R) (π : Fin n → Fin q)
    {U : Set (Vec n)} (C : Cutoff U) (W : Set (Vec q))

def Sheet (U : Set (Vec n)) : Prop :=
  ∀ z ∈ U, ∀ θ : K n →+* ℂ, (∀ a, θ (incl n a) = MvPolynomial.eval z (cast n a)) →
    ∃ τ : L →+* ℂ, (∀ b, τ (algebraMap (K n) L b) = θ b) ∧
      (τ.comp φ).comp e = algebraMap E ℂ ∧ (τ.comp φ) ∘ y ∈ W ∧ (τ.comp φ) ∘ y ∘ π = z

theorem mirror_eval {θ : K n →+* ℂ} {z : Vec n} (h : ∀ a, θ (incl n a) = MvPolynomial.eval z (cast n a))
    (a : ZPoly n) : mirror θ (incl n a) = MvPolynomial.eval (star z) (cast n a) := by
  rw [mirror,RingHom.comp_apply,h]
  unfold DiskObstruction.cast
  rw [MvPolynomial.eval_map,MvPolynomial.eval_map,MvPolynomial.eval₂_comp_left,
    show (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ from Subsingleton.elim _ _]
  rfl

theorem sum_score {z : Vec n} {θ : K n →+* ℂ} (b : Fin (Module.finrank (K n) L) → L →+* ℂ)
    (hc : ∀ τ : L →+* ℂ, (∀ t, τ (algebraMap (K n) L t) = θ t) → ∃ j, b j = τ)
    (h : Sheet φ e y π W U) (hθ : ∀ a, θ (incl n a) = MvPolynomial.eval z (cast n a)) :
    C.f z ≤ ∑ j, score e y π C W ((b j).comp φ) := by
  have hn (j) := score_nonneg e y π C W ((b j).comp φ)
  by_cases h₀ : C.f z = 0
  · rw [h₀]; exact Finset.sum_nonneg fun j _ => hn j
  obtain ⟨τ,ht,he,hw,hz⟩ := h z (C.mem h₀) θ hθ
  obtain ⟨j,hj⟩ := hc τ ht
  have he' : score e y π C W ((b j).comp φ) = C.f z := by
    rw [hj,score,if_pos (And.intro he hw),hz]
  rw [← he']
  exact Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ j)

variable [FiniteDimensional (K n) L]

theorem total_paired (h : Sheet φ e y π W U) :
    ∀ᵐ z ∂P.μ, C.f z + C.f (star z) ≤ total A φ (paired e y π C W) z := by
  filter_upwards [A.lists,arch_ae P] with z hz hθ
  obtain ⟨θ,ha,he⟩ := hθ
  obtain ⟨τ,b,hτ,hb⟩ := hz.exists_above
  have ht (a) := (hτ (incl n a)).trans ((ha _).symm.trans (he a))
  have h₁ := sum_score φ e y π C W b.map b.covers h ht
  have hv (σ : L →+* ℂ) (hs : ∀ t, σ (algebraMap (K n) L t) = mirror τ t) :
      ∃ j, mirror (b.map j) = σ := by
    have he (t) : mirror σ (algebraMap (K n) L t) = τ t := by
      change star (σ (algebraMap (K n) L t)) = τ t
      rw [hs]
      exact star_star _
    obtain ⟨j,hj⟩ := b.covers _ he
    exact ⟨j,by rw [hj,mirror_mirror]⟩
  have h₂ := sum_score φ e y π C W _ hv h (mirror_eval ht)
  have hm (j) : hz.toMap j = b.map j := RingHom.ext fun x => (hb j x).symm
  simp only [total_eq _ _ _ hz,hm,paired,Finset.sum_add_distrib]
  exact add_le_add h₁ h₂

theorem integral_paired (h : Sheet φ e y π W U)
    (hi : Integrable (total A φ (paired e y π C W)) P.μ) :
    2 * (∫ z, C.f z ∂P.μ) ≤ ∫ z, total A φ (paired e y π C W) z ∂P.μ := by
  have hc : Integrable C.f P.μ := Integrable.of_bound C.f.continuous.aestronglyMeasurable 1 (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (C.bound z).1]
    exact (C.bound z).2)
  have hc' : Integrable C.f (P.μ.map star) := by rwa [P.conjugation]
  have hh : Integrable (fun z => C.f (star z)) P.μ := hc'.comp_measurable continuous_star.measurable
  have he := integral_mono_ae (hc.add hh) hi (total_paired A φ e y π C W h)
  change (∫ z, C.f z + C.f (star z) ∂P.μ) ≤ _ at he
  rw [integral_add hc hh,← integral_map (μ:=P.μ) continuous_star.measurable.aemeasurable
    C.f.continuous.aestronglyMeasurable,P.conjugation,← two_mul] at he
  exact he

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments

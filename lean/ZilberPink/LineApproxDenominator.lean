import ZilberPink.LineApproxGenerator
import Mathlib.NumberTheory.Height.NumberField

/-!
# A denominator valid in all finite extensions

Some positive power of the height can be computed
from just the infinite places, using the same element
of the base field after an arbitrary embedding.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open NumberField
open scoped NumberField

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

omit [NumberField K] in
private theorem finite_le (w : FinitePlace F) (σ : K →+* F) (x : 𝓞 K) : w (σ x) ≤ 1 := by
  rw [← w.norm_embedding_eq]
  have hx : IsIntegral ℤ (σ x) := IsIntegral.map σ.toIntAlgHom x.property
  let y : 𝓞 F := ⟨σ x,hx⟩
  exact FinitePlace.norm_le_one F w.maximalIdeal y

omit [NumberField K] in
private theorem finite_value (w : FinitePlace F) (σ : K →+* F) (x y c : 𝓞 K) {m : ℕ}
    (hc : (Ideal.span {x,y})^m = Ideal.span {c}) :
    w (σ c) = (max (w (σ x)) (w (σ y)))^m := by
  let g := σ.comp (algebraMap (𝓞 K) K)
  let v := w.val
  apply value_generator (fun t => v (g t)) _ _ _ _ hc
  · intro a b
    simp only [map_mul]
  · intro a b
    simp only [map_add]
    exact w.add_le _ _
  · intro a
    exact ⟨v.nonneg _,finite_le w σ a⟩
  · intro a
    simp only [map_pow]

theorem exists_denominator (z : K) :
    ∃ (m : ℕ) (c : K), 0 < m ∧ c ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (σ : K →+* F) (w : FinitePlace F),
        w (σ c) = max (w ((σ z)^m)) 1 := by
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
  have hy' : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
  let I := Ideal.span {x,y}
  have hI : I ≠ 0 := by
    have h : y ∈ I := Ideal.subset_span (by simp)
    intro he
    rw [he] at h
    exact hy' h
  obtain ⟨m,c,hm,hc⟩ := exists_generator I hI
  have hn : c ≠ 0 := by
    intro he
    rw [he,Ideal.span_singleton_zero] at hc
    exact pow_ne_zero m hI hc
  have hc' : (c:K) ≠ 0 := by exact_mod_cast hn
  have hy'' : (y:K) ≠ 0 := by exact_mod_cast hy'
  refine ⟨m,(c:K)/(y:K)^m,hm,div_ne_zero hc' (pow_ne_zero m hy''),?_⟩
  intro F hF hnF σ w
  have h := finite_value w σ x y c hc
  let v := w.val
  change v (σ ((c:K)/(y:K)^m)) = max (v (σ ((x:K)/(y:K)) ^ m)) 1
  change v (σ c) = (max (v (σ x)) (v (σ y)))^m at h
  have hv : 0 < v (σ y)^m := pow_pos (v.pos ((_root_.map_ne_zero σ).mpr hy'')) _
  simp only [map_div₀,map_pow,div_pow,h]
  rcases le_total (v (σ x)) (v (σ y)) with he|he
  · rw [max_eq_right he,div_self hv.ne',max_eq_right]
    exact (div_le_one hv).mpr (pow_le_pow_left₀ (v.nonneg _) he _)
  · rw [max_eq_left he,max_eq_left]
    exact (one_le_div hv).mpr (pow_le_pow_left₀ (v.nonneg _) he _)

end
end ZilberPink.Precision.LineApprox

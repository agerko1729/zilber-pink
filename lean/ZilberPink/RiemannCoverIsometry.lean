import ZilberPink.RiemannCoverTest

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

def pairing (f : tests A) : tests A →ₗ[ℂ] ℂ :=
  (innerSL ℂ (lp A ⟨star f.val,test_star f.property⟩)).toLinearMap.comp (lp A)

theorem pairing_eq (f g : tests A) : pairing f g = ∫ x, f.val x * g.val x ∂A.area := by
  change inner ℂ (lp A _) (lp A g) = _
  rw [inner_lp]
  simp only [Pi.star_apply,star_star]

theorem pairing_times (hf : Field A f) (g h : tests A) :
    pairing g (times hf h) = pairing (times hf g) h := by
  rw [pairing_eq,pairing_eq]
  exact integral_congr_ae (.of_forall fun x => by
    change g.val x * (f x * h.val x) = (f x * g.val x) * h.val x
    ring)

theorem pairing_le (f g : tests A) :
    ‖pairing f g‖ ≤ ‖lp A ⟨star f.val,test_star f.property⟩‖ * ‖lp A g‖ :=
  norm_inner_le_norm (𝕜 := ℂ) (lp A ⟨star f.val,test_star f.property⟩) (lp A g)

theorem pairing_parts (v : ℂ × ℂ) (f g : tests A) :
    pairing (diff A v f) g + pairing f (diff A v g) = 0 := by
  have he := integral_W v (test_mul f.property.1 g.property)
  rw [W_mul v f.property.1 g.property.1] at he
  change (∫ x, (W A v f.val * g.val) x + (f.val * W A v g.val) x ∂A.area) = 0 at he
  rw [integral_add (integrable_test (test_mul (f.property.1.W v) g.property))
    (integrable_test (test_mul f.property.1 (test_W v g.property)))] at he
  rw [pairing_eq,pairing_eq]
  exact he

theorem norm_diff (v : ℂ × ℂ) (f : tests A) :
    ‖lp A (diff A v f)‖ = ‖lp A (diff A (Dirichlet.bar v) f)‖ := by
  let g : tests A := ⟨star f.val,test_star f.property⟩
  have he (u : ℂ × ℂ) : inner ℂ (lp A (diff A u f)) (lp A (diff A u f)) =
      -pairing g (diff A (Dirichlet.bar u) (diff A u f)) := by
    rw [← eq_neg_of_add_eq_zero_left (pairing_parts (Dirichlet.bar u) g (diff A u f)),
      inner_lp,pairing_eq]
    change _ = ∫ x, W A (Dirichlet.bar u) (star f.val) x * W A u f.val x ∂A.area
    rw [W_star _ f.property.1,Dirichlet.bar_bar]
    rfl
  have hc : diff A (Dirichlet.bar v) (diff A v f) = diff A v (diff A (Dirichlet.bar v) f) :=
    Subtype.ext (W_comm _ _ f.property.1)
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ),he,he,Dirichlet.bar_bar,hc]

def weighted (A : PlaneAtlas Ω) : tests A →ₗ[ℂ] (Lp ℂ 2 A.area × Lp ℂ 2 A.area) :=
  (lp A).prod ((lp A).comp (times (Field.proj A)))

theorem pairing_estimate (β : tests A) :
    ∃ C : ℝ, ∀ f : tests A, ‖pairing β f‖ ≤ C * ‖weighted A (diff A plus f)‖ := by
  let Z := times (Field.proj A)
  let B (b : tests A) := ‖lp A ⟨star b.val,test_star b.property⟩‖
  refine ⟨B β + B (Z β),fun f => ?_⟩
  have hn (g : tests A) : ‖lp A (diff A minus g)‖ = ‖lp A (diff A plus g)‖ := (norm_diff plus g).symm
  have hp : diff A plus (Z f) = Z (diff A plus f) := by
    apply Subtype.ext
    change W A plus (A.proj * f.val) = _
    rw [W_mul _ (Field.proj A) f.property.1,W_plus_proj,zero_mul,zero_add]
    rfl
  have hm : diff A minus (Z f) = (2:ℂ) • f + Z (diff A minus f) := by
    apply Subtype.ext
    change W A minus (A.proj * f.val) = _
    rw [W_mul _ (Field.proj A) f.property.1,W_minus_proj]
    rfl
  have he : (2:ℂ) * pairing β f = pairing β (diff A minus (Z f)) - pairing (Z β) (diff A minus f) := by
    rw [hm,map_add,map_smul,show pairing β (Z (diff A minus f)) = _ from pairing_times (Field.proj A) β _]
    exact (add_sub_cancel_right _ _).symm
  have h := (norm_sub_le (pairing β (diff A minus (Z f))) (pairing (Z β) (diff A minus f))).trans
    (add_le_add (pairing_le _ _) (pairing_le _ _))
  rw [← he,norm_mul,hn,hn,hp] at h
  have h₁ := norm_fst_le (weighted A (diff A plus f))
  have h₂ := norm_snd_le (weighted A (diff A plus f))
  have hb : 2 * ‖pairing β f‖ ≤ (B β + B (Z β)) * ‖weighted A (diff A plus f)‖ := by
    rw [add_mul,← show ‖(2:ℂ)‖ = 2 by norm_num]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
  linarith [norm_nonneg (pairing β f)]

end
end ZilberPink.RiemannCover

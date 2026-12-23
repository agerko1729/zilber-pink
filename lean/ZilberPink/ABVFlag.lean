import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Complex.Basic
import ZilberPink.ABVRight
import ZilberPink.ABVIntrinsic

/-!
# Split-torus description of the quotient filtration

Right translation by one positive real split-torus
parameter greater than one separates all first Hodge
indices. The statement also applies to the mixed
collection of tensor degrees in the padded model.
-/

/-!
## Eigenspaces from a spanning family

The generators may have linear relations or vanish.
Each eigenspace is still spanned by the generators
with the corresponding eigenvalue.
-/

namespace ZilberPink.Coordinates.Jets

open Set Submodule

variable {I E : Type} [AddCommGroup E] [Module ℂ E]

theorem eigenspace_span (v : I → E) (F : Module.End ℂ E) (l : I → ℂ)
    (hv : span ℂ (range v) = ⊤) (hF : ∀ i, F (v i) = l i • v i) (μ : ℂ) :
    F.eigenspace μ = span ℂ (v '' {i | l i = μ}) := by
  let U := span ℂ (v '' {i | l i = μ})
  let W := ⨆ (b : ℂ) (_ : b ≠ μ), F.eigenspace b
  have hi (i) : v i ∈ F.eigenspace (l i) := Module.End.mem_eigenspace_iff.mpr (hF i)
  have hu : U ≤ F.eigenspace μ := by
    apply span_le.mpr
    rintro _ ⟨i,h,rfl⟩
    exact h ▸ hi i
  have ht : ⊤ ≤ U ⊔ W := by
    rw [← hv,span_le]
    rintro _ ⟨i,rfl⟩
    by_cases h : l i = μ
    · exact (le_sup_left : U ≤ U ⊔ W) (subset_span ⟨i,h,rfl⟩)
    exact (le_sup_right : W ≤ U ⊔ W) ((le_iSup₂ (f := fun b (_ : b ≠ μ) => F.eigenspace b) (l i) h) (hi i))
  refine le_antisymm (fun x hx => ?_) hu
  obtain ⟨u,hu',w,hw,he⟩ := mem_sup.mp (ht (mem_top : x ∈ ⊤))
  have he' : w ∈ F.eigenspace μ := by
    rw [← he] at hx
    simpa using (F.eigenspace μ).sub_mem hx (hu hu')
  have hz : w = 0 := (F.eigenspaces_iSupIndep μ).le_bot ⟨he',hw⟩
  rw [← he,hz,add_zero]
  exact hu'

end ZilberPink.Coordinates.Jets

/-! ## Eigenspaces of the split torus -/

namespace ZilberPink.Coordinates.Jets

open Set Tensor Submodule
noncomputable section

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G) (d : ℕ)
    {w : ℤ} {a : Fin r → ℤ} {B : Mat r} (hB : B.det ≠ 0) (ht : pointGroup w a B ⊆ G)

def firstPiece (G : Set (Mat r)) (a : Fin r → ℤ) (B : Mat r) (d : ℕ) (q : ℤ) :
    Submodule ℂ (groupPolynomials G d) :=
  span ℂ ((fun i => flagMap G B d (Pi.single i 1)) '' {i | firstIndex a i = q})

private theorem character_injective {u : ℝ} (hu : 1 < u) : Function.Injective (fun p : ℤ => (u:ℂ)^p) := by
  intro p q he
  apply (zpow_right_strictMono₀ hu).injective
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_zpow] using he)

theorem firstTranslation_eigenspace {u : ℝ} (hu : 1 < u) (q : ℤ) :
    (firstTranslation hG d hB ht (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne')).eigenspace ((u:ℂ)^q) =
      firstPiece G a B d q := by
  let v := fun i => flagMap G B d (Pi.single i 1)
  have hv : span ℂ (range v) = ⊤ := by
    apply top_unique
    rw [← dormant_low G a B (d := d) hB le_rfl]
    exact span_mono (image_subset_range _ _)
  have hn := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne'
  rw [eigenspace_span v _ _ hv (firstTranslation_column hG d hB ht hn)]
  simp only [(character_injective hu).eq_iff]
  rfl

theorem dormant_eq_firstPiece (p : ℤ) :
    dormant G a B d p = ⨆ (q : ℤ) (_ : p ≤ q), firstPiece G a B d q := by
  let W := firstPiece G a B d
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change p ≤ firstIndex a i at hi
    have h : W (firstIndex a i) ≤ ⨆ (q : ℤ) (_ : p ≤ q), W q := le_iSup₂ (f := fun q (_ : p ≤ q) => W q) _ hi
    exact h (subset_span ⟨i,rfl,rfl⟩)
  refine iSup₂_le fun q hq => span_mono (image_mono ?_)
  exact fun i hi => hq.trans_eq hi.symm

include hB in
theorem firstPiece_total : ⨆ q, firstPiece G a B d q = ⊤ := by
  apply top_unique
  rw [← dormant_low G a B (d := d) hB le_rfl,dormant_eq_firstPiece]
  exact iSup₂_le fun q _ => le_iSup _ q

include hG hB ht in
theorem firstPiece_independent : iSupIndep (firstPiece G a B d) := by
  let F := firstTranslation hG d hB ht (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero 1))
  let e := fun q : ℤ => (Real.exp 1 : ℂ)^q
  have he : firstPiece G a B d = F.eigenspace ∘ e := funext fun q =>
    (firstTranslation_eigenspace hG d hB ht (Real.one_lt_exp_iff.mpr zero_lt_one) q).symm
  rw [he]
  exact F.eigenspaces_iSupIndep.comp (character_injective (Real.one_lt_exp_iff.mpr zero_lt_one))

theorem dormant_eq_eigenspaces {u : ℝ} (hu : 1 < u) (p : ℤ) :
    dormant G a B d p = ⨆ (q : ℤ) (_ : p ≤ q),
      (firstTranslation hG d hB ht (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne')).eigenspace ((u:ℂ)^q) := by
  simp_rw [firstTranslation_eigenspace hG d hB ht hu,dormant_eq_firstPiece]

theorem dormant_eq_exp_eigenspaces (p : ℤ) :
    dormant G a B d p = ⨆ (q : ℤ) (_ : p ≤ q),
      (firstTranslation hG d hB ht (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero 1))).eigenspace ((Real.exp 1:ℂ)^q) :=
  dormant_eq_eigenspaces hG d hB ht (Real.one_lt_exp_iff.mpr zero_lt_one) p

end
end ZilberPink.Coordinates.Jets

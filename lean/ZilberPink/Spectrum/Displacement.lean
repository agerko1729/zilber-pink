import ZilberPink.Spectrum.GeometricBounds
import ZilberPink.ThermalMean

/-!
# Displacing the ordinary wires of a matrix presentation

True labels are flags. The ordinary hub moves right and the
ordinary leaves move left. Translating back by the displacement
restores the leaves and moves the hub by twice that amount.
-/

namespace ZilberPink.Spectrum.Placement
open Thermal Thermal.Matrices Tensor
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {K : Type*} [Field K] [NumberField K]
  {W : Config ℂ → ℝ} (F : ModularFamily K W)
  (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  (h : κ → ℝ)

def displaced (a g : ℝ) (i : Bool × Option κ) : ℂ :=
  (plane h).site a i.2 + if i.1 then 0 else if i.2.isNone then (g:ℂ) else -(g:ℂ)

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] in
theorem dist_displaced (a g : ℝ) (hg : 0 ≤ g) (i : Bool × Option κ) :
    dist (displaced h a g i) ((plane h).site a i.2) = if i.1 then 0 else g := by
  rcases i with ⟨_|_, _|j⟩ <;>
    simp [displaced, dist_eq_norm, abs_of_nonneg hg]

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] in
theorem dist_restored (a g : ℝ) (hg : 0 ≤ g) (i : Bool × Option κ) :
    dist ((plane h).site (a+2*g) i.2) (displaced h a g i + (g:ℂ)) = if i.1 then g else 0 := by
  have h₁ : ((a+2*g:ℝ):ℂ) - ((a:ℂ)+g+g) = 0 := by push_cast; ring
  have h₂ : ((a+2*g:ℝ):ℂ) - ((a:ℂ)+g) = g := by push_cast; ring
  rcases i with ⟨_|_, _|j⟩
  · rw [dist_eq_norm]
    change ‖((a+2*g:ℝ):ℂ) - ((a:ℂ)+g+g)‖ = 0
    rw [h₁, norm_zero]
  · simp [displaced, site]
  · rw [dist_eq_norm]
    change ‖((a+2*g:ℝ):ℂ) - ((a:ℂ)+0+g)‖ = g
    rw [add_zero, h₂, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
  · simp [displaced, site, dist_eq_norm, abs_of_nonneg hg]

end
end ZilberPink.Spectrum.Placement

/-! ## Both geometric margin estimates on the displaced count sectors -/

namespace ZilberPink.Spectrum.Placement
open Thermal Thermal.Matrices Tensor
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {K : Type*} [Field K] [NumberField K]
  {W : Config ℂ → ℝ} (F : ModularFamily K W)
  (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  (h : κ → ℝ)
variable {q d l : ℕ} (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  (e : (∀ i, D i) ≃ Fin d) (T : Matrix (Index q d) (Index l d) K)
  (σ : K →+* ℂ) (P : Pivots (T.map σ))

def shifted (a g : ℝ) (i : Slice (T.map σ)) :=
  F.prices (Config.of (displaced h a g)) (ofRaw (Raw.splitCloud D e T i.x)) / i.p

omit [∀ i, Nonempty (D i)] in
private theorem collapsed (a : ℝ) (i : Slice (T.map σ)) :
    F.prices (Config.of ((plane h).site a ∘ Prod.snd)) (ofRaw (Raw.splitCloud D e T i.x)) =
      (plane h).value F D e T σ a i * i.p := by
  rw [value, div_mul_cancel₀ _ i.real_pos.ne', ← Raw.place_splitCloud]
  exact F.compatible (Config.of ((plane h).site a ∘ (Prod.snd : Bool × Option κ → Option κ)))
    ((plane h).config a) Prod.snd rfl _

include hW hd in
theorem margin_nonnegative (a g : ℝ) (hg : 0 ≤ g) (i : Slice (T.map σ)) :
    shifted F h D e T σ a g i ≤ (plane h).value F D e T σ a i + 2*g*Real.log d := by
  let R := Raw.splitCloud D e T i.x
  have ht := F.transport hW R (displaced h a g) ((plane h).site a ∘ Prod.snd)
  rw [collapsed] at ht
  simp only [hd, Function.comp_apply, dist_displaced h a g hg, Fintype.sum_prod_type,
    Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero,
    zero_add, Fintype.sum_option] at ht
  have hu := le_of_abs_le ht
  change _ - _ ≤ g*Real.log (Fintype.card (Word i.p d)) +
    ∑ j, g*Real.log (Fintype.card (Fin i.p → D j)) at hu
  simp only [Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    ← Finset.mul_sum, cloud_log_dim D e] at hu
  apply (div_le_iff₀ i.real_pos).mpr
  exact (sub_le_iff_le_add'.mp hu).trans_eq (by ring)

def flagCost (κ : Type) [Fintype κ] (q l : ℕ) := Real.log q + Fintype.card κ * Real.log l

include hW hd in
omit [∀ i, Nonempty (D i)] in
theorem margin_flags (a g : ℝ) (hg : 0 ≤ g) (i : Slice (T.map σ)) :
    (plane h).value F D e T σ (a+2*g) i ≤ shifted F h D e T σ a g i + g * flagCost κ q l := by
  let R := Raw.splitCloud D e T i.x
  have ht := F.transport hW R ((plane h).site (a+2*g) ∘ Prod.snd)
    (fun j => displaced h a g j + (g:ℂ))
  have he : F.prices (Config.of (fun j => displaced h a g j + (g:ℂ))) (ofRaw R) =
      shifted F h D e T σ a g i * i.p := by
    rw [shifted, div_mul_cancel₀ _ i.real_pos.ne']
    exact F.translate hW hd (Config.of (displaced h a g)) (ofRaw R) (g:ℂ)
  rw [collapsed, he] at ht
  simp only [hd, Function.comp_apply, dist_restored h a g hg, Fintype.sum_prod_type,
    Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero,
    add_zero, Fintype.sum_option] at ht
  have hu := le_of_abs_le ht
  change _ - _ ≤ g*Real.log (Fintype.card (Word i.p q)) +
    ∑ _j : κ, g*Real.log (Fintype.card (Word i.p l)) at hu
  simp only [Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_right _ i.real_pos
  exact (sub_le_iff_le_add'.mp hu).trans_eq (by unfold flagCost; ring)

end
end ZilberPink.Spectrum.Placement

/-!
## Matrix prices from a plane family and local data

The geometric prices are those of the unscored sector and its
displacement, per copy. Applying `Thermal.Matrices.Prices.mean_absolute`
also requires a probability law, measured boxes and local hub bounds.
-/

namespace ZilberPink.Spectrum.Placement
open Thermal Thermal.Matrices MeasureTheory
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
  {q d l : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def prices (F : ModularFamily K W) (hW : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b) (h : κ → ℝ)
    (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (e : (∀ i, D i) ≃ Fin d) (T : Matrix (Index q d) (Index l d) K)
    (σ : K →+* ℂ) (P : Pivots (T.map σ)) (s : Fin l → ℝ) (τ : ℝ) (hτ : 0 < τ)
    (μ : Measure Ω) (emb : Ω → ℂ ≃+* ℂ) (b : Ω → ℝ) (B : ℝ)
    (ib : Integrable b μ) (hb : ∀ z, 0 ≤ b z) (hB : 0 ≤ B)
    (op : ∀ z v, ∑ i, ‖((T.map σ).map (emb z)).mulVec v i‖^2 ≤
      (Real.exp (b z))^2 * ∑ j, ‖v j‖^2)
    (arch : ℝ → Ω → LocalPrice q d l τ) (fin : ℝ → Slice (T.map σ) → ℝ)
    (ia : ∀ a, 0 < a → ∀ i : Slice (T.map σ),
      Integrable (fun z => (arch a z).value i.p (sector ((T.map σ).map (emb z)) i.x)) μ)
    (iscore : ∀ a, 0 < a → Integrable (fun z => (arch a z).scoredValue ((T.map σ).map (emb z)) s) μ)
    (ha : ∀ a, 0 < a → ∀ (i : Slice (T.map σ)) z,
      (arch a z).value i.p (sector ((T.map σ).map (emb z)) i.x) ≤
        i.p * (plane h).value F D e T σ a i + τ * Real.log (frobenius (sector ((T.map σ).map (emb z)) i.x)))
    (hf : ∀ a, 0 < a → ∀ i, fin a i ≤ (plane h).value F D e T σ a i + τ*B) :
    Matrices.Prices μ (T.map σ) where
  pivots := P
  emb := emb
  s := s
  low := sInf (Set.range (s ∘ P.label))
  score_low i := csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self i)
  tau := τ
  tau_pos := hτ
  flags := flagCost κ q l
  flags_pos := add_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  H := (plane h).value F D e T σ
  W := shifted F h D e T σ
  hub := (plane h).value_hub F hW hd D e T σ P
  upper a _ := (plane h).value_upper F hW hd D e T σ P a s
  pivot := (plane h).value_pivot F hW hd D e T σ P
  translate a _ g hg := margin_flags F hW hd h D e T σ a g hg.le
  b := b
  finBudget := B
  int_b := ib
  b_pos := hb
  fin_pos := hB
  operator := op
  arch := arch
  fin := fin
  int_arch := ia
  int_scored := iscore
  arch_bound := ha
  fin_bound := hf

end
end ZilberPink.Spectrum.Placement

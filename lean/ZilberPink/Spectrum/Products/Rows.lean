import Mathlib.LinearAlgebra.Matrix.Kronecker
import ZilberPink.Spectrum.Reference.Catalogue

/-!
# Tensoring row arrays at the same cloud sites

Keep the choice of local functional and every placement fixed.
The tensor product pairs the two alphabets site by site.
See OpenAI, *Adelic comparison for tensors and Hodge filtrations*, §B4.
-/

namespace ZilberPink.Spectrum.Presentation
variable {κ I V W : Type} {D E : κ → Type}

def productRows (A : Matrix I (∀ j, D j) ℂ) (G : Matrix W (∀ j, E j) ℂ) :
    Matrix (I × W) (∀ j, D j × E j) ℂ :=
  fun r x => A r.1 (fun j => (x j).1) * G r.2 (fun j => (x j).2)

def tensorRows (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) (G : Matrix W (∀ j, E j) ℂ) :
    Matrix ((I × W) ⊕ (V × W)) (∀ j, D j × E j) ℂ :=
  (productRows A G).submatrix (Equiv.sumProdDistrib I V W).symm id

end ZilberPink.Spectrum.Presentation

/-!
## Independence of the product rows
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix
open scoped Kronecker
variable {κ I V W X Y : Type} [Fintype I] [Fintype V] [Fintype W] [Fintype X] [Fintype Y]

theorem Full.kronecker {A : Matrix I X ℂ} {G : Matrix W Y ℂ}
    (hA : Full A) (hG : Full G) : Full (A ⊗ₖ G) := by
  classical
  obtain ⟨B,hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp ((full_iff_surjective A).mp hA)
  obtain ⟨H,hH⟩ := mulVec_surjective_iff_exists_right_inverse.mp ((full_iff_surjective G).mp hG)
  rw [full_iff_surjective,mulVec_surjective_iff_exists_right_inverse]
  refine ⟨B ⊗ₖ H, ?_⟩
  rw [← mul_kronecker_mul,hB,hH,one_kronecker_one]

variable [Fintype κ] [DecidableEq κ] {D E : κ → Type} [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

theorem Full.productRows {A : Matrix I (∀ j, D j) ℂ} {G : Matrix W (∀ j, E j) ℂ}
    (hA : Full A) (hG : Full G) : Full (Presentation.productRows A G) := by
  change ((A ⊗ₖ G).submatrix (Equiv.refl _) (Equiv.arrowProdEquivProdArrow κ D E)).rank = _
  rw [rank_submatrix]
  exact hA.kronecker hG

theorem Full.tensorRows {A : Matrix (I ⊕ V) (∀ j, D j) ℂ} {G : Matrix W (∀ j, E j) ℂ}
    (hA : Full A) (hG : Full G) : Full (Presentation.tensorRows A G) :=
  (hA.productRows hG).submatrix (Equiv.sumProdDistrib I V W).symm.injective

end ZilberPink.Spectrum.Presentation

/-!
## Tensoring with fixed full rows

Hub log volumes add on products of nonempty full row systems.
Subtracting the equation rows gives a dimension-weighted identity
for presentations, also when one of the row types is empty.
See §B4 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Filter Presentation
open scoped Topology
noncomputable section

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {Z : Config ℂ → ℝ} {F : ModularFamily K Z} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ Z C)
    (hd : ∀ a b, Z (Config.pair a b) = dist a b)
    {κ I V W : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype V] [Fintype W] (h : κ → ℝ) (v : InfinitePlace K)
    {D E : κ → Type} [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

local notation "Y" => (fun j => D j × E j)
local notation "vol" => U.hubVolume ht hw (Placement.plane h) v
local notation "L" => U.hubLog ht hw (Placement.plane h) v
include hd

theorem product_volume [Nonempty I] [Nonempty W] (A : Matrix I (∀ j, D j) ℂ)
    (G : Matrix W (∀ j, E j) ℂ) (hA : Full A) (hG : Full G) :
    vol (Raw.rows Y (productRows A G)) = vol (Raw.rows D A) + vol (Raw.rows E G) := by
  have he : (Raw.rows Y (productRows A G)).Relabel ((Raw.rows D A).times (Raw.rows E G)) :=
    ⟨Option.rec (Equiv.refl _) (fun _ => Equiv.refl _), fun _ => rfl⟩
  have hx := Raw.rows_ne_of_rank D A hA
  have hy := Raw.rows_ne_of_rank E G hG
  have hl : L (Raw.rows Y (productRows A G)) = fun a => L (Raw.rows D A) a + L (Raw.rows E G) a := by
    funext a
    unfold hubLog
    rw [U.complex_relabel ht hw _ v he, U.complex_times,
      Real.log_mul (U.complex_pos ht hw _ v hx).ne' (U.complex_pos ht hw _ v hy).ne']
    change _ - _ * Real.log (Fintype.card (I × W)) =
      _ - _ * Real.log (Fintype.card I) + (_ - _ * Real.log (Fintype.card W))
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring
  have ha := U.fullRank_limit ht hw hd h v _ hx ((Raw.rows_hubRank D A).trans hA)
  have hg := U.fullRank_limit ht hw hd h v _ hy ((Raw.rows_hubRank E G).trans hG)
  exact (hl.symm ▸ ha.add hg).limUnder_eq

private theorem weighted_product (A : Matrix I (∀ j, D j) ℂ) (G : Matrix W (∀ j, E j) ℂ)
    (hA : Full A) (hG : Full G) :
    (Fintype.card (I × W) : ℝ) * vol (Raw.rows Y (productRows A G)) =
      Fintype.card (I × W) * (vol (Raw.rows D A) + vol (Raw.rows E G)) := by
  rcases isEmpty_or_nonempty (I × W) with he | ⟨i,w⟩
  · haveI := he
    simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
  haveI : Nonempty I := ⟨i⟩
  haveI : Nonempty W := ⟨w⟩
  rw [U.product_volume ht hw hd h v A G hA hG]

theorem tensor_volume (A : Matrix (I ⊕ V) (∀ j, D j) ℂ)
    (G : Matrix W (∀ j, E j) ℂ) (hA : Full A) (hG : Full G) :
    U.ppVolume ht hw h v Y (tensorRows A G) =
      Fintype.card W * U.ppVolume ht hw h v D A +
        Fintype.card V * (Fintype.card W * vol (Raw.rows E G)) := by
  have he : equations (tensorRows A G) = productRows (equations A) G := by
    ext ⟨i,w⟩ j
    rfl
  change (Fintype.card ((I × W) ⊕ (V × W)) : ℝ) * vol (Raw.rows Y (tensorRows A G)) -
    Fintype.card (I × W) * vol (Raw.rows Y (equations (tensorRows A G))) =
      Fintype.card W * (Fintype.card (I ⊕ V) * vol (Raw.rows D A) -
        Fintype.card I * vol (Raw.rows D (equations A))) + _
  rw [he, tensorRows, U.hubVolume_rows_submatrix, ← Fintype.card_congr (Equiv.sumProdDistrib I V W),
    weighted_product U ht hw hd h v A G hA hG,
    weighted_product U ht hw hd h v (equations A) G hA.equations hG]
  simp only [Fintype.card_prod, Fintype.card_sum, Nat.cast_add, Nat.cast_mul]
  ring

end
end ZilberPink.Spectrum.Adelic.Evaluation

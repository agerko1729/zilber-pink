import ZilberPink.PeriodSymmetryGroup

/-!
# Encoding a marked isometry by one integral tensor of uniformly bounded norm
-/

namespace ZilberPink.Coordinates.PeriodSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Tensor
variable {B : Mat r}

theorem bounded_word (hn : Q.det ≠ 0) :
    ∃ K : ℕ, ∀ (e : RationalChange r), e ∈ isometries Q → e.integral →
      ∃ v : Word r 2 1 → ℂ, IntegralVec v ∧ (pair 2 1 Q v v).re ≤ K ∧
        ∀ (w : ℤ) (a : Fin r → ℤ) (B : Mat r), Polarized w a Q B →
          (Balanced w a B v ↔ Fixes a B e) := by
  obtain ⟨K,hK⟩ := exists_commutation_word hn
  refine ⟨K,fun e he hi => ?_⟩
  obtain ⟨v,hv,hm,h⟩ := hK (fun _ => e.l) (fun _ => hi.1) (fun _ => he)
  refine ⟨v,hv,hm,fun w a B hB => ?_⟩
  rw [h w a B hB,fixes_iff hB he]
  exact ⟨fun h T ht => h T ht (fun _ => none),fun h T ht _ => h T ht⟩

theorem Fixes.conjugate {B C : Mat r} {e f : RationalChange r} (h : Fixes a B e)
    (hf : ∀ p, f.l.mulVec '' step a B p = step a C p) : Fixes a C (f * e * f⁻¹) := by
  intro p
  have he : (f * e * f⁻¹).l * f.l = f.l * e.l := by
    rw [← RationalChange.mul_l,inv_mul_cancel_right,RationalChange.mul_l]
  rw [← hf,← image_comp]
  have ht : (f * e * f⁻¹).l.mulVec ∘ f.l.mulVec = f.l.mulVec ∘ e.l.mulVec := by
    funext v
    simp only [Function.comp_apply,mulVec_mulVec,he]
  rw [ht,image_comp,h p]
end
end ZilberPink.Coordinates.PeriodSymmetry

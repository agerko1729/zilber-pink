import ZilberPink.FineDegree
import ZilberPink.FineHeight

/-!
# Polynomial lifting cost relative to any coefficient field
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

namespace MaximalSystem

def RelativeLift (a : ℕ) (j : Fin (dimension N.s) ↪ Fin n) (R : ℝ) (b : ℕ) : Prop :=
  ∀ (E : CoeffField) [NumberField E] (y : Vec n),
    y ∈ PrimeChart.locus (N.prime a) → y ∘ j ∈ ball (x a ∘ j) R → (∀ i, y (j i) ∈ E) →
    ∃ (J : CoeffField) (_ : NumberField J), E ≤ J ∧ (∀ i, y i ∈ J) ∧
      Module.finrank ℚ J ≤ Module.finrank ℚ E * b ∧
      ∀ (E' : CoeffField) [NumberField E'], J ≤ E' → ∀ (v : Fin n → E'), algebraMap E' ℂ ∘ v = y →
        ∀ H, (∀ i, HeightLE (v (j i)) H) → ∀ i, HeightLE (v i) (b*(1+H))

variable {κ : ℝ} {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ)

include hu hm hj hκ

theorem exists_relativeLift :
    ∃ b : ℕ → ℕ, Subpower L b u ∧ ∀ᶠ a in (L : Filter ℕ), N.RelativeLift a j (fineRadius u κ a) (b a) := by
  choose p hp he using N.fine_relation hu hm hj hκ
  obtain ⟨b,hb,h⟩ := exists_common_budget (p := fun a i => p i a) hu.2 hp
  let c := fun a => liftCost (dimension N.s) (b a)
  refine ⟨fun a => max (b a*b a^n) (c a),(hb.mul (hb.pow n)).max (subpower_liftCost hu.2 hb _),?_⟩
  filter_upwards [h,eventually_all.mpr he] with a h he E fE y hy ht hE
  letI := fE
  obtain ⟨K,fK,D,hk,hd,hd',hp⟩ := h
  letI := fK
  let A := E ⊔ K
  have : NumberField A := NumberField.of_module_finite ℚ A
  obtain ⟨J,fJ,hJ,hy',hb⟩ := field_of_specializations (L := A) (t := y ∘ j) (y := y)
    hd hd' hp le_sup_right (fun i => (show E ≤ A from le_sup_left) (hE i)) (fun i => ⟨(he i).1 _ ht,(he i).2 _ hy⟩)
  refine ⟨J,fJ,le_sup_left.trans hJ,hy',?_,?_⟩
  · calc
      _ ≤ Module.finrank ℚ A * b a^n := hb
      _ ≤ (Module.finrank ℚ E * b a) * b a^n := Nat.mul_le_mul_right _
        ((IntermediateField.finrank_sup_le E K).trans (Nat.mul_le_mul_left _ hk))
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (le_max_left _ _)
  intro E' fE' hle v hv H hH i
  letI := fE'
  rw [← hv] at hy ht
  have hb := heightLE_specialization (p := p i a) (t := v ∘ j) (hp i).1 hd hd' (hp i).2
    (le_sup_right.trans (hJ.trans hle)) hH ((he i).1 _ ht) ((he i).2 _ hy)
  exact hb.mono (Nat.mul_le_mul_right (1+H) (le_max_right _ _))

end MaximalSystem
end
end ZilberPink.Precision.Locus

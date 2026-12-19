import ZilberPink.GOTransport
import ZilberPink.PeriodExchangeConjugate
import ZilberPink.PeriodExchangePresentation
import ZilberPink.PeriodSymmetryClosed
import ZilberPink.MTDirectSum

/-!
# The two pullbacks in a common marking
-/

namespace ZilberPink.Coordinates.PeriodSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Variation HodgeSum
variable {T X : Type} [TopologicalSpace T] [TopologicalSpace X] [IrreducibleSpace X]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {V : Variation M r}
    {z : X} {Γ : Subgroup (RationalChange r)} {hΓ : V.monodromyGroup z ≤ Γ}

variable {f g : T → X} (hf : N.RegularInCharts M f) (hg : N.RegularInCharts M g)

def joint (V : Variation M r) : Variation N (r+r) := (V.pullback hf).directSum (V.pullback hg) rfl

theorem Marked.joint_stable (h : Marked V hΓ) : stable (joint hf hg V) (exchanges Γ) := by
  intro i j x hi hj
  apply exchange_stable (b := V.transition hi.1 hj.1) (c := V.transition hi.2 hj.2) _
    (h.overlap hi.1 hj.1) (h.overlap hi.2 hj.2)
  exact block_map _ _ (Int.castRingHom ℂ)

theorem Marked.locus_eq (h : Marked V hΓ) :
    {t | V.chosenPeriodMap hΓ (f t) = V.chosenPeriodMap hΓ (g t)} = locus (joint hf hg V) (exchanges Γ) := by
  ext x
  have he (i) (hi : x ∈ (joint hf hg V).patch i) :
      V.chosenPeriodMap hΓ (f x) = V.chosenPeriodMap hΓ (g x) ↔
        ∃ e ∈ Γ, Fixes (joint hf hg V).label ((joint hf hg V).H i x) (exchange e) := by
    rw [h.chart hi.1,h.chart hi.2,eq_comm,flagClass_eq_iff]
    apply exists_congr
    intro e
    apply and_congr_right
    intro _
    change (∀ p, step V.label (V.H (f i) (f x)) p = e.l.mulVec '' step V.label (V.H (g i) (g x)) p) ↔
      Fixes (Fin.append V.label V.label) (block (V.H (f i) (f x)) (V.H (g i) (g x))) (exchange e)
    rw [fixes_exchange]
    exact forall_congr' fun _ => eq_comm
  constructor
  · intro hx
    obtain ⟨e,hg',he'⟩ := (he x ((joint hf hg V).covers x)).mp hx
    exact ⟨x,(joint hf hg V).covers x,_,mem_image_of_mem _ hg',he'⟩
  rintro ⟨i,hi,_,⟨e,he',rfl⟩,hx⟩
  exact (he i hi).mpr ⟨e,he',hx⟩
end
end ZilberPink.Coordinates.PeriodSymmetry

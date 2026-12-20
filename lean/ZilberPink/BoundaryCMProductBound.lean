import ZilberPink.BoundaryCMSample
import ZilberPink.BoundaryCMEval

/-!
# A bounded chart and forbidden coordinate slices
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

variable {A : Set (Vec k)} {s : Finset (Fin k)} {j : Fin k}

def AvoidsSlices (A : Set (Vec k)) (s : Finset (Fin k)) (T : Finset (Fin k × ℂ)) : Prop :=
  ∀ t ∈ T, (t.1 ∈ s → t.2 ≠ 0) ∧ ∀ x ∈ chart s A, x t.1 ≠ t.2

abbrev Sample.y (x : Sample A s j) := flip s (jInvariant ∘ x.u)

theorem Sample.mem_chart (x : Sample A s j) : x.y ∈ chart s A := ⟨_,⟨x.mem.2,x.nonzero⟩,rfl⟩

variable (v : ℕ → Sample A s j)

variable (hm : Tendsto (fun n => (v n).m) atTop atTop) {T : Finset (Fin k × ℂ)}
include hm

theorem small_slice (t : Fin k × ℂ) (hb : IsAlgebraic ℚ t.2)
    (hn : t.1 ∈ s → t.2 ≠ 0) (he : ∀ x ∈ chart s A, x t.1 ≠ t.2) :
    Small (fun n => (v n).m) (fun n => (v n).σ (((v n).y t.1 - t.2)⁻¹)) := by
  have hg (n) := he _ (v n).mem_chart
  have hx (n) := (v n).mem.1 t.1
  have hi (n) := (v n).bound t.1
  by_cases ht : t.1 ∈ s
  · simp only [Sample.y,flip,ht,if_true,comp_apply] at hg ⊢
    exact Small.flipped hm _ hb (hn ht) hx hi (fun n => (v n).nonzero t.1 ht) hg
  simp only [Sample.y,flip,ht,if_false,comp_apply] at hg ⊢
  exact Small.inverse hm _ hb hx hi hg

theorem small_product (hb : ∀ t ∈ T, IsAlgebraic ℚ t.2) (ha : AvoidsSlices A s T) (d : ℕ) :
    Small (fun n => (v n).m) (fun n => (v n).σ (((∏ t ∈ T, ((v n).y t.1 - t.2))^d)⁻¹)) := by
  simp only [←inv_pow,←Finset.prod_inv_distrib,map_pow,map_prod]
  exact (Small.prod hm T _ (fun t ht => small_slice v hm t (hb t ht) (ha t ht).1 (ha t ht).2)).pow d

end
end ZilberPink.Legendre.RealCM.Boundary

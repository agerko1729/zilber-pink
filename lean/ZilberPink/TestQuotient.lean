import ZilberPink.TestEquivalenceClasses
import ZilberPink.PeriodRationalRegular

/-!
# Generically regular coordinates for an arbitrary closed equivalence relation
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffineTest
namespace ProjectiveModel

variable {X A : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n) (f : X → A)

theorem generic_quotient [IrreducibleSpace X] (h : IsClosed {t : M.Product M | f t.fst = f t.snd}) :
    ∃ (d : ℕ) (g : X → Ambient.Space d), (∀ x y, g x = g y ↔ f x = f y) ∧
      ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ (W : Set X) (hw : IsOpen W), W.Nonempty ∧ W ⊆ U ∧
          (M.restrictOpen hw).RegularInCharts (Ambient.model d) (fun x => g x.val) := by
  obtain ⟨Q,B,F,hQ,hb,he,hh⟩ := M.sample_classes f h
  refine ⟨_,fun x => code B (F x),fun x y => (code_eq_iff (hb x)).trans (hh x y),?_⟩
  exact fun _ ho hn => regular_code hQ F hb he ho hn

end ProjectiveModel
end
end ZilberPink.Coordinates

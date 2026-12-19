import ZilberPink.BFAmbientGraph
import ZilberPink.BFArithmetic

/-!
# From one variation to simultaneous regular pullbacks

Finiteness for arithmetic closed inputs on every external
power of one stable slot model gives finiteness for all
closed inputs on any smooth model carrying a finite sum
of regular pullbacks of the given variation. The source,
maps and closed input may all be defined over ℂ.
-/

namespace ZilberPink.Coordinates.ModelObj

open WeightedVariation

variable (S B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)

theorem finiteOptima_ofFn {i : ℕ} (f : Fin i → S.X → B.X)
    (hf : ∀ j, S.M.RegularInCharts B.M (f j)) (hB : B.M.StableOverAlgebraics)
    (h : B.ArithmeticJointFinite W) :
    (sum (List.ofFn (fun j => pullback (hf j) W))).V.FiniteOptima := by
  have hd := h.joint hB S.ambient_stable i
  obtain ⟨he, hl⟩ := S.embedding_ambient_powerMap B hf
  rw [← S.pullback_joint_powerMap S.ambient B W S.regular_intoAmbient hf]
  exact hd.embedding (S.regular_powerMap S.ambient B S.regular_intoAmbient hf) he hl

/-- Repetitions and the empty list are allowed. -/
theorem finiteOptima_of_pullbacks (L : List (WeightedVariation S.M w))
    (hL : ∀ V ∈ L, ∃ (f : S.X → B.X) (hf : S.M.RegularInCharts B.M f), pullback hf W = V)
    (hB : B.M.StableOverAlgebraics) (h : B.ArithmeticJointFinite W) : (sum L).V.FiniteOptima := by
  choose f hf he using fun j : Fin L.length => hL (L.get j) (L.get_mem j)
  have hl : List.ofFn (fun j => pullback (hf j) W) = L := by
    simp only [he, List.ofFn_get]
  rw [← hl]
  exact S.finiteOptima_ofFn B W f hf hB h

/-- Testing all simultaneous pullbacks is equivalent to
testing arithmetic inputs on stable external powers. -/
theorem arithmeticJointFinite_iff_ofFn (hB : B.M.StableOverAlgebraics) :
    B.ArithmeticJointFinite W ↔ ∀ (D : ModelObj) (i : ℕ) (f : Fin i → D.X → B.X)
      (hf : ∀ j, D.M.RegularInCharts B.M (f j)), (sum (List.ofFn (fun j => pullback (hf j) W))).V.FiniteOptima := by
  refine ⟨fun h D _ f hf => D.finiteOptima_ofFn B W f hf hB h, ?_⟩
  intro h D _ i A hA
  have hu := h (D.power B i) i (D.slot B i) (D.slot_regular B i)
  rw [List.ofFn_eq_map] at hu
  have hn := (D.power B i).M.coordinates_pos (Classical.arbitrary (D.power B i).X)
  exact hu A ((D.power B i).M.isClosed_of_described (Chow.described_of_definedOverAlgebraics hn hA))

end ZilberPink.Coordinates.ModelObj

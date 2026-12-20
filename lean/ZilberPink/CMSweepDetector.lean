import ZilberPink.MTListSingle
import ZilberPink.EALow
import ZilberPink.ProductOrbitDrop

/-!
# A change of variation that detects a slice

A long auxiliary list of larger orbit rank forces a first strict
increase when appended to the original variation. Retaining all
the previous summands avoids any independence assumption between
the auxiliary systems and the original variation.
-/

namespace ZilberPink.Coordinates.CMSweep

open Set WeightedVariation
noncomputable section
variable {S : ModelObj} {w : ℤ} (V : WeightedVariation S.M w) (Y : Subvariety S.X)

def Detects (U E : WeightedVariation S.M w) : Prop :=
  ∀ Z ≤ Y, ∀ C ≤ Z, E.V.data.a C = 0 → sdim Z ≤ sdim C + 1 →
    U.V.data.e C - U.V.data.e Y ≤ V.V.data.e Z - V.V.data.e Y

theorem detects_of_increment {W E : WeightedVariation S.M w}
    (h : W.V.LocalHodgeQuotient V.V) (hr : W.V.data.a Y < (E.plus W).V.data.a Y) :
    Detects V Y (E.plus W) E := by
  intro Z hZ C hC he hd
  have hu : (E.plus W).V.data.a C ≤ E.V.data.a C + W.V.data.a C :=
    E.V.directSum_domain_le W.V (E.weight.trans W.weight.symm) C
  have hi := h.increment S.smooth hZ
  have hm := W.V.domain_mono hC
  simp only [Variation.source_defect_sdim]
  omega

private theorem detects_of_list (L : List (WeightedVariation S.M w))
    (h : V.V.data.a Y < (sum (L ++ [V])).V.data.a Y) :
    ∃ E ∈ L, ∃ U, Detects V Y U E := by
  induction L with
  | nil =>
    rw [List.nil_append,sum_singleton] at h
    exact h.false.elim
  | cons E L ih =>
    let W := sum (L ++ [V])
    by_cases hh : V.V.data.a Y < W.V.data.a Y
    · obtain ⟨B,hb,U,hu⟩ := ih hh
      exact ⟨B,List.mem_cons_of_mem _ hb,U,hu⟩
    have hr : W.V.data.a Y < (E.plus W).V.data.a Y := (not_lt.mp hh).trans_lt h
    have hv : W.V.LocalHodgeQuotient V.V := quotient_of_mem (List.mem_append_right L List.mem_cons_self)
    exact ⟨E,List.mem_cons_self,E.plus W,detects_of_increment V Y hv hr⟩

theorem exists_detector (L : List (WeightedVariation S.M w)) (h : V.V.data.a Y < (sum L).V.data.a Y) :
    ∃ E ∈ L, ∃ U, Detects V Y U E :=
  detects_of_list V Y L (h.trans_le ((quotient_of_sublist (List.sublist_append_left L [V])).orbit_le Y))

end
end ZilberPink.Coordinates.CMSweep

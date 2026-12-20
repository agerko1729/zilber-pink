import ZilberPink.ShortPowerInput
import ZilberPink.ABZPowers

/-!
# Reducing simultaneous pullbacks to one power

A short list can be padded by constant maps. The shorter
sum remains a quotient, even if the additional constant
fibers create new relations with the other summands.
-/

namespace ZilberPink.Coordinates.ShortPower

open Set Function ModelObj WeightedVariation
noncomputable section
variable {A B : ModelObj} {w : ℤ} {d : ℕ} {W : WeightedVariation B.M w}

def Test (d : ℕ) (W : WeightedVariation B.M w) : Prop :=
  Inputs d (origin.joint B W (2 * (d+1))).V

private theorem of_length (K : List (WeightedVariation A.M w))
    (hk : ∀ U ∈ K, ∃ (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f), pullback hf W = U)
    (hd : sdim (whole A.X) ≤ d) (hh : Inputs d (origin.joint B W K.length).V) : (sum K).V.FiniteOptima := by
  choose f hf he using fun j : Fin K.length => hk (K.get j) (K.get_mem j)
  have hK : List.ofFn (fun j => pullback (hf j) W) = K := by
    simp only [he,List.ofFn_get]
  let hc := A.M.regular_const origin.M (Classical.arbitrary origin.X)
  have hp := A.regular_powerMap origin B hc hf
  have h := hh.pullback hp hd
  change (pullback hp (origin.joint B W K.length)).V.FiniteOptima at h
  rwa [A.pullback_joint_powerMap origin B W hc hf,hK] at h

theorem Test.pullbacks (h : Test d W) (hd : sdim (whole A.X) ≤ d)
    (L : List (WeightedVariation A.M w))
    (hl : ∀ U ∈ L, ∃ (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f), pullback hf W = U) :
    (sum L).V.FiniteOptima := by
  apply (PairLoss.finiteOptima_iff L (d+1) (by omega)).mpr
  intro K hk hn
  let hc := A.M.regular_const B.M (Classical.arbitrary B.X)
  let T := K ++ List.replicate (2 * (d+1) - K.length) (pullback hc W)
  have ht : T.length = 2 * (d+1) := by simp only [T,List.length_append,List.length_replicate]; omega
  have hh : (sum T).V.FiniteOptima := by
    refine of_length (W:=W) T ?_ hd (by rw [ht];exact h)
    intro U hu
    rcases List.mem_append.mp hu with he | he
    · exact hl U (hk he)
    exact ⟨_,hc,(List.mem_replicate.mp he).2.symm⟩
  exact hh.quotient A.smooth (quotient_of_sublist (List.sublist_append_left _ _))

theorem Test.powers (h : Test d W) (D : ModelObj) (k : ℕ) : Inputs d (D.joint B W k).V := by
  apply inputs_iff.mpr
  intro A f hf hd
  change (pullback hf (sum (D.slotList B W k))).V.FiniteOptima
  rw [pullback_sum]
  apply h.pullbacks hd
  intro U hU
  obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hU
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hV
  exact ⟨_,(D.slot_regular B k i).comp hf,rfl⟩

end
end ZilberPink.Coordinates.ShortPower

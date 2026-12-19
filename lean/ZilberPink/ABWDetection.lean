import ZilberPink.ABWChoice
import ZilberPink.ABWIndex

/-!
# From detection of invariant subspaces to an orbit estimate

Detection is a hypothesis on the sequence of actions. It
is only tested on terminal column families killed by the
initial row. The actions, groups and rows may all vary.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

open Filter

variable {Γ : ℕ → Type} [∀ i, Group (Γ i)] (I : Ultrafilter ℕ) (u m : ℕ → ℕ)
    (A : ∀ i, Action (Γ i) (Space q))

def Detects : Prop :=
  ∀ n ≤ q, ∀ D : Candidate I u m A n, D.NoShort →
    (∀ᶠ i in (I : Filter ℕ), columns (D.B i) ≤ (A i).e.ker) →
    ∀ᶠ i in (I : Filter ℕ), (A i).Stable (saturation (columns (D.B i)))

variable {I u m A}

theorem Candidate.le_kernel (D : Candidate I u m A n) (hd : D.NoShort) {f : ℕ → ZVec q}
    (he : ∀ᶠ i in (I : Filter ℕ), (A i).e = test (f i)) (hf : Subpower I (fun i => height (f i)) u) :
    ∀ᶠ i in (I : Filter ℕ), columns (D.B i) ≤ (A i).e.ker := by
  obtain ⟨b,_,hb⟩ := hd
  filter_upwards [he,hf b,hb] with i hei hfi hbi
  have hn : ¬ Cuts (A i) (m i) (D.shift i) (D.B i) (f i) := fun h => (not_lt_of_ge hfi) (hbi _ h)
  have ha : ∀ x ∈ (A i).bandKernel (m i), test (f i) ((2:R)^(D.shift i) • x) ∈ multiples R (m i) := by
    intro x hx
    rw [← hei,map_smul,← (A i).row_one]
    exact (multiples R _).smul_mem _ ((Submodule.mem_iInf _).mp hx 1)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have hz : dotProduct (f i) (D.B i j) = 0 := Classical.byContradiction fun h => hn ⟨ha,j,h⟩
  change (A i).e (column (D.B i j)) = 0
  rw [hei,test_column,hz,Int.cast_zero]

theorem Candidate.shift_lt (D : Candidate I u m A n) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i)) :
    ∀ᶠ i in (I : Filter ℕ), D.shift i < m i := by
  filter_upwards [hu.eventually (eventually_ge_atTop 2),D.cost 2,hm] with i hi hc hmi
  by_contra! h
  have hh := hmi.trans (Nat.pow_le_pow_right (by decide) h)
  have hs := (Nat.pow_le_pow_left hh 2).trans hc
  rw [pow_two] at hs
  have : 2 * u i ≤ u i := (Nat.mul_le_mul_right _ hi).trans hs
  omega

theorem Detects.orbit_estimate (h : Detects I u m A) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i)) {f : ℕ → ZVec q}
    (he : ∀ᶠ i in (I : Filter ℕ), (A i).e = test (f i)) (hf : Subpower I (fun i => height (f i)) u) :
    ∃ n ≤ q, ∃ D : Candidate I u m A n, D.NoShort ∧
      (∀ᶠ i in (I : Filter ℕ), saturation (columns (D.B i)) = (A i).annihilator ∧
        0 < (A i).saturatedIndex ∧ (A i).saturatedIndex ≤ 2^(D.shift i * q)) ∧
      Subpower I (fun i => (A i).saturatedIndex) u := by
  obtain ⟨t,ht,D,hD⟩ := exists_candidate (A := A) (m := m) hu
  have hk := D.le_kernel hD he hf
  have hs := h t ht D hD hk
  have hh : ∀ᶠ i in (I : Filter ℕ), saturation (columns (D.B i)) = (A i).annihilator ∧
      0 < (A i).saturatedIndex ∧ (A i).saturatedIndex ≤ 2^(D.shift i * q) := by
    filter_upwards [D.shift_lt hu hm,D.captures,hs,hk] with i hj hci hsi hki
    refine ⟨(A i).saturation_eq_annihilator hj hci hsi hki,?_⟩
    simpa [Space] using (A i).saturatedIndex_bound hj hci ((A i).stable_le_annihilator hsi hki)
  refine ⟨t,ht,D,hD,hh,subpower_of_le (D.cost.pow q) ?_⟩
  exact hh.mono fun _ hz => by simpa only [pow_mul] using hz.2.2

end ShortRows

end
end ZilberPink.DyadicOrbit

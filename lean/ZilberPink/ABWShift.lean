import ZilberPink.ABWOrbit
import ZilberPink.ABQDigits

/-!
# Clearing the enlargement with a vanishing band shift

For a separating action the index in the saturation
equals the index of the original lattice in the dual
of the orbit rows.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace Action

variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]
    [Module.Free R E] [Module.Finite R E] (A : Action Γ E)

theorem index_eq_saturatedIndex (h : A.Separates) : A.index = A.saturatedIndex := by
  obtain ⟨t,h₁,h₂,ht,_⟩ := A.exists_index h
  have hh : saturation A.rows = ⊤ :=
    top_unique fun v _ => ⟨(2:R)^t,pow_ne_zero _ two_ne_zero,ht ⟨v,rfl⟩⟩
  unfold index saturatedIndex
  rw [hh,show (⊤ : Submodule R (Dual R E)).toAddSubgroup = ⊤ from rfl,AddSubgroup.relIndex_top_right,h₁,h₂]

end Action

namespace ShortRows

open scoped Topology

variable {q : ℕ}

open Filter

variable {Γ : ℕ → Type} [∀ i, Group (Γ i)] (I : Ultrafilter ℕ) (u m : ℕ → ℕ)
    (A : ∀ i, Action (Γ i) (Space q))

variable {I u m A}

theorem InvariantDetection.vanishing_shift (h : InvariantDetection I u m A) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i)) {f : ℕ → ZVec q}
    (he : ∀ᶠ i in (I : Filter ℕ), (A i).e = test (f i)) (hf : Subpower I (fun i => height (f i)) u)
    (ha : ∀ᶠ i in (I : Filter ℕ), (A i).Separates) :
    ∃ s : ℕ → ℕ, Tendsto (fun i => digits (u i) (s i)) (I : Filter ℕ) (𝓝 0) ∧
      ∀ᶠ i in (I : Filter ℕ), (A i).index ≤ 2^(s i) ∧ (A i).Clears (s i) := by
  obtain ⟨_,_,D,_,hd,_⟩ := (h.detects hu).orbit_estimate hu hm he hf
  refine ⟨fun i => D.shift i * q,(digits_tendsto_iff hu).mpr ?_,?_⟩
  · simpa only [pow_mul] using D.cost.pow q
  filter_upwards [ha,hd] with i hai hdi
  have hb : (A i).index ≤ 2^(D.shift i * q) := ((A i).index_eq_saturatedIndex hai).le.trans hdi.2.2
  exact ⟨hb,(A i).clears_of_bound hai hb⟩

end ShortRows

end
end ZilberPink.DyadicOrbit

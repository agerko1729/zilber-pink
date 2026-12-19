import ZilberPink.ABWShrink
import ZilberPink.ABWLeast

/-!
# A terminal integral column family

At most q eliminations produce a rational subspace
capturing the annihilator on the band after a shift
of subpower cost. Any integral row killing this shifted
annihilator but nonzero on the columns has height
larger than a fixed positive power of the scale.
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

structure Candidate (n : ℕ) where
  B : ℕ → Fin n → ZVec q
  shift : ℕ → ℕ
  small : Subpower I (fun i => size (B i)) u
  cost : Subpower I (fun i => 2^(shift i)) u
  captures : ∀ᶠ i in (I : Filter ℕ), (A i).Captures (m i) (shift i) (columns (B i))

variable {I u m A}

def Candidate.NoShort (D : Candidate I u m A n) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ᶠ i in (I : Filter ℕ), ∀ f, Cuts (A i) (m i) (D.shift i) (D.B i) f → u i < (height f)^b

private theorem Candidate.smaller (D : Candidate I u m A (n+1)) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hn : ¬ D.NoShort) : Nonempty (Candidate I u m A n) := by
  classical
  obtain ⟨f,hf,he⟩ := (large_or_small height (fun i => Cuts (A i) (m i) (D.shift i) (D.B i)) hu).resolve_left hn
  let P (i s : ℕ) (C : Fin n → ZVec q) :=
    2^s ≤ height (f i) * size (D.B i) ∧ size C ≤ n * (2 * height (f i) * (size (D.B i))^2) ∧
      (A i).Captures (m i) (s+D.shift i) (columns C)
  have hP : ∀ᶠ i in (I : Filter ℕ), ∃ s C, P i s C := by
    filter_upwards [D.captures,he] with i hi he'
    exact shrink_captures (A i) hi he'
  have hh (i) : ∃ s C, (∃ s C, P i s C) → P i s C := by
    by_cases h : ∃ s C, P i s C
    · obtain ⟨s,C,hc⟩ := h
      exact ⟨s,C,fun _ => hc⟩
    exact ⟨0,0,fun he => (h he).elim⟩
  choose s C hC using hh
  have ht : ∀ᶠ i in (I : Filter ℕ), P i (s i) (C i) := hP.mono fun i hi => hC i hi
  refine ⟨⟨C,fun i => s i+D.shift i,?_,?_,ht.mono fun _ hv => hv.2.2⟩⟩
  · exact subpower_of_le ((subpower_const hu n).mul (((subpower_const hu 2).mul hf).mul (D.small.pow 2)))
      (ht.mono fun _ hv => hv.2.1)
  have hs : Subpower I (fun i => 2^(s i)) u := subpower_of_le (hf.mul D.small) (ht.mono fun _ hv => hv.1)
  simpa only [pow_add] using hs.mul D.cost

private theorem Candidate.noShort_of_min (D : Candidate I u m A n) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hmin : ∀ t < n, ¬ Nonempty (Candidate I u m A t)) : D.NoShort := by
  cases n with
  | zero => exact ⟨1,zero_lt_one,Eventually.of_forall fun _ _ h => Fin.elim0 h.2.choose⟩
  | succ k => exact Classical.byContradiction fun h => hmin _ (Nat.lt_succ_self _) (D.smaller hu h)

theorem exists_candidate (hu : Tendsto u (I : Filter ℕ) atTop) :
    ∃ n ≤ q, ∃ D : Candidate I u m A n, D.NoShort := by
  classical
  let B : Fin q → ZVec q := fun i => Pi.single i 1
  have hb : Nonempty (Candidate I u m A q) := by
    refine ⟨⟨fun _ => B,fun _ => 0,subpower_const hu _,subpower_const hu _,?_⟩⟩
    exact Eventually.of_forall fun _ _ _ => Submodule.mem_sup_left (by rw [show columns B = ⊤ from standard_columns]; trivial)
  have hex : ∃ n, Nonempty (Candidate I u m A n) := ⟨q,hb⟩
  obtain ⟨D⟩ := Nat.find_spec hex
  exact ⟨_,Nat.find_min' hex hb,D,D.noShort_of_min hu (fun _ ht => Nat.find_min hex ht)⟩

end ShortRows

end
end ZilberPink.DyadicOrbit

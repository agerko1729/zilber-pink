import ZilberPink.ABWIntrinsic

/-!
# Stable finite subgroups and the length of their characters

A subgroup on the band is recorded by its inverse
image in the full dyadic lattice. The shift of the
common annihilator is stable. On a terminal family
every nonzero adapted character killing it is long.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace Action

variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ] (A : Action Γ E) (m j : ℕ)

def delta : Submodule R E :=
  (A.bandKernel m).map ((2:R)^j • LinearMap.id) ⊔ multiples E m

theorem shift_mem_delta {x : E} (hx : x ∈ A.bandKernel m) : (2:R)^j • x ∈ A.delta m j :=
  Submodule.mem_sup_left ⟨x,hx,rfl⟩

theorem stable_delta : A.Stable (A.delta m j) := by
  intro g x hx
  obtain ⟨_,⟨v,hv,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  change A.ρ g ((2:R)^j • v + z) ∈ A.delta m j
  rw [map_add,map_smul]
  exact (A.delta m j).add_mem (A.shift_mem_delta m j (A.stable_bandKernel m g v hv))
    (Submodule.mem_sup_right (map_multiples (A.ρ g).toLinearMap hz))

theorem delta_le {D : Submodule R E} (hD : A.Captures m j D) : A.delta m j ≤ D ⊔ multiples E m := by
  refine sup_le ?_ le_sup_right
  rintro _ ⟨v,hv,rfl⟩
  exact hD v hv

end Action

namespace ShortRows

variable {q n : ℕ}

open Filter

variable {Γ : ℕ → Type} [∀ i, Group (Γ i)] (I : Ultrafilter ℕ) (u m : ℕ → ℕ)
    (A : ∀ i, Action (Γ i) (Space q))

def LongCharacters (F : ℕ → Frame q) (J : ℕ → Finset (Fin q)) (Δ : ℕ → Submodule R (Space q)) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ᶠ i in (I : Filter ℕ), ∀ f, (F i).Character f (J i) (Δ i) (m i) → u i < (maxHeight f)^b

variable {I u m A}

theorem Candidate.long_characters (D : Candidate I u m A n) (hD : D.NoShort)
    (hu : Tendsto u (I : Filter ℕ) atTop) {F : ℕ → Frame q} {J : ℕ → Finset (Fin q)}
    (hF : Subpower I (fun i => (F i).weight) u) (he : ∀ i, (F i).space (J i) = saturation (columns (D.B i))) :
    LongCharacters I u m F J (fun i => (A i).delta (m i) (D.shift i)) := by
  let P (i : ℕ) (f : ZVec q) := (F i).Character f (J i) ((A i).delta (m i) (D.shift i)) (m i)
  rcases large_or_small maxHeight P hu with h | ⟨f,hf,hc⟩
  · exact h
  obtain ⟨b,_,hb⟩ := hD
  obtain ⟨i,hi,hb',hfi⟩ := (hc.and (hb.and ((hf.mul hF) b))).exists
  let v := (F i).ambient (f i)
  have hs : Cuts (A i) (m i) (D.shift i) (D.B i) v :=
    ⟨fun x hx => hi.2 _ ((A i).shift_mem_delta _ _ hx),(F i).not_zero_on_columns (he i) hi.1⟩
  exact ((hb' v hs).not_ge ((Nat.pow_le_pow_left ((F i).ambient_bound (f i)) b).trans hfi)).elim

end ShortRows

end
end ZilberPink.DyadicOrbit

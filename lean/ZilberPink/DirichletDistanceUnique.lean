import ZilberPink.DirichletDistanceBound

/-!
# Uniqueness with prescribed boundary values
-/

namespace ZilberPink.Energy.Dirichlet.HarmonicMetric

open Matrix Filter Set Hermitian TraceDistance
open scoped ComplexOrder Topology
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {S : Set ℂ} (H K : HarmonicMetric X ρ S)

theorem distance_le (hc : IsCompact S) (hs : S ⊆ X.base) (hr : 0 < r) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ p, X.z p ∈ frontier S → delta (H.value p) (K.value p) ≤ C) :
    ∀ p, X.z p ∈ S → delta (H.value p) (K.value p) ≤ C := by
  intro p hp
  letI : Nonempty Ω := ⟨p⟩
  refine H.distance_bound hc hs hr K.equivariant K.metric (B := fun _ => C) continuousOn_const
    (fun _ _ => hC) hb ?_ p hp
  intro L z hz hl
  refine ⟨Smooth.const C,0,le_rfl,?_,?_⟩
  · have hd (v : ℂ) : Weak.partialDeriv v (fun _ => C) = fun _ => 0 := by
      funext x
      simp [Weak.partialDeriv]
    rw [Weak.lap,hd,hd]
    simp [Weak.partialDeriv]
  rw [K.harmonic L z hz hl]
  simp [pair]

theorem unique (hc : IsCompact S) (hs : S ⊆ X.base)
    (hb : ∀ p, X.z p ∈ frontier S → H.value p = K.value p) :
    ∀ p, X.z p ∈ S → H.value p = K.value p := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst r
    exact fun _ _ => Subsingleton.elim _ _
  have he (p : Ω) (hp : X.z p ∈ S) : delta (H.value p) (K.value p) = 0 ↔ H.value p = K.value p :=
    delta_eq h (H.trial.pos p hp) (K.trial.pos p hp)
  have ht := H.distance_le K hc hs h le_rfl (fun p hp => ((he p (hc.isClosed.frontier_subset hp)).mpr (hb p hp)).le)
  intro p hp
  exact (he p hp).mp (le_antisymm (ht p hp) (delta_nonneg h (H.trial.pos p hp) (K.trial.pos p hp)))

end
end ZilberPink.Energy.Dirichlet.HarmonicMetric

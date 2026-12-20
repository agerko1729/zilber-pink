import ZilberPink.OrbitTestCone

/-! A single tensor product, bounded tensor powers and bounded wedges
suffice for a finite list of tensors of fixed formats. -/

namespace ZilberPink.OrbitDescent

noncomputable section

variable {ι α β J : Type} [Fintype ι] [Fintype α] [DecidableEq α]

def BoundedRatios (x : Copies ι α β) : Prop :=
  ∀ l ≤ Fintype.card (α → ι), ∀ (p q : Fin l → β × Equiv.Perm α) (a : ℂ),
    wedge (permuted x) p ≠ 0 → wedge (permuted x) q = a • wedge (permuted x) p →
      IsAlgebraic ℚ a

theorem boundedRatios_iff (x : Copies ι α β) : BoundedRatios x ↔ AlgebraicRatios x := by
  constructor
  · intro h l p q a hp
    have hl := ((wedge_ne_zero_iff (permuted x) p).mp hp).fintype_card_le_finrank
    exact h l (by simpa only [Fintype.card_fin,Module.finrank_pi] using hl) p q a hp
  exact fun h l _ => h l

variable {μ ν : J → Type} [∀ j, Fintype (μ j)] [∀ j, DecidableEq (μ j)] [∀ j, Fintype (ν j)]

def activeList (s : Finset J) (U : ∀ j, Copies ι (μ j) (ν j)) : Finset J := by
  classical
  exact s.filter fun j => U j ≠ 0

def ListRatios (s : Finset J) (U : ∀ j, Copies ι (μ j) (ν j)) (N : ℕ) : Prop := by
  classical
  exact ∀ m ≤ N, BoundedRatios (repeated m (joined (fun j : activeList s U => U j.val)))

variable (ι μ ν) [DecidableEq ι]

theorem exists_list_bound (s : Finset J) :
    ∃ N : ℕ, ∀ U : ∀ j, Copies ι (μ j) (ν j), ListRatios s U N ↔
      ∀ σ : ArithmeticAut, ∃ M : Matrix ι ι ℂ, M.det ≠ 0 ∧ ∀ j ∈ s, LineMoves (U j) (conjugate σ (U j)) M := by
  classical
  choose n hn using fun t : Finset J =>
    exists_power_bound ι (Sigma fun j : t => μ j.val) (∀ j : t, ν j.val)
  refine ⟨s.powerset.sup n,fun U => ?_⟩
  let t := activeList s U
  let W := fun j : t => U j.val
  have hj (j) : j ∈ t ↔ j ∈ s ∧ U j ≠ 0 := by simp only [t,activeList,Finset.mem_filter]
  have ht : t ∈ s.powerset := Finset.mem_powerset.mpr fun j h => ((hj j).mp h).1
  have hm (σ : ArithmeticAut) : joined (fun j => conjugate σ (W j)) = conjugate σ (joined W) :=
    joined_map W σ.toRingEquiv
  constructor
  · intro h σ
    have hk := (hn t (joined W)).mp fun m hmn =>
      (boundedRatios_iff _).mp (h m (hmn.trans (Finset.le_sup ht)))
    obtain ⟨M,hM,c,hc,he⟩ := exists_conjugate_move (joined W) hk σ
    rw [← joined_act,← hm σ] at he
    refine ⟨M,hM,fun j hs => ?_⟩
    by_cases hz : U j = 0
    · rw [hz]
      refine ⟨1,one_ne_zero,?_⟩
      rw [map_zero,one_smul]
      funext i w
      exact (map_zero σ).symm
    exact factors_of_joined _ _ (fun i : t => conjugate_ne_zero σ ((hj i.val).mp i.property).2)
      c hc he ⟨j,(hj j).mpr ⟨hs,hz⟩⟩
  intro h
  have ha : ∀ m, AlgebraicRatios (repeated m (joined W)) := by
    apply (algebraicRatios_repeated_iff_move (joined W)).mpr
    intro σ
    obtain ⟨M,hM,he⟩ := h σ
    rw [← hm σ]
    exact ⟨M,hM,lineMoves_joined _ _ fun j : t => he j.val ((hj j.val).mp j.property).1⟩
  exact fun m _ => (boundedRatios_iff _).mpr (ha m)

end
end ZilberPink.OrbitDescent

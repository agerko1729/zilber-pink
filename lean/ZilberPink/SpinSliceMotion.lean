import ZilberPink.PeriodSliceFibers
import ZilberPink.GOTransport
import ZilberPink.AffineLine

/-! Avoiding finitely many period fibers keeps all the indicated variations moving. -/

namespace ZilberPink.Coordinates.Variation

open Set Function
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

private def same (x : B.X) :=
  {y | V.chosenPeriodMap (z:=x) le_rfl y = V.chosenPeriodMap (z:=x) le_rfl x}

private theorem closed_same (x : B.X) : IsClosed (same V x) :=
  PeriodSymmetry.isClosed_coincident B.M.regular_id (B.M.regular_const B.M x)
    B.smooth V B.smooth le_rfl (V.monodromy_domainLevel B.smooth x)

private theorem proper_same (x : B.X) (h : 0 < V.data.p (whole B.X)) : same V x ≠ univ := by
  intro he
  have hg (u) : u ∈ same V x := he.symm ▸ mem_univ _
  exact h.ne' (V.period_eq_zero_of_chosenPeriodMap_constant (z:=x) le_rfl
    (fun u _ v _ => (hg u).trans (hg v).symm))

private theorem moving_off_same {P : Finset ℂ} {f : AffineLine.Space P → B.X}
    (hf : (AffineLine.model P).RegularInCharts B.M f) (a b : AffineLine.Space P)
    (h : f b ∉ same V (f a)) : 0 < (V.pullback hf).data.p (whole (AffineLine.Space P)) := by
  refine lt_of_le_of_ne (Int.natCast_nonneg _) fun he => h ?_
  let H := V.pullback_monodromyGroup_le hf a
  have hh := (V.pullback hf).chosenPeriodMap_constant_on H (AffineLine.smooth P) he.symm
    (mem_univ b) (mem_univ a)
  rwa [V.pullback_chosenPeriodMap hf le_rfl H b,V.pullback_chosenPeriodMap hf le_rfl H a] at hh

theorem exists_period_obstacles {ι : Type} [Finite ι] {k : ι → ℕ} (W : ∀ i, Variation B.M (k i))
    (h : ∀ i, 0 < (W i).data.p (whole B.X)) {S : Set B.X} (hc : IsClosed S) (hn : S ≠ univ) :
    ∃ E : B.X → Set B.X, (∀ x, IsClosed (E x)) ∧ (∀ x, E x ≠ univ) ∧
      ∀ (P : Finset ℂ) (f : AffineLine.Space P → B.X) (hf : (AffineLine.model P).RegularInCharts B.M f)
        (a b : AffineLine.Space P), f b ∉ E (f a) →
        f b ∉ S ∧ ∀ i, 0 < ((W i).pullback hf).data.p (whole (AffineLine.Space P)) := by
  classical
  let U (x : B.X) : Set (Set B.X) := insert S (range fun i => same (W i) x)
  have hf (x) : (U x).Finite := (finite_range _).insert _
  have hu (x) : ∀ T ∈ U x, IsClosed T ∧ T ≠ univ := by
    rintro _ (rfl|⟨i,rfl⟩)
    · exact ⟨hc,hn⟩
    exact ⟨closed_same (W i) x,proper_same (W i) x (h i)⟩
  refine ⟨fun x => ⋃₀ U x,?_,?_,?_⟩
  · intro x
    change IsClosed (⋃₀ U x)
    rw [sUnion_eq_biUnion]
    exact (hf x).isClosed_biUnion (fun _ he => (hu x _ he).1)
  · intro x he
    have hh : (whole B.X : Set B.X) ⊆ ⋃₀ ((hf x).toFinset : Set (Set B.X)) := by
      rw [(hf x).coe_toFinset]
      exact he.ge
    obtain ⟨T,hT,hle⟩ := isIrreducible_iff_sUnion_isClosed.mp (whole B.X).isIrreducible _
      (fun _ ht => (hu x _ ((hf x).mem_toFinset.mp ht)).1) hh
    exact (hu x T ((hf x).mem_toFinset.mp hT)).2 (eq_univ_of_univ_subset hle)
  intro P f hf' a b h'
  exact ⟨fun hx => h' ⟨S,.inl rfl,hx⟩,fun i => moving_off_same (W i) hf' a b
    (fun hx => h' ⟨_,.inr ⟨i,rfl⟩,hx⟩)⟩

end
end ZilberPink.Coordinates.Variation

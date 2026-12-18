import ZilberPink.FlatConclusion
import ZilberPink.FlatTransport
import ZilberPink.Reduction

/-!
# A single ambient reduction on a curve

In positive period dimension the source and period defects agree
on the curve and on all its subvarieties. Every numerical exception
is then optimal for the source defect. At period dimension zero a
drop of one in domain dimension can leave the source defect unchanged.
In this case we use constancy on an analytic cover or Zariski
closedness of transported loci.

Proper closed inputs on a curve contain finitely many subvarieties,
so only the optima of the whole base require an arithmetic argument.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- The exceptional case left by strict source optimality has zero
ambient period dimension and a drop of exactly one in domain dimension. -/
theorem numerical_curve_optimal_or_tie (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    {Z : Subvariety X} (hZ : Z ∈ V.data.numerical) :
    Z ∈ optima V.data.e Set.univ ∨ (V.data.p (whole X) = 0 ∧
      V.data.a Z + 1 = V.data.a (whole X) ∧ V.data.e Z = V.data.e (whole X)) := by
  have hδ : V.data.δ Z < V.data.δ (whole X) := hZ.2
  have hne : Z ≠ whole X := fun h => lt_irrefl _ (h ▸ hδ)
  have hlt := sdim_strictMono hs.1 (lt_of_le_of_ne (le_whole Z) hne)
  have h₀ : 0 ≤ sdim Z := Int.natCast_nonneg _
  by_cases h : V.data.e Z < V.data.e (whole X)
  · left
    refine ⟨Set.mem_univ _, ?_⟩
    intro Y _ hZY
    have he : Y = whole X := by
      by_contra hY
      have h₁ := sdim_strictMono hs.1 hZY
      have h₂ := sdim_strictMono hs.1 (lt_of_le_of_ne (le_whole Y) hY)
      omega
    rwa [he]
  · right
    have hZp := V.period_le_source hs Z
    have hp : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
    change ¬ V.data.a Z - sdim Z < V.data.a (whole X) - sdim (whole X) at h
    unfold Data.δ at hδ
    change V.data.p (whole X) = 0 ∧ V.data.a Z + 1 = V.data.a (whole X) ∧
      V.data.a Z - sdim Z = V.data.a (whole X) - sdim (whole X)
    omega

theorem numerical_optimal_curve (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (hp : 0 < V.data.p (whole X) ∨ AnalyticCover M Set.univ) :
    V.data.numerical ⊆ optima V.data.e Set.univ := by
  intro Z hZ
  rcases numerical_curve_optimal_or_tie V hs hd hZ with h | ⟨hz, ha, _⟩
  · exact h
  · have hc := hp.resolve_left (by omega)
    have hne : Z ≠ whole X := by rintro rfl; omega
    exact (hZ.1 (whole X) (lt_of_le_of_ne (le_whole Z) hne)
      (V.group_eq_of_period_zero (Y := whole X) hc hz (le_whole Z)).symm).elim

/-- The whole-base optima suffice, with no reduction for the closed input. -/
theorem conclusion_curve_of_optima (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (hp : 0 < V.data.p (whole X) ∨ AnalyticCover M Set.univ)
    (hS : (optima V.data.e Set.univ).Finite) (A : Set X) (hA : IsClosed A) :
    LocusConclusion V.data A := by
  letI := M.t1
  letI := M.noetherian
  have hn := hS.subset (numerical_optimal_curve V hs hd hp)
  constructor
  · exact finiteLocus_of_finite_max hs.1 _ (hn.subset fun _ h => h.1)
  · by_cases he : A = Set.univ
    · apply finiteLocus_of_whole_mem hs.1
      right
      refine ⟨fun Y h => (not_lt_of_ge (le_whole Y) h).elim, ?_⟩
      rw [he]
      exact Set.subset_univ _
    · apply finiteLocus_of_finite_max hs.1
      apply (hn.union (finite_inside_curve hs.1 hd hA he)).subset
      exact fun _ h => h.1.imp_right And.right

/-- Only one arithmetic ambient realization is needed on a curve of
positive period dimension or a curve with an analytic cover. -/
theorem conclusion_curve_of_reduction (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (hp : 0 < V.data.p (whole X) ∨ AnalyticCover M Set.univ)
    (hS : Nonempty (AmbientReduction V.data.e (inside Set.univ)))
    (A : Set X) (hA : IsClosed A) : LocusConclusion V.data A := by
  obtain ⟨R⟩ := hS
  have he : inside (Set.univ : Set X) = Set.univ := by ext; simp [inside]
  exact conclusion_curve_of_optima V hs hd hp (he ▸ R.finite) A hA

/-- Closed transported loci suffice in place of an analytic cover,
including when the period dimension is zero. -/
theorem conclusion_curve_of_closed_reduction (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (hc : V.ClosedTransported) (hS : Nonempty (AmbientReduction V.data.e (inside Set.univ)))
    (A : Set X) (hA : IsClosed A) : LocusConclusion V.data A := by
  have hp : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
  rcases eq_or_lt_of_le hp with hz | hpos
  · exact conclusion_closed_period_zero V hs hc hz.symm A
  · exact conclusion_curve_of_reduction V hs hd (Or.inl hpos) hS A hA

/-- The complex affine line minus finitely many points has the required
cover. Only the ambient reduction remains an input, in arbitrary rank. -/
theorem AffineLine.conclusion_of_reduction (F : Finset ℂ) (W : Variation (AffineLine.model F) r)
    (hS : Nonempty (AmbientReduction W.data.e (inside Set.univ)))
    (A : Set (AffineLine.Space F)) (hA : IsClosed A) : LocusConclusion W.data A :=
  conclusion_curve_of_reduction W (AffineLine.smooth F) (AffineLine.sdim_whole F).le
    (Or.inr (AffineLine.analyticCover F (whole _))) hS A hA

end ZilberPink.Coordinates

import ZilberPink.PointWitnessHeights
import ZilberPink.UFLocalComponents

/-!
# Isolated Hodge conditions of bounded height give finitely many points

Only local isolation on the closed input is required. The tensor
can vary with the point, as can its total weight. The proof also
works at points on singular subvarieties.
-/

namespace ZilberPink.Coordinates.PointWitness

open Set Tensor
noncomputable section
variable {S : ModelObj} {r : ℕ} (V : Variation S.M r) (A : Set S.X)

def Isolated (F : Finset (ℕ × ℕ)) (H : ℝ) (x : S.X) : Prop :=
  ∃ (m k : ℕ) (p : ℤ) (v : Word r m k → ℂ), (m,k) ∈ F ∧
    v ∈ hodgeVectors V.weight V.label (V.H x x) m k p ∧ v ≠ 0 ∧
    S.M.Near x (fun y => y ∈ A → Balanced V.weight V.label (V.H x y) v → y = x) ∧
    (pair m k (V.Q x) v v).re ≤ H

variable {F : Finset (ℕ × ℕ)} {H : ℝ} {x : S.X}

theorem extra_of_isolated {Y : Subvariety S.X} (hY : (Y : Set S.X) ⊆ A)
    (hx : x ∈ (Y : Set S.X)) (hn : ¬ (Y : Set S.X) ⊆ {x}) (h : Isolated V A F H x) :
    HasExtraIn V Y F H x := by
  obtain ⟨m,k,p,v,hf,hv,hn',he,hb⟩ := h
  refine ⟨m,k,p,v,hf,hv,hn',fun hg => ?_,hb⟩
  obtain ⟨u,_,_,hu⟩ := S.M.exists_arc_diff isClosed_singleton hn hx (he.and hg)
  obtain ⟨⟨he,hg⟩,hy,hy'⟩ := hu 1 ⟨zero_lt_one,le_rfl⟩
  exact hy' (he (hY hy) (hg hy))

/-- A set whose intersection is nondense on every irreducible
positive-dimensional piece of its closure is finite. -/
theorem finite_of_proper {T : Set S.X}
    (h : ∀ Y : Subvariety S.X, (Y : Set S.X) ⊆ closure T → (Y : Set S.X).Infinite →
      ∃ D : Set S.X, IsClosed D ∧ ¬(Y : Set S.X) ⊆ D ∧ (Y : Set S.X) ∩ T ⊆ D) : T.Finite := by
  letI := S.M.noetherian
  let R := maximalMembers (inside (closure T))
  have hr (Y : Subvariety S.X) (hY : Y ∈ R) : (Y : Set S.X).Finite := by
    by_contra hn
    obtain ⟨D,hD,hd,ht⟩ := h Y hY.1 hn
    obtain ⟨E,hE,he,hsub⟩ := exists_component_isolation isClosed_closure hY
    have hh := Legendre.TriangleCusp.bounds_join ⟨hD,hd⟩ ⟨hE,he⟩
    refine hh.2 (Subset.trans hY.1 (closure_minimal ?_ hh.1))
    intro x hx
    rcases hsub (subset_closure hx) with h | h
    · exact Or.inl (ht ⟨h,hx⟩)
    exact Or.inr h
  refine ((finite_maximalMembers_inside isClosed_closure).biUnion hr).subset ?_
  intro x hx
  obtain ⟨Y,hy,hle⟩ := exists_maximal_inside isClosed_closure (Z:=point x) (singleton_subset_iff.mpr (subset_closure hx))
  exact mem_iUnion₂.mpr ⟨Y,hy,hle rfl⟩

theorem finite_isolated (hA : IsClosed A) (F : Finset (ℕ × ℕ)) (H : ℝ) :
    {x ∈ A | Isolated V A F H x}.Finite := by
  apply finite_of_proper
  intro Y hy hn
  obtain ⟨D,hD,hd,he⟩ := nonDenseIn V Y F H
  have hY : (Y : Set S.X) ⊆ A := hy.trans (closure_minimal (fun _ h => h.1) hA)
  exact ⟨D,hD,hd,fun x hx => he x hx.1 (extra_of_isolated V A hY hx.1
    (fun h => hn ((finite_singleton _).subset h)) hx.2.2)⟩

theorem exists_isolated (hA : IsClosed A) (hx : point x ∈ optima V.data.e (inside A)) :
    ∃ H, Isolated V A V.detectorFormats H x := by
  letI := S.M.noetherian
  let G := V.markedGroup x x
  let C := V.transported x G
  have ht : point x ∈ maximalMembers (inside (A ∩ C)) := by
    refine ⟨singleton_subset_iff.mpr ⟨hx.1 rfl,V.mem_transported (V.covers x) Subset.rfl⟩,fun Z hz hlt => ?_⟩
    have hg : V.data.g (point x) = V.data.g Z := by
      refine le_antisymm (V.group_mono hlt.le) ?_
      obtain ⟨y,hy,he⟩ := (V.group_isGreatest Z).1
      have hr := V.transported_rank (V.markedGroup_rational (V.covers x)) (hz hy).2
      have hu := (V.group_isGreatest (point x)).2 ⟨x,rfl,rfl⟩
      exact he.symm.le.trans (hr.trans hu)
    have hh := PointSeparator.drop_group V hlt.le (hx.2 Z (fun y hy => (hz hy).1) hlt)
    exact hh.ne hg
  obtain ⟨D,hD,hd,hsub⟩ := exists_component_isolation (hA.inter (V.closedTransported S.smooth x x (V.covers x))) ht
  have hB := V.polarized x x (V.covers x)
  obtain ⟨b,hf⟩ := exists_detector_in_formats V.weight V.label le_rfl hB.basis
  obtain ⟨p,hp⟩ := b.exists_homogeneousWeight hB.basis (torus_le_pointGroup _ _ _)
  have hv := V.balanced_detector (V.covers x) b
  refine ⟨_,b.m,b.k,p,b.v,hf,⟨b.integral,hv,hp⟩,b.ne,?_,le_rfl⟩
  have hn : x ∈ Dᶜ := fun h => hd (singleton_subset_iff.mpr h)
  apply ((V.openPatch x x (V.covers x)).and (S.M.near_of_isOpen hD.isOpen_compl hn)).mono
  intro y hy ha hb
  have hh : V.markedGroup x y ⊆ G := by
    have hT := (PointSeparator.torus_iff (V.polarized x y hy.1) b.integral b.ne).mpr ⟨p,b.integral,hb,hp⟩
    apply pointGroup_le _ _ _ (V.markedGroup_rational (V.covers x))
    exact fun T ht => (b.detects T).mpr (hT ht)
  exact (hsub ⟨ha,V.mem_transported hy.1 hh⟩).resolve_right hy.2

end
end ZilberPink.Coordinates.PointWitness

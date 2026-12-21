import ZilberPink.BKUDualInverse
import ZilberPink.BKUDualPlane
import ZilberPink.ZLBase

/-!
# Disk branches meeting a prescribed open subset of a correspondence
-/

namespace ZilberPink.Coordinates.DualLie

open AffineLine Set Function Filter
open scoped Topology
noncomputable section

variable {P Q : Finset ℂ}

private theorem proper_point {A : ModelObj} {f : A.X → Space P}
    (h : closure (range f) = univ) (u : Space P) : ¬ univ ⊆ f ⁻¹' {u} := by
  intro hh
  have he : closure (range f) ⊆ {u} :=
    closure_minimal (by rintro _ ⟨x,rfl⟩;exact hh (mem_univ x)) isClosed_singleton
  rw [h] at he
  obtain ⟨v,hv⟩ := ((P.finite_toSet.insert (coord u)).infinite_compl).nonempty
  let w := of v (fun hv' => hv (mem_insert_of_mem _ hv'))
  have hw : w = u := he (mem_univ w)
  exact hv (Or.inl (congrArg coord hw))

theorem graph_of_dense {A : ModelObj} {f : A.X → Space P} {g : A.X → Space Q}
    (hf : A.M.RegularInCharts (model P) f) (hg : A.M.RegularInCharts (model Q) g)
    (h₁ : closure (range f) = univ) (h₂ : closure (range g) = univ)
    {H : A.X → Prop} {x : A.X} (hH : A.M.Near x H) :
    ∃ (u : A.X) (c : ℂ → A.X), H u ∧ c (coord (g u)) = u ∧
      ContinuousAt (A.M.point ∘ c) (coord (g u)) ∧ AnalyticAt ℂ (coord ∘ f ∘ c) (coord (g u)) ∧
      deriv (coord ∘ f ∘ c) (coord (g u)) ≠ 0 ∧ ∀ᶠ t in 𝓝 (coord (g u)), coord (g (c t)) = t := by
  have hu : ¬ A.M.Near x (fun y => coord (f y) = coord (f x) ∨ coord (g y) = coord (g x)) := by
    intro he
    have hF : IsClosed (f ⁻¹' {f x}) := isClosed_singleton.preimage hf.continuous
    have hG : IsClosed (g ⁻¹' {g x}) := isClosed_singleton.preimage hg.continuous
    have h := A.M.subset_closed_of_near (Y:=whole A.X) (hF.union hG) (mem_univ x)
      (he.mono fun _ hy _ => hy.imp (fun h => coord_injective h) (fun h => coord_injective h))
    exact (isPreirreducible_iff_isClosed_union_isClosed.mp (whole A.X).isIrreducible.2 _ _ hF hG h).elim
      (proper_point h₁ _) (proper_point h₂ _)
  exact exists_graph_disk (f:=coord ∘ f) (g:=coord ∘ g)
    (fun h => Fuchsian.RealizedFamily.analytic_coord (hf.preservesPlots h))
    (fun h => Fuchsian.RealizedFamily.analytic_coord (hg.preservesPlots h)) hu hH

variable {Y : Subvariety (Plane P Q)}
    (S : SmoothPiece ((ClosedFamily.plane P).product (ClosedFamily.plane Q)) Y)

theorem branch (h₁ : ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P))
    (h₂ : ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q))
    {D : Set (Plane P Q)} (hD : IsClosed D) (hn : ¬ (Y : Set (Plane P Q)) ⊆ D) :
    ∃ (u : S.B.X) (c : ℂ → S.B.X), S.val u ∉ D ∧ c (coord (S.val u).snd) = u ∧
      ContinuousAt (S.B.M.point ∘ c) (coord (S.val u).snd) ∧
      AnalyticAt ℂ (fun t => coord (S.val (c t)).fst) (coord (S.val u).snd) ∧
      deriv (fun t => coord (S.val (c t)).fst) (coord (S.val u).snd) ≠ 0 ∧
      ∀ᶠ t in 𝓝 (coord (S.val u).snd), coord (S.val (c t)).snd = t := by
  obtain ⟨x,hx⟩ : ∃ x, S.val x ∉ D := by
    by_contra! h
    apply hn
    exact S.closure_range.symm.subset.trans (closure_minimal (range_subset_iff.mpr h) hD)
  have h := S.B.M.near_of_isOpen (hD.isOpen_compl.preimage S.regular.continuous) hx
  let f := (model P).regular_fst (model Q)
  let g := (model P).regular_snd (model Q)
  have hf := (S.closure_projection (B:=ClosedFamily.plane P) f).trans
    (congrArg (fun Z : Subvariety (Space P) => (Z : Set (Space P))) h₁)
  have hg := (S.closure_projection (B:=ClosedFamily.plane Q) g).trans
    (congrArg (fun Z : Subvariety (Space Q) => (Z : Set (Space Q))) h₂)
  exact graph_of_dense (f.comp S.regular) (g.comp S.regular) hf hg h

end
end ZilberPink.Coordinates.DualLie

import ZilberPink.AffineLoopPlane
import ZilberPink.AffineLoopReturns

/-!
# Comparing covering kernels from one vertical fiber and the section
-/

namespace ZilberPink.PathCover

open Set Function Path.Homotopic.Quotient
noncomputable section

variable {X Y Ω Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Ω] [TopologicalSpace Z]

theorem PlaneFamily.compare [PathConnectedSpace X] (D : PlaneFamily X) (f : C(D.Total,Y))
    {π : Ω → Y} (hπ : IsCoveringMap π) {σ : Z → D.Total} (hσ : IsCoveringMap σ) (x : X)
    (hs : ∀ β : Path x x, Returns hσ (Path.Homotopic.Quotient.mk (β.map D.base.continuous)) ∧
      Returns hπ (Path.Homotopic.Quotient.mk (β.map (f.comp D.base).continuous)))
    (hv : ∀ α : Path (D.zero x) (D.zero x), Returns hσ (Path.Homotopic.Quotient.mk (α.map (D.line x).continuous)) →
      Returns hπ (Path.Homotopic.Quotient.mk (α.map (f.comp (D.line x)).continuous)))
    {z : D.Total} (γ : Path z z) (h : Returns hσ (Path.Homotopic.Quotient.mk γ)) :
    Returns hπ (Path.Homotopic.Quotient.mk (γ.map f.continuous)) := by
  have hx (δ : Path (D.base x) (D.base x)) (ht : Returns hσ (Path.Homotopic.Quotient.mk δ)) :
      Returns hπ (Path.Homotopic.Quotient.mk (δ.map f.continuous)) := by
    obtain ⟨α,β,he⟩ := D.split δ
    rw [he] at ht
    have ha := hv α ((returns_trans_iff hσ (hs β).1 _).mp ht)
    have hh := congrArg (fun u : Path.Homotopic.Quotient (D.base x) (D.base x) => u.map f) he
    change Path.Homotopic.Quotient.mk (δ.map f.continuous) =
      Path.Homotopic.Quotient.mk (((α.map (D.line x).continuous).trans (β.map D.base.continuous)).map f.continuous) at hh
    rw [hh,Path.map_trans,mk_trans]
    exact (returns_trans_iff hπ (hs β).2 _).mpr ha
  obtain ⟨a⟩ := D.joined_base x z
  have h' : Returns hσ (Path.Homotopic.Quotient.mk ((a.trans γ).trans a.symm)) := by
    rw [mk_trans,mk_trans,mk_symm]
    exact (returns_conjugate_iff hσ _ _).mpr h
  have hk := hx _ h'
  rw [Path.map_trans,Path.map_trans,← Path.map_symm,mk_trans,mk_trans,mk_symm] at hk
  exact (returns_conjugate_iff hπ _ _).mp hk

end
end ZilberPink.PathCover

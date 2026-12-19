import ZilberPink.RelativePuncturesDefs

/-!
# Changing the base point inside a fiber
-/

namespace ZilberPink.PathCover

open Set Path.Homotopic.Quotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X,Y)} {x y : X}

theorem LoopExactAt.transfer (h : LoopExactAt f x) (p : Path x y)
    (he : ∀ t, f (p t) = f x) : LoopExactAt f y := by
  intro γ hγ
  have hy : f y = f x := by simpa using he 1
  have hcon : mk (((p.trans γ).trans p.symm).map f.continuous) = refl (f x) := by
    rw [Path.map_trans,Path.map_trans,← Path.map_symm,mk_trans,mk_trans,mk_symm,hγ,
      trans_refl,trans_symm]
  obtain ⟨δ,hδ,hd⟩ := h _ hcon
  refine ⟨(p.symm.trans δ).trans p,?_,?_⟩
  · intro t
    have ht := mem_range_self (f := ((p.symm.trans δ).trans p : _ → X)) t
    rw [Path.trans_range,Path.trans_range,Path.symm_range] at ht
    rw [hy]
    rcases ht with ((⟨u,hu⟩ | ⟨u,hu⟩) | ⟨u,hu⟩)
    · exact (congrArg f hu.symm).trans (he u)
    · exact (congrArg f hu.symm).trans (hδ u)
    · exact (congrArg f hu.symm).trans (he u)
  · simp only [mk_trans,mk_symm,hd,trans_assoc,symm_trans,trans_refl]
    rw [← trans_assoc,symm_trans,refl_trans]

end ZilberPink.PathCover

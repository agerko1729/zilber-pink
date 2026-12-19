import ZilberPink.CoverLoopExact
import ZilberPink.RelativePuncturesTransfer

/-!
# Passing exactness to a larger space

If every loop comes from a smaller space, fiber representatives
can be pushed forward. When the base is enlarged too, a section
corrects a loop whose projection might contract only on the
larger base.
-/

namespace ZilberPink.PathCover

open Path.Homotopic.Quotient Set Filter Function
open scoped Topology

variable {X Y A B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A] [TopologicalSpace B] {p : C(X,Y)} {q : C(A,B)} {i : C(X,A)} {x : X}

private theorem exists_representative (hi : Surjective (FundamentalGroup.map i x)) (γ : Path (i x) (i x)) :
    ∃ δ : Path x x, mk (δ.map i.continuous) = mk γ := by
  obtain ⟨u,hu⟩ := hi (.fromPath (mk γ))
  obtain ⟨δ,hδ⟩ := mk_surjective u.toPath
  have he : FundamentalGroup.fromPath (mk δ) = u := hδ
  rw [← he] at hu
  exact ⟨δ,hu⟩

theorem LoopExactAt.of_surjective (h : LoopExactAt (q.comp i) x)
    (hi : Surjective (FundamentalGroup.map i x)) : LoopExactAt q (i x) := by
  intro γ hγ
  obtain ⟨α,he⟩ := exists_representative hi γ
  have ht : mk (α.map (q.comp i).continuous) = refl (q (i x)) :=
    (congrArg (fun u : Path.Homotopic.Quotient (i x) (i x) => u.map q) he).trans hγ
  obtain ⟨δ,hδ,hd⟩ := h α ht
  exact ⟨δ.map i.continuous,hδ,(congrArg (fun u : Path.Homotopic.Quotient x x => u.map i) hd).trans he⟩

theorem LoopExactAt.of_isolated [T1Space Y] (g : C(Y,B)) (h : LoopExactAt (g.comp p) x)
    (hi : ∀ᶠ y in 𝓝 (p x), g y = g (p x) → y = p x) : LoopExactAt p x := by
  intro γ hγ
  obtain ⟨δ,hδ,hd⟩ := h γ (congrArg (fun u : Path.Homotopic.Quotient (p x) (p x) => u.map g) hγ)
  let S := (p ∘ δ) ⁻¹' {p x}
  have hf := p.continuous.comp δ.continuous
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hm : Tendsto (p ∘ δ) (𝓝 t) (𝓝 (p x)) := by
      rw [← (show (p ∘ δ) t = p x from ht)]
      exact hf.tendsto t
    exact (hm.eventually hi).mono fun u hu => hu (hδ u)
  have he : S = univ := IsClopen.eq_univ ⟨isClosed_singleton.preimage hf,ho⟩
    (show S.Nonempty from ⟨0,congrArg p δ.source⟩)
  exact ⟨δ,fun t => he.symm.subset (mem_univ t),hd⟩

theorem LoopExactAt.extend_section (h : LoopExactAt p x)
    (hi : Surjective (FundamentalGroup.map i x)) (j : C(Y,B)) (s : C(Y,X)) (r : C(B,A))
    (he : ∀ y, q (i y) = j (p y)) (hs : RightInverse s p)
    (hr : ∀ y, i (s y) = r (j y)) (hx : x = s (p x)) :
    LoopExactAt q (i x) := by
  intro γ hγ
  obtain ⟨α,hα⟩ := exists_representative hi γ
  let β := (α.map (s.comp p).continuous).cast hx hx
  have hβ : β.map p.continuous = α.map p.continuous := Path.ext (funext fun t => hs (p (α t)))
  have hh : mk ((α.trans β.symm).map p.continuous) = Path.Homotopic.Quotient.refl (p x) := by
    rw [Path.map_trans,← Path.map_symm,hβ,mk_trans,mk_symm,trans_symm]
  obtain ⟨δ,hδ,hd⟩ := h _ hh
  have hc : mk ((α.map i.continuous).map q.continuous) = refl (q (i x)) := by
    rw [mk_map,hα,← mk_map]
    exact hγ
  have hβ' : mk (β.map i.continuous) = refl (i x) := by
    have hrel := Path.Homotopic.Quotient.eq.mp
      (congrArg (fun u : Path.Homotopic.Quotient (q (i x)) (q (i x)) => u.map r) hc)
    have h₁ : (β.map i.continuous).toContinuousMap =
        (((α.map i.continuous).map q.continuous).map r.continuous).toContinuousMap := by
      ext t
      exact (hr _).trans (congrArg r (he _).symm)
    have h₂ : (Path.refl (i x)).toContinuousMap = (Path.refl (r (q (i x)))).toContinuousMap := by
      ext t
      exact (congrArg i hx).trans ((hr _).trans (congrArg r (he x).symm))
    apply Path.Homotopic.Quotient.eq.mpr
    change (β.map i.continuous).toContinuousMap.HomotopicRel (Path.refl (i x)).toContinuousMap {0,1}
    rw [h₁,h₂]
    exact hrel
  refine ⟨δ.map i.continuous,fun t => (he _).trans ((congrArg j (hδ t)).trans (he _).symm),?_⟩
  rw [mk_map,hd,← mk_map,Path.map_trans,← Path.map_symm,mk_trans,mk_symm,hβ']
  exact (trans_refl _).trans hα

end ZilberPink.PathCover

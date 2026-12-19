import ZilberPink.RelativePuncturesDefs
import ZilberPink.AAGRestriction

/-!
# Lifting a vertical representative through a covering
-/

namespace ZilberPink.PathCover

open Path.Homotopic.Quotient

variable {X Y B W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace W] {f : C(Y,B)} {g : C(X,W)} {p : C(X,Y)}

theorem LoopExactAt.comp_cover {x : X} (h : LoopExactAt f (p x)) (hp : IsCoveringMap p) :
    LoopExactAt (f.comp p) x := by
  intro γ hγ
  obtain ⟨α,hα,he⟩ := h (γ.map p.continuous) hγ
  let F := hp.liftPath α.toContinuousMap x α.source
  have hF : F 0 = x := hp.liftPath_zero ..
  have hf : p.comp F = α.toContinuousMap := ContinuousMap.ext fun t =>
    congrFun (hp.liftPath_lifts α.toContinuousMap x α.source) t
  have hh : F.HomotopicRel γ.toContinuousMap {0,1} := by
    apply (hp.homotopicRel_iff_comp ⟨0,.inl rfl,hF.trans γ.source.symm⟩).mpr
    change (p.comp F).HomotopicRel (γ.map p.continuous).toContinuousMap {0,1}
    rw [hf]
    exact Path.Homotopic.Quotient.eq.mp he
  have hFx : F 1 = x := by
    obtain ⟨H⟩ := hh
    exact (H.eq_fst 0 (.inr rfl)).symm.trans ((H.eq_snd 0 (.inr rfl)).trans γ.target)
  refine ⟨⟨F,hF,hFx⟩,fun t => ?_,Path.Homotopic.Quotient.eq.mpr hh⟩
  change f ((p.comp F) t) = f (p x)
  rw [hf]
  exact hα t

theorem LoopExactAt.of_comp {j : C(W,B)} {x : X} (h : LoopExactAt (j.comp g) x)
    (hj : Function.Injective j) : LoopExactAt g x := by
  intro γ hγ
  obtain ⟨α,hα,he⟩ := h γ (congrArg (fun u : Path.Homotopic.Quotient (g x) (g x) => u.map j) hγ)
  exact ⟨α,fun t => hj (hα t),he⟩

theorem LoopExact.of_cover (h : LoopExact f) {j : C(W,B)} (hp : IsCoveringMap p)
    (hj : Function.Injective j) (he : ∀ x, f (p x) = j (g x)) : LoopExact g := by
  intro x
  have ht := (h (p x)).comp_cover hp
  rw [show f.comp p = j.comp g from ContinuousMap.ext he] at ht
  exact ht.of_comp hj

theorem LoopExact.of_homeomorph (h : LoopExact f) (p : X ≃ₜ Y) (j : W ≃ₜ B)
    (he : ∀ x, f (p x) = j (g x)) : LoopExact g :=
  h.of_cover (p := ⟨p,p.continuous⟩) (j := ⟨j,j.continuous⟩) (by
    intro y
    let U := (Set.univ : Set Y)
    let e := ((Homeomorph.Set.univ X).trans p).trans (Homeomorph.Set.univ Y).symm
    have ht : IsEvenlyCovered p y Unit :=
      ⟨inferInstance,U,Set.mem_univ _,isOpen_univ,isOpen_univ,e.trans (Homeomorph.prodUnique U Unit).symm,
        fun _ => rfl⟩
    exact ht.to_isEvenlyCovered_preimage) j.injective he

end ZilberPink.PathCover

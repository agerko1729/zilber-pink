import ZilberPink.ScottLoops
import ZilberPink.ScottAxis
import ZilberPink.ScottTransitions
import ZilberPink.ScottPlaces

/-!
# Every punctured plane has a generating circuit of meridians
-/

namespace ZilberPink.Scott

open Set Function PathCover Energy.Hermitian Energy.Cut RiemannCover RiemannCover.Inertia
noncomputable section

private theorem from_transitions {F : Type} [Group F] {k : ℕ} (B : Fin (k+1) → F)
    (hb : B 0 = 1) (hg : Subgroup.closure (range B) = ⊤) :
    Nonempty (Circuit (Fin.snoc (fun i : Fin k => B i.succ * (B i.castSucc)⁻¹) (B (Fin.last k)))) := by
  let x : Fin (k+1+1) → F := Fin.snoc (fun i => (B i)⁻¹) 1
  have he (i : Fin (k+1)) : x i.castSucc = (B i)⁻¹ := Fin.snoc_castSucc ..
  have hf : x (Fin.last (k+1)) = 1 := Fin.snoc_last ..
  refine ⟨⟨x,?_,hf,?_,top_unique ?_⟩⟩
  · simpa [hb] using he 0
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · left
      rw [show (Fin.last k).succ = Fin.last (k+1) from rfl,hf,he,Fin.snoc_last,inv_mul_cancel]
    right
    rw [show j.castSucc.succ = j.succ.castSucc from rfl,he,he,Fin.snoc_castSucc,inv_mul_cancel_left]
  rw [← hg]
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨i,rfl⟩
  have h : (B i)⁻¹ ∈ Subgroup.closure (range x) := Subgroup.subset_closure ⟨i.castSucc,he i⟩
  exact (Subgroup.inv_mem_iff _).mp h

theorem exists_meridianCircuit {P : Finset ℂ} (z : punctured P) :
    Nonempty (MeridianCircuit z (P.card+1)) := by
  obtain ⟨A,h,ha,hh,hg⟩ := exists_axis P
  have hi : InjOn A.x (P : Set ℂ) := by
    intro p hp q hq he
    by_contra hn
    have hd := hg p hp q hq hn
    rw [he,sub_self,abs_zero] at hd
    exact hh.not_ge hd
  obtain ⟨p,hp,hm⟩ := exists_order P A hi
  have hinj : Injective p := fun _ _ e => hm.injective (congrArg A.x e)
  have hp' (i) : p i ∈ (P : Set ℂ) := hp ▸ mem_range_self i
  have hg' (i j : Fin P.card) (he : i ≠ j) := hg _ (hp' i) _ (hp' j) (hinj.ne he)
  letI := punctured_simplyConnected P z
  obtain ⟨S,T,B,hs,ht,hz,hB,hgen⟩ :=
    exists_transitions (punctured_rightDeck P z) rfl hp hm hh hg'
  obtain ⟨c⟩ := from_transitions B hz hgen
  let a : Fin (P.card+1) → Place := Fin.snoc (some ∘ p) none
  have hd : Injective a := Fin.snoc_injective_of_injective (fun _ _ e => hinj (Option.some.inj e))
    (by rintro ⟨j,hj⟩; cases hj)
  have hl : range a = insert none (some '' (P : Set ℂ)) := by
    unfold a
    rw [Fin.range_snoc,range_comp,hp]
  refine ⟨⟨a,hd,hl,_,c,fun i => ?_⟩⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [a,Fin.snoc_last,hz,inv_one,mul_one] using infinity_loop ha hp hs ht hB
  simpa only [a,Fin.snoc_castSucc,comp_apply] using finite_loops ha hp hs ht hB hh hm hg' j

end
end ZilberPink.Scott

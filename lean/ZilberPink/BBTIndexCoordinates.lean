import ZilberPink.BBTIndexRepresent
import ZilberPink.BBTIndexSeparator

/-!
# A finite global coordinate system recovering prescribed germs at every point
-/

namespace ZilberPink.RiemannCover.LineProjection

open Set Filter Function Coordinates PathCover
open scoped Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] (B : LineProjection Ω)

theorem finite_bad : (B.goodᶜ).Finite := by
  refine (B.P.finite_toSet.biUnion fun t _ => B.finite t).subset ?_
  exact fun x hx => mem_iUnion₂.mpr ⟨B.j x,not_not.mp hx,rfl⟩

variable [T2Space Ω]

theorem exists_coordinates (k : Ω → ℕ) (v : ∀ x, Fin (k x) → Ω → ℂ)
    (hv : ∀ x i, B.Admissible (v x i) x) :
    ∃ (m : ℕ) (F : Fin m → Ω → ℂ), (∀ i, B.Controlled (F i)) ∧ Injective (B.pos F) ∧
      ∀ x i, B.Represents F (v x i) x := by
  classical
  obtain ⟨n,f,hf,hi⟩ := B.exists_separators
  obtain ⟨s,hs⟩ := B.P.finite_toSet.exists_notMem
  obtain ⟨j,hj⟩ := hi ⟨s,hs⟩
  let T := (B.goodᶜ : Set Ω)
  letI : Fintype T := B.finite_bad.fintype
  let I := Σ x : T, Option (Fin (k x.val))
  let w : I → Ω → ℂ := fun t => t.2.elim (fun _ => 1) (v t.1.val)
  have hw (t : I) : B.Admissible (w t) t.1.val := by
    rcases t with ⟨x,_ | i⟩
    · exact B.admissible_const 1 _
    exact hv _ i
  choose g hg he hz hr using fun t : I => (hw t).exists_lift (not_not.mp t.1.property) (hf j) hj
  let A := Fin n ⊕ I
  let e := Fintype.equivFin A
  let F := Sum.elim f g ∘ e.symm
  have hf' (i) : f i ∈ range F := ⟨e (.inl i),by simp [F]⟩
  have hg' (i) : g i ∈ range F := ⟨e (.inr i),by simp [F]⟩
  refine ⟨_,F,?_,?_,?_⟩
  · intro i
    change B.Controlled (Sum.elim f g (e.symm i))
    rcases e.symm i with a | b
    · exact hf a
    exact hg b
  · intro x y h
    have hxy : B.j x = B.j y := congrFun h 0
    have hval (u) (hu : u ∈ range F) : u x = u y := by
      obtain ⟨i,rfl⟩ := hu
      exact congrFun h i.succ
    by_cases hx : x ∈ B.good
    · let t : punctured B.P := ⟨B.j x,hx⟩
      obtain ⟨i,hi'⟩ := hi t
      let a : B.good := ⟨x,hx⟩
      let b : B.good := ⟨y,show B.j y ∉ B.P from hxy ▸ hx⟩
      obtain ⟨u,hu⟩ := B.sheets.list_surj (rfl : B.π a = t)
      obtain ⟨w,hw⟩ := B.sheets.list_surj (show B.π b = t from Subtype.ext hxy.symm)
      change B.sheets.list t u = a at hu
      have hh : u = w := hi' (by simpa only [comp_apply,hu,hw] using hval _ (hf' i))
      exact congrArg Subtype.val (hu.symm.trans (hh ▸ hw))
    by_contra hn
    let t : I := ⟨⟨x,hx⟩,none⟩
    exact one_ne_zero ((he t).symm.trans ((hval _ (hg' t)).trans (hz t y hxy.symm (Ne.symm hn))))
  intro x i
  by_cases hx : x ∈ B.good
  · exact ((hv x i).2.self_of_nhds hx).represents F
  let t : I := ⟨⟨x,hx⟩,some i⟩
  exact hr t _ F (hg' t) (hf' j)

end
end ZilberPink.RiemannCover.LineProjection

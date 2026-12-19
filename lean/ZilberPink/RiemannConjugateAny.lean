import ZilberPink.RiemannConjugateFull

/-!
# Conjugates of arbitrary finite coordinate presentations
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Moments

variable {P Q : Finset ℂ} {n m : ℕ} (M : Model P n)

theorem Model.conjugate_exists (σ : ℂ ≃+* ℂ) (hσ : ∀ z, z ∈ P ↔ σ z ∈ Q) :
    ∃ N : Model Q n, M.Conjugate σ N := by
  obtain ⟨m,F,hF⟩ := M.S.exists_distinct_coordinates M.S.separators
  let A := Model.of (M.enlarge F)
  have h : ∀ t, ∃ k, Injective (fun i => A.F.v (A.S.list t i) k) := by
    intro t
    obtain ⟨k,hk⟩ := hF t
    refine ⟨Fin.natAdd n k,?_⟩
    change Injective (fun i => Fin.append (M.F.v (M.S.list t i)) (F.v (M.S.list t i)) (Fin.natAdd n k))
    simpa only [Fin.append_right] using hk
  obtain ⟨N,e⟩ := A.conjugate_of_distinct σ hσ h
  let f (y : N.Ω) (i : Fin n) := N.F.v y (Fin.castAdd m i)
  have he (x : M.Ω) (i) : f (e.map x) i = σ (M.F.v x i) := by
    have hk := congrFun (e.pos x) (Fin.castAdd m i).succ
    change f (e.map x) i = σ (Fin.append _ _ (Fin.castAdd m i)) at hk
    rwa [Fin.append_left] at hk
  have hf (x y : N.Ω) (hp : N.π x = N.π y) (hv : f x = f y) : x = y := by
    obtain ⟨u,rfl⟩ := e.equiv.surjective x
    obtain ⟨v,rfl⟩ := e.equiv.surjective y
    apply congrArg e.map
    apply M.F.separates u v
    · exact Subtype.ext (σ.injective ((e.proj u).symm.trans ((congrArg Subtype.val hp).trans (e.proj v))))
    exact funext fun i => σ.injective ((he u i).symm.trans ((congrFun hv i).trans (he v i)))
  let L : N.S.CoordinatesOn n := ⟨f,fun i => N.F.controlled _,hf⟩
  have hl (x : M.Ω) : L.pos (e.map x) = σ ∘ M.F.pos x := by
    funext i
    cases i using Fin.cases with
    | zero => exact e.proj x
    | succ j => exact he x j
  refine ⟨Model.of L,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,hl x⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := e.equiv.surjective x
  exact ⟨_,mem_range_self y,(hl y).symm⟩

theorem Model.hasConjugates : M.HasConjugates := M.conjugate_exists

end
end ZilberPink.RiemannCover

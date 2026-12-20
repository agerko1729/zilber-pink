import ZilberPink.FrickeIdealFrame

/-!
# Resolving the identity by orthogonal projections to invariant subspaces
-/

namespace ZilberPink.Fuchsian.FrickeIdeal

open Coordinates Matrix Module Set
noncomputable section

variable {r n : ℕ} {B : LinearMap.BilinForm ℂ (Vec r)} {G : Set (Mat r)}

private theorem all_of_span {M : Type} [AddCommGroup M] [Module ℂ M] (U : Fin n → Submodule ℂ M)
    (h : ⨆ i, U i = ⊤) {P : M → Prop} (hp : ∀ i x, x ∈ U i → P x) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (w : M) : P w :=
  Submodule.iSup_induction (motive:=P) U (show w ∈ ⨆ i, U i by rw [h];trivial) hp hz ha

theorem exists_description (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hG : ∀ T ∈ G, ∀ v w, B (T.mulVec v) (T.mulVec w) = B v w)
    (U : Fin n → Submodule ℂ (Vec r)) (ht : ⨆ i, U i = ⊤)
    (ho : ∀ i j, i ≠ j → ∀ v ∈ U i, ∀ w ∈ U j, B v w = 0)
    (hd : ∀ i, finrank ℂ (U i) ≤ 3) (hi : ∀ i T, T ∈ G → MapsTo T.mulVec (U i) (U i)) :
    Nonempty (FrickeBlock.Description G) := by
  have hN (i v) (hv : v ∈ U i) (hh : ∀ w ∈ U i, B v w = 0) : v = 0 := by
    apply hn.1 v
    refine all_of_span U ht ?_ (map_zero _) (by intros; simp_all only [map_add,add_zero])
    intro j w hw
    by_cases he : i = j
    · exact hh w (he.symm ▸ hw)
    exact ho i j he v hv w hw
  choose E hE hA using fun i => exists_embedding hs (U i) (hN i)
  have hp (i T) (h : T ∈ G) : (E i).Preserves T := by
    rw [ComplexEmbedding.preserves_iff,hE]
    exact hi i T h
  refine ⟨⟨n,fun i => finrank ℂ (U i),E,hd,?_,hp,fun i _ T h => (hA i).orthogonal (hp i T h) (hG T h)⟩⟩
  apply Matrix.ext_iff_mulVec.mpr
  let A := ∑ i, (E i).A * (E i).L
  have he : ∀ v, A.mulVec v = v := by
    refine all_of_span U ht ?_ A.mulVec_zero (fun x y hx hy => by rw [mulVec_add,hx,hy])
    intro i v hv
    have hz (j) (hj : j ≠ i) : (E j).L.mulVec v = 0 := by
      ext a
      rw [hA j a v]
      apply ho j i hj _ _ _ hv
      apply (hE j).le
      rw [← Matrix.mulVec_single_one]
      exact (E j).mem_space _
    unfold A
    rw [sum_mulVec,Finset.sum_eq_single i]
    · rw [← mulVec_mulVec]
      exact (E i).project ((hE i).symm ▸ hv)
    · intro j _ hj
      rw [← mulVec_mulVec,hz j hj,mulVec_zero]
    simp
  exact fun v => (he v).trans (one_mulVec v).symm

end
end ZilberPink.Fuchsian.FrickeIdeal

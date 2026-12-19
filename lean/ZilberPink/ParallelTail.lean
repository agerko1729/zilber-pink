import ZilberPink.ReachableTests

/-!
# Pulling strict polynomial tests back by selection of coordinates
-/

namespace ZilberPink.Precision.Locus

open Set MvPolynomial Coordinates RealSampling Separation
noncomputable section

variable {n m k : ℕ} (i : Fin n ↪ Fin m)

def pairEmb : Fin (n+n) ↪ Fin (m+m) :=
  finSumFinEquiv.symm.toEmbedding.trans ((i.sumMap i).trans finSumFinEquiv.toEmbedding)

theorem pair_comp (v : Vec m) : pair v ∘ pairEmb i = pair (v ∘ i) := by
  funext j
  induction j using Fin.addCases with
  | left j => simp [pairEmb,Function.Embedding.sumMap,pair]
  | right j =>
    change Fin.append v (star v) (finSumFinEquiv (Sum.map i i (finSumFinEquiv.symm (Fin.natAdd n j)))) =
      Fin.append (v ∘ i) (star (v ∘ i)) (Fin.natAdd n j)
    rw [finSumFinEquiv_symm_apply_natAdd,Sum.map_inr,finSumFinEquiv_apply_right,Fin.append_right,Fin.append_right]
    rfl

def projectTests (P : Finset (JetRing (n+n))) : Finset (JetRing (m+m)) :=
  P.image (rename (pairEmb i))

theorem positive_projectTests (P : Finset (JetRing (n+n))) (v : Vec m) :
    v ∈ positive (projectTests i P) ↔ v ∘ i ∈ positive P := by
  simp only [projectTests,positive,mem_setOf_eq,Finset.forall_mem_image,eval_rename,pair_comp]

theorem tests_rename {p : JetRing n} (hp : p ∈ Precision.tests (Fin n) k) : rename i p ∈ Precision.tests (Fin m) k := by
  obtain ⟨K,hK,hF,σ,q,hr,hq,hc,rfl⟩ := hp
  letI := hK
  letI := hF
  refine ⟨K,hK,hF,σ,rename i q,hr,(totalDegree_rename_le _ _).trans hq,?_,by rw [map_rename]⟩
  intro s
  by_cases hs : (rename i q).coeff s = 0
  · rw [hs,Height.logHeight₁_zero]
    positivity
  obtain ⟨e,rfl,_⟩ := coeff_rename_ne_zero _ _ _ hs
  rw [coeff_rename_mapDomain _ i.injective]
  exact hc e

theorem projectTests_cost {P : Finset (JetRing (n+n))} (hp : ∀ p ∈ P, p ∈ Precision.tests _ k) :
    ∀ p ∈ projectTests i P, p ∈ Precision.tests _ k := by
  intro p h
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
  exact tests_rename _ (hp q hq)

end
end ZilberPink.Precision.Locus

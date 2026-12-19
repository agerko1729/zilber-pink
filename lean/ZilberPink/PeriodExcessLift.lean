import ZilberPink.PeriodExcessOpen

/-!
# Spreading injectivity of an algebraic relation with a fixed coordinate projection
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
open Topology

variable (M : ProjectiveModel X n) {j : Fin n} {d : ℕ} {q : Fin d → Fin n} {R : Set (M.Product M)}

/-- The off-diagonal collisions form a locally closed set. Its closure
cuts out all possible failures of pairwise injectivity on the diagonal. -/
theorem exists_open_injective (hR : IsClosed R) {x : X} (hj : M.rep x j ≠ 0) {S : Set X}
    (hs : M.Near x (· ∈ S))
    (hi : ∀ a ∈ S, ∀ b ∈ S, Product.mk a b ∈ R → M.chart j a ∘ q = M.chart j b ∘ q → a = b) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, M.rep y j ≠ 0 ∧
      M.Near y (fun a => Product.mk a y ∈ R → M.chart j a ∘ q = M.chart j y ∘ q → a = y) := by
  let E := M.collisions univ j q ∩ R
  have hc : IsLocallyClosed E :=
    (M.locallyClosed_collisions isOpen_univ.isLocallyClosed j q).inter hR.isLocallyClosed
  have hd : ∀ t ∈ E, M.rep t.fst j ≠ 0 ∧ M.rep t.snd j ≠ 0 := fun _ h => ⟨h.1.2.2.1,h.1.2.2.2.1⟩
  let U := {y | M.rep y j ≠ 0 ∧ Product.mk y y ∉ closure E}
  have ho : IsOpen U := (M.isClosed_rep_ker (LinearMap.proj j)).isOpen_compl.inter (isClosed_closure.isOpen_compl.preimage M.regular_diagonal.continuous)
  refine ⟨U,ho,⟨hj,?_⟩,fun y hy => ?_⟩
  · apply (M.notMem_pairClosure_iff hc hd x hj).mpr
    obtain ⟨W,hw,hm⟩ := hs.in_chart hj
    refine ⟨W,hw,fun t ht ha hb => ?_⟩
    obtain ⟨_,_,h₁,h₂,he,hn⟩ := ht.1
    exact hn (hi _ (hm _ h₁ ha) _ (hm _ h₂ hb) ht.2 he)
  obtain ⟨W,hw,hm⟩ := (M.notMem_pairClosure_iff hc hd y hy.1).mp hy.2
  refine ⟨hy.1,j,hy.1,W,hw,fun a ha ha' he he' => ?_⟩
  by_contra hn
  exact hm ⟨a,y⟩ ⟨⟨mem_univ _,mem_univ _,ha,hy.1,he',hn⟩,he⟩ ha' (mem_of_mem_nhds hw)

end ProjectiveModel
end
end ZilberPink.Coordinates

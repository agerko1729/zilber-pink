import ZilberPink.ABAPower
import ZilberPink.FFAxes
import ZilberPink.MOSmall

/-!
# Monodromy Lie dimension of an external sum
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Module HodgeSum
open scoped Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m r s : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m} (V : Variation M r) (W : Variation N s)
    (hw : W.weight = V.weight) (x : M.Product N)

private theorem projects_monodromy {u : X} {v : Y} (P : MTQuotient r s)
    (h : ∀ g ∈ V.monodromyGroup u, ∃ j ∈ W.monodromyGroup v, P.q * g.l = j.l * P.q)
    {T : Mat r} (ht : T ∈ lie (V.algebraicMonodromy u)) :
    P.Respects T ∧ P.l T ∈ lie (W.algebraicMonodromy v) := by
  have hg : V.algebraicMonodromy u ⊆
      {A | A.det ≠ 0 ∧ P.Respects A ∧ P.l A ∈ W.algebraicMonodromy v} := by
    apply matrixClosure_le _ (P.rational_preimage (W.rational_algebraicMonodromy v))
    intro g hg
    obtain ⟨j,hj,he⟩ := h g hg
    refine ⟨Matrix.det_ne_zero_of_right_inverse g.lv,?_,?_⟩
    · rw [MTQuotient.Respects,P.l_eq he]
      exact he
    rw [P.l_eq he]
    exact mem_matrixClosure _ hj
  exact ⟨P.respects_lie_of_forall (fun _ h => (hg h).2.1) ht,P.maps_lie_of_mapsTo (fun _ h => (hg h).2.2) ht⟩

theorem productSum_lie {T : Mat (s+r)} (ht : T ∈ lie ((V.productSum W hw).algebraicMonodromy x)) :
    (projLeft s r).l T ∈ lie (W.algebraicMonodromy x.snd) ∧
    (projRight s r).l T ∈ lie (V.algebraicMonodromy x.fst) ∧
    T = block ((projLeft s r).l T) ((projRight s r).l T) := by
  have hl := projects_monodromy (V.productSum W hw) W (v := x.snd) (projLeft s r) (by
    rintro _ ⟨γ,rfl⟩
    refine ⟨_,⟨(M.regular_snd N).onPath γ,rfl⟩,?_⟩
    rw [productSum_transport,project_left]) ht
  have hr := projects_monodromy (V.productSum W hw) V (v := x.fst) (projRight s r) (by
    rintro _ ⟨γ,rfl⟩
    refine ⟨_,⟨(M.regular_fst N).onPath γ,rfl⟩,?_⟩
    rw [productSum_transport,project_right]) ht
  exact ⟨hl.2,hr.2,eq_block_of_respects hl.1 hr.1⟩

theorem block_mem_productSum_lie {A : Mat r} {B : Mat s}
    (ha : A ∈ lie (V.algebraicMonodromy x.fst)) (hb : B ∈ lie (W.algebraicMonodromy x.snd)) :
    block B A ∈ lie ((V.productSum W hw).algebraicMonodromy x) := by
  obtain ⟨f,hf,hf',hfa⟩ := ha
  obtain ⟨g,hg,hg',hga⟩ := hb
  refine ⟨fun t => block (g t) (f t),by simp only [hg,hf,block_one],?_,?_⟩
  · exact (hf'.and hg').mono fun t h => V.productSum_algebraicMonodromy W hw x h.1 h.2
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [block_ll,block_lr,block_rl,block_rr]
  · exact hga _ _
  · exact ⟨analyticAt_const,deriv_const _ _⟩
  · exact ⟨analyticAt_const,deriv_const _ _⟩
  exact hfa _ _

theorem productSum_monodromyDimension :
    (V.productSum W hw).monodromyDimension x = W.monodromyDimension x.snd + V.monodromyDimension x.fst := by
  let A := lieSpace (W.rational_algebraicMonodromy x.snd)
  let B := lieSpace (V.rational_algebraicMonodromy x.fst)
  let J := lieSpace ((V.productSum W hw).rational_algebraicMonodromy x)
  let F := ((projLeft s r).l.comp J.subtype).codRestrict A (fun T => (V.productSum_lie W hw x T.property).1)
  let G := ((projRight s r).l.comp J.subtype).codRestrict B (fun T => (V.productSum_lie W hw x T.property).2.1)
  have hi : Function.Injective (F.prod G) := by
    intro U T h
    have hl := congrArg (fun u : A × B => u.1.val) h
    have hr := congrArg (fun u : A × B => u.2.val) h
    apply Subtype.ext
    rw [(V.productSum_lie W hw x U.property).2.2,(V.productSum_lie W hw x T.property).2.2]
    exact congrArg₂ block hl hr
  have hs : Function.Surjective (F.prod G) := by
    rintro ⟨a,b⟩
    refine ⟨⟨block a.val b.val,V.block_mem_productSum_lie W hw x b.property a.property⟩,?_⟩
    exact Prod.ext (Subtype.ext ((projLeft s r).l_eq (project_left _ _)))
      (Subtype.ext ((projRight s r).l_eq (project_right _ _)))
  change finrank ℂ J = finrank ℂ A + finrank ℂ B
  rw [(LinearEquiv.ofBijective (F.prod G) ⟨hi,hs⟩).finrank_eq,finrank_prod]

end
end ZilberPink.Coordinates.Variation

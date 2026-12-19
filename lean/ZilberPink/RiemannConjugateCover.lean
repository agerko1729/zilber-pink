import ZilberPink.RiemannArithmeticGalois

/-!
# Connectedness of the conjugate and covering property of a map between presentations
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
variable {P : Finset ℂ} {z : punctured P} {n m : ℕ} {M : Model P n} {N : Model P m}

theorem Arrow.cover (A : Arrow M N) : IsCoveringMap A.map := by
  have he : N.π ∘ A.map = M.π := funext A.proj
  have ho := (he.symm ▸ M.S.cover.isLocalHomeomorph : IsLocalHomeomorph (N.π ∘ A.map)).of_comp
    N.S.cover.isLocalHomeomorph A.continuous
  have hM : IsProperMap M.π := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨M.S.cover.continuous,Characters.Equation.closed_constant_fibers M.S.cover.isLocalHomeomorph M.S.size,
      fun t => (M.S.size t).1.isCompact⟩
  have hc := (isProperMap_of_comp_of_t2 A.continuous N.S.cover.continuous (he.symm ▸ hM)).isClosedMap
  intro x
  have hf : (A.map ⁻¹' {x}).Finite := (M.S.size (N.π x)).1.subset fun y hy =>
    (A.proj y).symm.trans (congrArg N.π hy)
  refine hc.isEvenlyCovered_of_openPartialHomeomorph hf fun y _ => ?_
  obtain ⟨f,hf',hf''⟩ := ho y
  exact ⟨f,hf',hf''.symm⟩

theorem Model.turn_joined (u : M.layer z) (a : Completed z) : Joined u.val (M.turn z a u).val := by
  have ht := (M.continuous_turn z u).continuousAt.eventually ((isOpen_discrete {M.turn z a u}).eventually_mem rfl)
  obtain ⟨_,hg,⟨g,rfl⟩⟩ := mem_closure_iff_nhds.mp (Trace.dense_eta _ a) _ ht
  have hh : (M.turn z a u).val ∈ reachedFiber M.π u.val := by
    rw [← orbit_eq_reachedFiber M.S.cover u]
    refine ⟨_,⟨g,?_⟩,rfl⟩
    change M.turn z (Trace.eta _ g) u = _ at hg
    rwa [M.turn_eta] at hg
  exact hh.2

theorem Model.Conjugate.path [PathConnectedSpace M.Ω] {N : Model P n} {σ : baseAut z}
    (h : M.Conjugate σ.val N) (u : M.layer z) : PathConnectedSpace N.Ω := by
  letI := pathConnected_punctured P
  let v := h.lift σ.property.1 u
  have ht (w : N.layer z) : Joined v.val w.val := by
    obtain ⟨b,rfl⟩ := h.lift_surjective σ.property.1 w
    obtain ⟨g,hg⟩ := M.permutes_reaches z (u := u) (v := b) (PathConnectedSpace.joined _ _)
    have hj := matches_profiniteAction z σ (Trace.eta _ g) n M N h u
    rw [M.turn_eta,hg] at hj
    rw [hj]
    exact Model.turn_joined v _
  have ha (y : N.Ω) : Joined v.val y := by
    let p := PathConnectedSpace.somePath (N.π y) z
    let l := N.S.cover.liftPath p.toContinuousMap y p.source
    have he : N.π (l 1) = z := (congrFun (N.S.cover.liftPath_lifts p.toContinuousMap y p.source) 1).trans p.target
    have hl : Joined y (l 1) := ⟨⟨l,N.S.cover.liftPath_zero ..,rfl⟩⟩
    exact (ht ⟨l 1,he⟩).trans hl.symm
  exact ⟨⟨v.val⟩,fun x y => (ha x).symm.trans (ha y)⟩

end
end ZilberPink.RiemannCover

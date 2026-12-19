import ZilberPink.YRSquare

/-!
# Simple coefficient blocks of the Betti square

The actual loop action has finitely many simple invariant
subspaces. Each admits a loop-equivariant projection.
Together their ranges span the square and each projected
reference vector is nonzero.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs)

def BlockInvariant (U : Submodule ℂ (Vec B.s)) : Prop :=
  ∀ e ∈ B.sub.variation.monodromyGroup ⟨z,z⟩, MapsTo e.l.mulVec U U

def SimpleBlock (U : Submodule ℂ (Vec B.s)) : Prop :=
  B.BlockInvariant U ∧ U ≠ ⊥ ∧ ∀ W < U, B.BlockInvariant W → W = ⊥

abbrev Blocks := {U // B.SimpleBlock U}

instance finite_blocks : Finite B.Blocks := by
  let y : M.Product M := ⟨z,z⟩
  let ρ := matrixRep (B.sub.variation.monodromyMatrices y)
  haveI : ρ.IsSemisimpleRepresentation := B.sub.variation.semisimple_monodromy (M.smooth_segre M hs hs) y
  haveI : Finite (Subrepresentation ρ) := finite_subrepresentation _ B.multiplicityFree
  let f : B.Blocks → Subrepresentation ρ := fun U =>
    {toSubmodule := U.val, apply_mem_toSubmodule := fun e _ h => U.property.1 e.val e.property h}
  exact Finite.of_injective f (fun _ _ he => Subtype.ext (congrArg Subrepresentation.toSubmodule he))

theorem span_blocks : (⨆ i : B.Blocks, i.val) = ⊤ := by
  let U := ⨆ i : B.Blocks, i.val
  have hu : B.BlockInvariant U := by
    intro e he
    suffices h : U ≤ U.comap e.l.mulVecLin from fun _ hv => h hv
    refine iSup_le fun i v hv => ?_
    exact (le_iSup (fun i : B.Blocks => i.val) i) (i.property.1 e he hv)
  obtain ⟨W,hc,hw⟩ := B.sub.variation.monodromy_complement (M.smooth_segre M hs hs) ⟨z,z⟩ U hu
  by_cases hb : W = ⊥
  · simpa only [hb, sup_bot_eq] using hc.sup_eq_top
  let S := {T : Submodule ℂ (Vec B.s) | T ≤ W ∧ T ≠ ⊥ ∧ B.BlockInvariant T}
  obtain ⟨T,⟨ht,hn,hi⟩,hm⟩ := wellFounded_lt.has_min S ⟨W,le_rfl,hb,hw⟩
  have hp : B.SimpleBlock T := by
    refine ⟨hi,hn,fun R hr hR => ?_⟩
    by_contra hne
    exact hm R ⟨hr.le.trans ht,hne,hR⟩ hr
  have ht' : T ≤ U := le_iSup (fun i : B.Blocks => i.val) ⟨T,hp⟩
  exact (hn (bot_unique ((le_inf ht' ht).trans hc.disjoint.le_bot))).elim

theorem exists_block_projection (i : B.Blocks) :
    ∃ P : Module.End ℂ (Vec B.s), P.range = i.val ∧ B.CommutesLoops P ∧ ∀ v ∈ i.val, P v = v := by
  let U := i.val
  obtain ⟨W,hc,hw⟩ := B.sub.variation.monodromy_complement (M.smooth_segre M hs hs) ⟨z,z⟩ U i.property.1
  let P := U.projection W hc
  have hp (v : Vec B.s) (hv : v ∈ U) : P v = v := Submodule.projection_apply_left hc ⟨v,hv⟩
  refine ⟨P,Submodule.range_projection hc,?_,hp⟩
  intro γ v
  let e := B.sub.variation.transportChange γ
  have he : e ∈ B.sub.variation.monodromyGroup ⟨z,z⟩ := ⟨γ,rfl⟩
  have hu := i.property.1 e he (Submodule.projection_apply_mem hc v)
  have hh := hw e he (Submodule.sub_projection_mem hc v)
  have h : P (e.l.mulVec (v - P v)) = 0 := Submodule.projection_apply_of_mem_right hc hh
  rw [Matrix.mulVec_sub, map_sub, hp _ hu, sub_eq_zero] at h
  exact h

theorem exists_simple_projections :
    ∃ P : B.Blocks → Module.End ℂ (Vec B.s),
      (⨆ i, (P i).range) = ⊤ ∧ ∀ i, B.CommutesLoops (P i) ∧ (P i).range = i.val ∧
        P i B.seed ≠ 0 ∧ P i * P i = P i := by
  choose P hp hc he using B.exists_block_projection
  refine ⟨P, by simp only [hp,B.span_blocks], fun i => ⟨hc i,hp i,?_,?_⟩⟩
  · apply B.nonzero_seed_component (hc i)
    intro hz
    apply i.property.2.1
    rw [← hp i,hz,LinearMap.range_zero]
  apply LinearMap.ext
  intro v
  exact he i _ ((hp i).le ⟨v,rfl⟩)

end ZilberPink.Coordinates.Variation.SquareSpan

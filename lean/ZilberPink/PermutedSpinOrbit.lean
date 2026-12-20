import ZilberPink.PermutedSpinAtoms
import ZilberPink.PrimitiveMotionIrreducible
import ZilberPink.MNMonodromy
import ZilberPink.AADTrace

/-!
# The monodromy orbit of a rational subspace

In a rationally irreducible local system this orbit spans the
entire fiber as soon as the subspace is nonzero.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ} {A : ModelObj} {V : Variation A.M r} {W : Variation A.M s} {z : A.X}
variable {U : Submodule ℂ (Vec r)}

theorem map_change (T : RationalChange r) (σ : ℂ ≃+* ℂ) (v : Vec r) :
    σ ∘ T.l.mulVec v = T.l.mulVec (σ ∘ v) := by
  funext j
  have h := σ.toRingHom.map_mulVec T.l v j
  change σ _ = (T.l.map σ).mulVec (σ ∘ v) j at h
  rwa [T.map_l_aut] at h

theorem Defined.map (h : Defined U) (T : RationalChange r) : Defined (U.map T.flatEquiv.toLinearMap) := by
  rintro σ _ ⟨v,hv,rfl⟩
  exact ⟨σ ∘ v,h σ _ hv,(map_change T σ v).symm⟩

theorem Defined.comap (h : Defined U) (T : RationalChange r) : Defined (U.comap T.flatEquiv.toLinearMap) := by
  intro σ v hv
  change T.l.mulVec (σ ∘ v) ∈ U
  rw [←map_change]
  exact h σ _ hv

theorem irreducible_transfer (hi : V.RationallyIrreducible z) (ht : V.EqualLoopTraces W) :
    W.RationallyIrreducible z := by
  have h := V.rank_eq_of_loop_trace W z (ht z)
  subst s
  obtain ⟨e,he⟩ := V.exists_rationalChange_of_loop_trace W z A.smooth (ht z)
  intro U hu hg
  let T := U.comap e.flatEquiv.toLinearMap
  have hr : Defined T := Defined.comap hu e
  have hv (g : A.M.Loops z) (v : Vec r) (h : v ∈ T) : (V.piMatrices (A.M.point z) g).mulVec v ∈ T := by
    have hh : e.l * V.piMatrices (A.M.point z) g = W.piMatrices (A.M.point z) g * e.l := by
      obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
      change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
      subst g
      exact he γ
    change e.l.mulVec ((V.piMatrices _ g).mulVec v) ∈ U
    rw [mulVec_mulVec,hh,←mulVec_mulVec]
    exact hg g _ h
  rcases hi T hr hv with hb|ht
  · left
    apply bot_unique
    intro v hv
    obtain ⟨w,rfl⟩ := e.flatEquiv.surjective v
    have hw : w ∈ T := hv
    rw [hb,Submodule.mem_bot] at hw
    simp only [hw,map_zero,Submodule.zero_mem]
  right
  apply top_unique
  intro v _
  obtain ⟨w,rfl⟩ := e.flatEquiv.surjective v
  change w ∈ T
  rw [ht]; trivial

theorem orbit_span (hi : V.RationallyIrreducible z) (hu : Defined U) (hn : U ≠ ⊥) :
    ⨆ g : V.monodromyGroup z, U.map g.val.flatEquiv.toLinearMap = ⊤ := by
  let L := fun g : V.monodromyGroup z => U.map g.val.flatEquiv.toLinearMap
  let S := ⨆ g, L g
  have hb : S ≠ ⊥ := by
    intro h
    apply hn
    refine bot_unique fun v hv => ?_
    have hm : v ∈ L 1 := ⟨v,hv,one_mulVec _⟩
    rw [←h]
    exact le_iSup L 1 hm
  have hr : Defined S := by
    intro σ v hv
    refine Submodule.iSup_induction (motive:=fun v => σ ∘ v ∈ S) L hv ?_ ?_ ?_
    · exact fun g u h => le_iSup L g ((hu.map g.val) σ u h)
    · change σ ∘ (0:Vec r) ∈ S
      rw [show σ ∘ (0:Vec r) = 0 from funext fun _ => map_zero σ]; exact S.zero_mem
    intro x y hx hy
    change σ ∘ (x+y) ∈ S
    rw [show σ ∘ (x+y) = σ ∘ x + σ ∘ y from funext fun _ => map_add σ _ _]
    exact S.add_mem hx hy
  have hm (g : V.monodromyGroup z) : S ≤ S.comap g.val.flatEquiv.toLinearMap := by
    refine iSup_le fun t => ?_
    rintro _ ⟨v,hv,rfl⟩
    change g.val.l.mulVec (t.val.l.mulVec v) ∈ S
    rw [mulVec_mulVec]
    exact le_iSup L (g*t) ⟨v,hv,rfl⟩
  apply (hi S hr ?_).resolve_left hb
  intro g v hv
  have hg : V.loopChange z g ∈ V.monodromyGroup z := by
    rw [←V.loopChange_top]
    exact ⟨g,Subgroup.mem_top _,rfl⟩
  rw [←V.loopChange_left]
  exact hm ⟨_,hg⟩ hv

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

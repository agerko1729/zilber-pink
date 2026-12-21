import ZilberPink.BKUHeckeCut
import ZilberPink.BKUHeckeRelation
import ZilberPink.ABABlock

/-!
# An algebraic obstruction to rational matches near a fixed flag
-/

namespace ZilberPink.Coordinates.ReturnLocus

open Function Set Filter
open scoped Topology
noncomputable section

open HodgeSum MatrixWords
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X) (e : RationalChange r)

def Match (u : (B.product B).X) : Prop :=
  ∀ p, step V.label (e.l * V.H x u.fst) p = step V.label (V.H x u.snd) p

/-- All local matches land in a single closed locus on which
even the generic orbit of each component has smaller dimension. -/
theorem closed_matches
    (hfix : ∀ p, step V.label (e.l * V.H x x) p = step V.label (V.H x x) p)
    (hm : ¬ B.M.Near x (fun y => ∀ p, step V.label (e.l * V.H x y) p = step V.label (V.H x y) p)) :
    ∃ S : Set (B.product B).X, IsClosed S ∧
      (∀ Y : Subvariety (B.product B).X, (Y : Set (B.product B).X) ⊆ S →
        (V.productSum V rfl).data.a Y < (V.productSum V rfl).data.a (whole _)) ∧
      (B.product B).M.Near ⟨x,x⟩ (fun u => Match V x e u → u ∈ S) := by
  let C := B.product B
  let U : Variation C.M (r+r) := V.productSum V rfl
  let z : C.X := ⟨x,x⟩
  let G := U.genericGroup z
  let T := homBlock e.v
  let J := cut G T
  have hG := U.rational_genericGroup C.smooth z
  have hJ : RationalGroup J := rational_cut hG fun σ =>
    (homBlock_map e.v σ.toRingHom).trans (congrArg homBlock (e.reverse.map_l_aut σ))
  have hu : C.M.Near z (fun u => u ∈ U.patch z ∧ U.markedGroup z u ⊆ G) :=
    ProjectiveModel.Near.mono (U.exists_genericGroup_near C.smooth (U.openPatch _ _ (U.covers z))).1
      (fun _ ht => ht (mem_univ _))
  have hc : C.M.Near z (fun u => Match V x e u → U.markedGroup z u ⊆ J) := by
    refine hu.mono fun u ⟨hp,hg⟩ he => pointGroup_le _ _ _ hJ ?_
    intro A hA
    have hb := U.polarized z u hp
    refine ⟨hg (torus_le_pointGroup _ _ _ hA),torus_invertible _ _ _ hb.basis hA,subset_affine _ ?_⟩
    obtain ⟨v,_,hA⟩ := hA
    rw [(torusOperator_iff _ _ _ hb.basis v A).mpr hA]
    exact intertwines e (V.polarized x _ hp.2) (V.polarized x _ hp.1) he v
  have hn : ¬ lie G ⊆ lie J := by
    intro h
    apply hm
    refine (B.M.regular_diagonal.preimage_near hu).mono fun y ⟨hp,hg⟩ => ?_
    have hb := U.polarized z ⟨y,y⟩ hp
    have ha := (lieSpace_mono (U.markedGroup_rational hp) hG hg) (grade_mem_lie _ _ _ hb.basis)
    exact fixes_of_commute_grade e (V.polarized x y hp.1).basis (commute_lie (h ha))
  exact ⟨U.transported z J,U.isClosed_transported_of_tensorOrbits (U.closedTensorOrbits C.smooth)
    (U.covers z) hJ (hc.self hfix),strict_transported C U z hJ inter_subset_left hn,
    (hu.and hc).mono fun u h he => U.mem_transported h.1.1 (h.2 he)⟩

end
end ZilberPink.Coordinates.ReturnLocus

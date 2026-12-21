import ZilberPink.TRGenericGroup
import ZilberPink.TensorMarkedDescent
import ZilberPink.ArcResolutionDone
import ZilberPink.BKUSupportRank

/-!
# A closed locus of strict group drops detected by a rational endomorphism
-/

namespace ZilberPink.Coordinates.ReturnLocus

open Function Set Filter
open scoped Topology
noncomputable section

open MatrixWords Module

variable {r : ℕ} {G : Set (Mat r)} {T : Mat r}

def cut (G : Set (Mat r)) (T : Mat r) :=
  G ∩ frameClosure {A | Commute A T}

theorem rational_cut (hG : RationalGroup G) (hT : ∀ σ : ℂ ≃+* ℂ, T.map σ = T) :
    RationalGroup (cut G T) := by
  apply hG.inter
  apply RegularHom.rational_closure
  · exact Commute.one_left _
  · exact fun _ hA _ hB => (show Commute _ _ from hA).mul_left hB
  intro σ A hA
  have hv := congrArg σ.toRingHom.mapMatrix (show A*T = T*A from hA)
  rw [map_mul,map_mul] at hv
  change A.map σ * T.map σ = T.map σ * A.map σ at hv
  rwa [hT] at hv

theorem commute_lie {A : Mat r} (hA : A ∈ lie (cut G T)) : Commute T A := by
  refine Fuchsian.CurveSymmetry.commute_lie (fun B hB => ?_) hA
  exact (Arithmetic.commutes_on_span T (s:={C | Commute C T}) (fun _ h => h)
    (affine_mem_span hB.2.2)).symm

variable (B : ModelObj) (V : Variation B.M r) (x : B.X)

theorem generic_rank_le : finrank ℂ (lieSpace (V.rational_genericGroup B.smooth x)) ≤ V.data.g (whole B.X) := by
  obtain ⟨_,y,_,hy,he⟩ := V.exists_genericGroup_near B.smooth (V.openPatch _ _ (V.covers x))
  have hh : lieSpace (V.rational_genericGroup B.smooth x) = V.chartLieSpace hy :=
    SetLike.coe_injective (congrArg lie he.symm)
  rw [hh,←V.chart_finrank hy]
  exact (V.group_isGreatest (whole _)).2 ⟨y,mem_univ _,rfl⟩

theorem strict_transported (hG : RationalGroup G) (hle : G ⊆ V.genericGroup x)
    (hn : ¬ lie (V.genericGroup x) ⊆ lie G) :
    ∀ Y : Subvariety B.X, (Y : Set B.X) ⊆ V.transported x G → V.data.a Y < V.data.a (whole B.X) := by
  have hs : lieSpace hG < lieSpace (V.rational_genericGroup B.smooth x) :=
    lt_of_le_of_ne (lieSpace_mono _ _ hle) (fun h => hn (show lieSpace _ ≤ lieSpace hG from h.ge))
  intro Y hy
  obtain ⟨y,ht,he⟩ := (V.group_isGreatest Y).1
  have hg := ((V.transported_rank hG (hy ht)).trans_lt (Submodule.finrank_lt_finrank_of_lt hs)).trans_le
    (generic_rank_le B V x)
  change V.dimPointLie y = _ at he
  rw [he] at hg
  exact lt_of_le_of_ne (V.domain_mono (le_whole Y)) (fun h => hg.ne (V.group_eq_of_domain_eq_smooth B.smooth (le_whole Y) h))

end
end ZilberPink.Coordinates.ReturnLocus

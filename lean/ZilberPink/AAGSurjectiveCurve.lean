import ZilberPink.AAGCoverCurve
import ZilberPink.SPModelObj

/-!
# A curve surjecting on the fundamental group of a smooth base

A nontrivial base admits a locally closed embedded curve.
For a one-point base we use a constant map from a curve.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Topology Function PathCover Path.Homotopic.Quotient

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

structure SurjectiveCurve where
  C : ModelObj
  P : Finset ℂ
  proj : C.M.CurveProjection P
  f : C.X → X
  regular : C.M.RegularInCharts M f
  w : C.M.Points
  loops : Surjective (FundamentalGroup.map regular.onPoints w)

variable [IrreducibleSpace X]

theorem subsingleton_of_coverProjection_zero (F : M.CoverProjection 0) : Subsingleton X := by
  haveI := M.t1
  obtain ⟨y,hy⟩ := F.nonempty
  let u : F.region := ⟨M.point y,hy⟩
  have h : (univ : Set F.region).Finite := (F.finite (F.proj u)).subset fun v _ => Subsingleton.elim _ _
  have hv : F.U.Finite := (h.image (fun z : F.region => M.value z.val)).subset
    fun z hz => ⟨⟨M.point z,hz⟩,mem_univ _,rfl⟩
  have he : F.U = univ := hv.isClosed.closure_eq.symm.trans (F.openU.dense F.nonempty).closure_eq
  have ho : IsOpen ({y} : Set X) := isClosed_compl_iff.mp (hv.subset (by rw [he]; exact subset_univ _)).isClosed
  have hy' : ({y} : Set X) = univ := isClosed_singleton.closure_eq.symm.trans (ho.dense (singleton_nonempty _)).closure_eq
  have hz (z : X) : z = y := hy'.symm.subset (mem_univ z)
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem exists_embedded_surjective_curve [Nontrivial X] (hs : M.Smooth) :
    ∃ A : M.SurjectiveCurve, IsEmbedding A.f ∧ IsLocallyClosed (range A.f) ∧ IsEmbedding A.regular.onPoints := by
  obtain ⟨d,⟨F⟩⟩ := M.exists_coverProjection
  cases d with
  | zero =>
    obtain ⟨x,y,hxy⟩ := exists_pair_ne X
    exact (hxy ((M.subsingleton_of_coverProjection_zero F).elim x y)).elim
  | succ d =>
    obtain ⟨L⟩ := exists_affineSlice F.ne_zero
    haveI := F.irreducible_slice L
    let C : ModelObj := { X := F.slice L, n := n, M := F.model L, smooth := (F.curve L).smooth.smooth }
    obtain ⟨y,hy⟩ := F.loops_slice L hs
    have h := F.coordinates L
    exact ⟨⟨C,L.P,F.curve L,Subtype.val,h.regular,y,hy⟩,h.isEmbedding,h.isLocallyClosed_range,h.isEmbedding_points⟩

theorem exists_surjective_curve (hs : M.Smooth) : Nonempty M.SurjectiveCurve := by
  rcases subsingleton_or_nontrivial X with h | h
  · haveI := h
    haveI : Subsingleton M.Points := ⟨fun x y => congrArg M.point (Subsingleton.elim (M.value x) (M.value y))⟩
    haveI : Nontrivial (AffineLine.Space ∅) := ⟨⟨AffineLine.of 0 (by simp),AffineLine.of 1 (by simp),
      fun he => zero_ne_one (congrArg AffineLine.coord he)⟩⟩
    obtain ⟨B,_⟩ := (AffineLine.model ∅).exists_embedded_surjective_curve (AffineLine.smooth ∅)
    obtain ⟨x,_⟩ := (whole X).isIrreducible.nonempty
    let hf := B.C.M.regular_const M x
    refine ⟨⟨B.C,B.P,B.proj,fun _ => x,hf,B.w,fun a => ⟨1,?_⟩⟩⟩
    rw [map_one]
    obtain ⟨γ,hγ⟩ := mk_surjective a.toPath
    have he : Path.refl (hf.onPoints B.w) = γ := by ext t; exact Subsingleton.elim _ _
    change Path.Homotopic.Quotient.mk (Path.refl (hf.onPoints B.w)) = a.toPath
    rwa [he]
  haveI := h
  obtain ⟨A,_⟩ := M.exists_embedded_surjective_curve hs
  exact ⟨A⟩

end ZilberPink.Coordinates.ProjectiveModel

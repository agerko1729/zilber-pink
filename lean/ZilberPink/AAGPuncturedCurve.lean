import ZilberPink.AAGPuncture
import ZilberPink.AAGCurveTransport
import ZilberPink.GOMonodromy

/-!
# Loop surjectivity after deleting further parameter values

One may prescribe an arbitrary finite set to exclude from
the target line, in particular two distinct finite punctures.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Function Path.Homotopic.Quotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
  (M : ProjectiveModel X n)

theorem restrictOpen_loops (hs : M.Smooth) {U : Set X} (ho : IsOpen U) (x : (M.restrictOpen ho).Points) :
    Surjective (FundamentalGroup.map (M.sameCoordinates_restrictOpen ho).regular.onPoints x) := by
  let A := M.sameCoordinates_restrictOpen ho
  let y := (M.restrictOpen ho).value x
  let u : M.value ⁻¹' U := ⟨M.point y.val,y.property⟩
  intro a
  obtain ⟨b,hb⟩ := M.open_fundamental_surjective ho hs u a
  obtain ⟨γ,hγ⟩ := mk_surjective b.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = b at hγ
  subst b
  let δ : Path (M.point y.val) (M.point y.val) := γ.map continuous_subtype_val
  have hd : range δ ⊆ M.value ⁻¹' range (Subtype.val : U → X) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨M.value (γ t).val,(γ t).property⟩,rfl⟩
  obtain ⟨η,hη⟩ := A.regular.exists_lift_path A.isEmbedding_points δ hd
  refine ⟨.fromPath (Path.Homotopic.Quotient.mk η),?_⟩
  change Path.Homotopic.Quotient.mk (A.regular.onPath η) = a.toPath
  rw [hη]
  exact hb

omit [IrreducibleSpace X] in
theorem SurjectiveCurve.exists_puncture {M : ProjectiveModel X n} (A : M.SurjectiveCurve)
    {Q : Finset ℂ} (hQ : A.P ⊆ Q) : ∃ B : M.SurjectiveCurve, B.P = Q ∧ range B.f ⊆ range A.f := by
  let N := A.C.M
  let G := A.proj
  let U := G.over Q
  let H := G.puncture hQ
  obtain ⟨z⟩ := (inferInstance : Nonempty (AffineLine.Space Q))
  obtain ⟨w,_⟩ := H.onto ((AffineLine.model Q).point z)
  let y := (G.restrictModel Q).value w
  have h : IsIrreducible U := by
    refine ⟨⟨y.val,y.property⟩,fun S T hS hT hn hm => ?_⟩
    obtain ⟨t,ht,hu⟩ := nonempty_preirreducible_inter ((G.open_over Q).inter hS)
      ((G.open_over Q).inter hT) hn hm
    exact ⟨t,ht.1,ht.2,hu.2⟩
  haveI := Subtype.irreducibleSpace h
  let C : ModelObj := { X := U, n := A.C.n, M := G.restrictModel Q, smooth := H.smooth.smooth }
  let f := (N.sameCoordinates_restrictOpen (G.open_over Q)).regular
  have hl := PathCover.surjective_comp (A.loops_at (f.onPoints w)) (N.restrictOpen_loops A.C.smooth _ w)
  refine ⟨⟨C,Q,H,_,A.regular.comp f,w,hl⟩,rfl,?_⟩
  rintro _ ⟨x,rfl⟩
  exact mem_range_self x.val

theorem exists_surjective_curve_avoiding (hs : M.Smooth) (D : Finset ℂ) :
    ∃ A : M.SurjectiveCurve, D ⊆ A.P := by
  classical
  obtain ⟨A⟩ := M.exists_surjective_curve hs
  obtain ⟨B,hB,_⟩ := A.exists_puncture (Q := A.P ∪ D) Finset.subset_union_left
  exact ⟨B,hB.symm ▸ Finset.subset_union_right⟩

end ZilberPink.Coordinates.ProjectiveModel

import ZilberPink.AAGRestriction
import ZilberPink.AAGCurveProjection
import ZilberPink.GOCoordinates

/-!
# Additional punctures of an algebraic curve projection

Deleting any finite set of parameter values preserves the
projection equations, covering and holomorphic inverses.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection

open Set PathCover Function Topology

noncomputable section

variable {T : Type} [TopologicalSpace T] {n : ℕ} {N : ProjectiveModel T n}
  {P : Finset ℂ} (G : N.CurveProjection P) (Q : Finset ℂ)

def over : Set T := {y | AffineLine.coord (G.f y) ∉ Q}

theorem open_over : IsOpen (G.over Q) := by
  have h : IsClosed (AffineLine.coord (F := P) ⁻¹' (Q : Set ℂ)) :=
    (Q.finite_toSet.preimage AffineLine.coord_injective.injOn).isClosed
  exact (h.preimage G.regular.continuous).isOpen_compl

abbrev restrictModel := N.restrictOpen (G.open_over Q)

def restrictMap (x : G.over Q) : AffineLine.Space Q := AffineLine.of (AffineLine.coord (G.f x.val)) x.property

theorem regular_restrictMap :
    (G.restrictModel Q).RegularInCharts (AffineLine.model Q) (G.restrictMap Q) := by
  intro x
  refine ⟨univ,G.j,0,![1,G.param],fun _ => 1,isOpen_univ,mem_univ _,fun y _ => ?_⟩
  have he : MvPolynomial.eval ((G.restrictModel Q).chart G.j y) G.param =
      AffineLine.coord (G.restrictMap Q y) := G.parameter y.val
  refine ⟨G.coord_ne y.val,by simp,fun i => ?_⟩
  fin_cases i <;> simp [he]

variable {Q} (hQ : P ⊆ Q)

private def unpuncture (z : AffineLine.Space Q) : AffineLine.Space P :=
  AffineLine.of (AffineLine.coord z) (fun h => AffineLine.coord_notMem z (hQ h))

private theorem unpuncture_coordinates :
    (AffineLine.model Q).SameCoordinates (AffineLine.model P) (unpuncture hQ) :=
  fun _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩

include hQ in
theorem covering_restrictMap : IsCoveringMap (G.regular_restrictMap Q).onPoints := by
  let A := N.sameCoordinates_restrictOpen (G.open_over Q)
  let B := unpuncture_coordinates hQ
  have he : ∀ t, G.regular.onPoints (A.regular.onPoints t) =
      B.regular.onPoints ((G.regular_restrictMap Q).onPoints t) := fun _ => rfl
  refine covering_restriction G.cover A.isEmbedding_points B.isEmbedding_points he ?_
  ext u
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(he y).symm⟩
  rintro ⟨z,hz⟩
  have ht : N.value u ∈ G.over Q := by
    change AffineLine.coord (G.f (N.value u)) ∉ Q
    have he' : AffineLine.coord ((AffineLine.model Q).value z) = AffineLine.coord (G.f (N.value u)) :=
      congrArg (fun v => AffineLine.coord ((AffineLine.model P).value v)) hz
    exact he' ▸ AffineLine.coord_notMem ((AffineLine.model Q).value z)
  exact ⟨(G.restrictModel Q).point ⟨N.value u,ht⟩,rfl⟩

def puncture : (G.restrictModel Q).CurveProjection Q where
  f := G.restrictMap Q
  regular := G.regular_restrictMap Q
  cover := G.covering_restrictMap hQ
  onto := by
    intro z
    let w := (AffineLine.model Q).value z
    obtain ⟨u,hu⟩ := G.onto ((AffineLine.model P).point (unpuncture hQ w))
    have he : AffineLine.coord (G.f (N.value u)) = AffineLine.coord w :=
      congrArg (fun v => AffineLine.coord ((AffineLine.model P).value v)) hu
    have ht : N.value u ∈ G.over Q := by
      change AffineLine.coord (G.f (N.value u)) ∉ Q
      rw [he]
      exact AffineLine.coord_notMem w
    exact ⟨(G.restrictModel Q).point ⟨N.value u,ht⟩,congrArg (AffineLine.model Q).point
      (AffineLine.coord_injective he)⟩
  finite z := by
    let A := N.sameCoordinates_restrictOpen (G.open_over Q)
    let B := unpuncture_coordinates hQ
    apply ((G.finite (B.regular.onPoints z)).preimage A.isEmbedding_points.injective.injOn).subset
    exact fun _ h => congrArg B.regular.onPoints h
  j := G.j
  coord_ne x := G.coord_ne x.val
  local_form x := by
    obtain ⟨b,hb,he⟩ := G.local_form x.val
    exact ⟨b,hb,(N.sameCoordinates_restrictOpen (G.open_over Q)).regular.preimage_near he⟩
  param := G.param
  parameter x := G.parameter x.val
  relations := G.relations
  image v := by
    constructor
    · rintro ⟨x,rfl⟩
      change (∀ p ∈ G.relations, MvPolynomial.eval (N.chart G.j x.val) p = 0) ∧
        MvPolynomial.eval (N.chart G.j x.val) G.param ∉ Q
      rw [G.parameter]
      exact ⟨((G.image _).mp (mem_range_self x.val)).1,x.property⟩
    rintro ⟨hv,hn⟩
    obtain ⟨x,rfl⟩ := (G.image v).mpr ⟨hv,fun h => hn (hQ h)⟩
    rw [G.parameter] at hn
    exact ⟨⟨x,hn⟩,rfl⟩
  monic i := by
    obtain ⟨p,hp,he⟩ := G.monic i
    exact ⟨p,hp,fun u => he u.val⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection

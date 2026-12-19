import ZilberPink.EqualPeriodFibers
import ZilberPink.ACLFiber
import ZilberPink.ConstantPeriodImage
import ZilberPink.EACover

/-!
# An algebraic correspondence with an auxiliary curve

In period rank one all but finitely many periods are carried by
a curve whose map surjects on fundamental groups. The matching
pairs form a closed algebraic correspondence with uniformly
finite fibers over the original base. An irreducible member
dominates both factors.
-/

namespace ZilberPink.Coordinates.Variation

open Set TopologicalSpace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)}
    (hΓ : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel hs x Γ) (hp : V.data.p (whole X) = 1)
    (A : M.SurjectiveCurve)

def curveCorrespondence : Set (M.Product A.C.M) :=
  {u | V.chosenPeriodMap hΓ u.fst = V.chosenPeriodMap hΓ (A.f u.snd)}

include hs hl hp

theorem isClosed_curveCorrespondence : IsClosed (V.curveCorrespondence hΓ A) :=
  V.isClosed_equal_period_one hs hΓ hl (M.regular_fst A.C.M) (A.regular.comp (M.regular_snd A.C.M)) hp.le

theorem bound_curveCorrespondence : ∃ B : ℕ, ∀ z : X,
    let S := V.curveCorrespondence hΓ A ∩ ProjectiveModel.Product.fst ⁻¹' {z}
    S.Finite ∧ S.ncard ≤ B := by
  obtain ⟨B,hB⟩ := V.bound_period_fibers_one hs hΓ hl hp.le A.regular
  refine ⟨B,fun z => ?_⟩
  let R := (V.chosenPeriodMap hΓ ∘ A.f) ⁻¹' {V.chosenPeriodMap hΓ z}
  let i := fun y => (ProjectiveModel.Product.mk z y : M.Product A.C.M)
  have hr := V.finite_chosen_fiber_on_curve hs hΓ hl hp A (V.chosenPeriodMap hΓ z)
  have he : V.curveCorrespondence hΓ A ∩ ProjectiveModel.Product.fst ⁻¹' {z} = i '' R := by
    ext ⟨t,y⟩
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨y,h.symm,rfl⟩
    rintro ⟨u,hu,he⟩
    rw [← he]
    exact ⟨hu.symm,rfl⟩
  rw [he]
  exact ⟨hr.image i,(ncard_image_le hr).trans ((hB _).2.2 hr)⟩

theorem open_curveCorrespondence :
    IsOpen (ProjectiveModel.Product.fst '' V.curveCorrespondence hΓ A) ∧
      (ProjectiveModel.Product.fst '' V.curveCorrespondence hΓ A).Nonempty := by
  let P := V.chosenPeriodMap hΓ
  let F := range P \ range (P ∘ A.f)
  have he : (ProjectiveModel.Product.fst '' V.curveCorrespondence hΓ A)ᶜ = ⋃ b ∈ F, P ⁻¹' {b} := by
    ext z
    constructor
    · intro hn
      refine mem_iUnion₂.mpr ⟨P z,⟨mem_range_self _,?_⟩,rfl⟩
      rintro ⟨y,hy⟩
      exact hn ⟨⟨z,y⟩,hy.symm,rfl⟩
    rintro hm ⟨u,hu,rfl⟩
    obtain ⟨_,hb,he⟩ := mem_iUnion₂.mp hm
    exact hb.2 ⟨u.snd,hu.symm.trans he⟩
  refine ⟨isClosed_compl_iff.mp ?_,?_⟩
  · rw [he]
    exact (V.finite_missing_chosen hs hΓ hl hp.le A).isClosed_biUnion fun b _ =>
      V.isClosed_domain_fiber_one hs hΓ hl hp.le b
  let t := A.C.M.value A.w
  exact ⟨A.f t,⟨A.f t,t⟩,rfl,rfl⟩

theorem exists_dominant_period_curve :
    ∃ Y ∈ maximalMembers (inside (V.curveCorrespondence hΓ A)),
      (M.regular_fst A.C.M).imageClosure Y = whole X ∧
      (M.regular_snd A.C.M).imageClosure Y = whole A.C.X := by
  let K := M.segre A.C.M
  letI := K.noetherian
  letI := K.t1
  letI := A.C.M.t1
  let S := V.curveCorrespondence hΓ A
  let J := maximalMembers (inside S)
  have hc := V.isClosed_curveCorrespondence hs hΓ hl hp A
  letI : Finite J := (finite_maximalMembers_inside hc).to_subtype
  let p := M.regular_fst A.C.M
  let q := M.regular_snd A.C.M
  let U := ProjectiveModel.Product.fst '' S
  obtain ⟨ho,hn⟩ := V.open_curveCorrespondence hs hΓ hl hp A
  have hi : IsIrreducible U := by
    have he : closure U = univ := (ho.dense hn).closure_eq
    rw [← isIrreducible_iff_closure, he]
    exact (whole X).isIrreducible
  have hcov : ∀ x ∈ U, ∃ j : J, x ∈ (p.imageClosure j.val : Set X) := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨Y,hY,hle⟩ := exists_maximal_inside hc (Z := ZilberPink.point u) (singleton_subset_iff.mpr hu)
    exact ⟨⟨Y,hY⟩,subset_closure ⟨u,hle rfl,rfl⟩⟩
  obtain ⟨j,hj⟩ := Cover.one_member hi _ (fun j : J => (p.imageClosure j.val).isClosed) hcov
  have he : p.imageClosure j.val = whole X := le_antisymm (le_whole _) fun z _ =>
    closure_minimal hj (p.imageClosure j.val).isClosed ((ho.dense hn) z)
  refine ⟨j.val,j.property,he,?_⟩
  by_contra h
  have hd : sdim (whole A.C.X) ≤ 1 := by simp only [sdim,← A.proj.smooth.eq_height,Nat.cast_one,le_refl]
  obtain ⟨a,ha⟩ := eq_point_of_lt_curve A.C.smooth.1 hd h
  let b := V.chosenPeriodMap hΓ (A.f a)
  have hsub : ProjectiveModel.Product.fst '' (j.val : Set (M.Product A.C.M)) ⊆ V.chosenPeriodMap hΓ ⁻¹' {b} := by
    rintro _ ⟨u,hu,rfl⟩
    have ht : u.snd ∈ (q.imageClosure j.val : Set A.C.X) := subset_closure ⟨u,hu,rfl⟩
    rw [ha] at ht
    exact (j.property.1 hu).trans (congrArg (V.chosenPeriodMap hΓ ∘ A.f) ht)
  have hall : (p.imageClosure j.val : Set X) ⊆ V.chosenPeriodMap hΓ ⁻¹' {b} :=
    closure_minimal hsub (V.isClosed_domain_fiber_one hs hΓ hl hp.le b)
  rw [he] at hall
  have hzero := V.period_eq_zero_of_chosenPeriodMap_constant hΓ (Y := whole X)
    (fun _ hx _ hy => (show V.chosenPeriodMap hΓ _ = b from hall hx).trans (hall hy).symm)
  omega

end ZilberPink.Coordinates.Variation

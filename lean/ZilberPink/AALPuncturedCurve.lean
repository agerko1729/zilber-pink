import ZilberPink.AALArithmeticCurve
import ZilberPink.AAGPuncturedCurve

/-!
# Prescribed algebraic punctures

Any finite set of algebraic parameters, including zero and
one, can be removed while retaining the full loop image.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  {P Q : Finset ℂ}

theorem CurveProjection.Arithmetic.puncture {G : M.CurveProjection P} (h : G.Arithmetic)
    (hQ : P ⊆ Q) (hq : ∀ z ∈ Q, IsAlgebraic ℚ z) : (G.puncture hQ).Arithmetic := by
  refine ⟨?_,hq,h.parameter⟩
  intro σ x
  let y := h.stable.act σ x.val
  have hy : y ∈ G.over Q := by
    change AffineLine.coord (G.f y) ∉ Q
    rw [h.apply_coord]
    intro he
    have hh := σ.injective (σ.fix (hq _ he))
    exact x.property (hh ▸ he)
  obtain ⟨c,hc,he⟩ := h.stable.act_spec σ x.val
  exact ⟨⟨y,hy⟩,c,hc,he⟩

theorem SurjectiveCurve.Arithmetic.exists_puncture {A : M.SurjectiveCurve} {hM : M.StableOverAlgebraics}
    (ha : A.Arithmetic hM) (hQ : A.P ⊆ Q) (hq : ∀ z ∈ Q, IsAlgebraic ℚ z) :
    ∃ B : M.SurjectiveCurve, B.Arithmetic hM ∧ B.P = Q ∧ range B.f ⊆ range A.f := by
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
  let B : M.SurjectiveCurve := ⟨C,Q,H,_,A.regular.comp f,w,hl⟩
  have hB : B.proj.Arithmetic := ha.proj.puncture hQ hq
  have he (σ : ArithmeticAut) (x : B.C.X) : B.f (hB.stable.act σ x) = hM.act σ (B.f x) := by
    have hh := (N.sameCoordinates_restrictOpen (G.open_over Q)).act_eq hB.stable ha.proj.stable σ x
    exact (congrArg A.f hh).trans (ha.commutes σ x.val)
  obtain ⟨y,hy⟩ := B.exists_arithmetic_rebase hM hB he
  refine ⟨B.rebase y,hy,rfl,?_⟩
  rintro _ ⟨x,rfl⟩
  exact mem_range_self x.val

theorem StableOverAlgebraics.exists_surjective_curve_avoiding [IrreducibleSpace X]
    (hM : M.StableOverAlgebraics) (hs : M.Smooth) (D : Finset ℂ) (ha : ∀ z ∈ D, IsAlgebraic ℚ z) :
    ∃ A : M.SurjectiveCurve, A.Arithmetic hM ∧ D ⊆ A.P := by
  classical
  obtain ⟨A,hA⟩ := hM.exists_surjective_curve hs
  have h : ∀ z ∈ A.P ∪ D, IsAlgebraic ℚ z :=
    fun z hz => (Finset.mem_union.mp hz).elim (hA.proj.punctures z) (ha z)
  obtain ⟨B,hB,hBP,_⟩ := hA.exists_puncture Finset.subset_union_left h
  exact ⟨B,hB,hBP.symm ▸ Finset.subset_union_right⟩

theorem StableOverAlgebraics.exists_surjective_curve_two_punctures [IrreducibleSpace X]
    (hM : M.StableOverAlgebraics) (hs : M.Smooth) :
    ∃ A : M.SurjectiveCurve, A.Arithmetic hM ∧ 0 ∈ A.P ∧ 1 ∈ A.P := by
  classical
  obtain ⟨A,hA,ha⟩ := hM.exists_surjective_curve_avoiding hs {0,1} (by simp [isAlgebraic_zero,isAlgebraic_one])
  exact ⟨A,hA,ha (by simp),ha (by simp)⟩

end ZilberPink.Coordinates.ProjectiveModel

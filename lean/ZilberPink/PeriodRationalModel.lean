import ZilberPink.PeriodRationalRelation
import ZilberPink.PeriodRationalRegular
import ZilberPink.PeriodRationalCofinite
import ZilberPink.AAGPuncturedCurve

/-!
# A generic algebraic model of a period curve

A single dense open of the base carries a regular map to a
projective curve with exactly the chosen period fibers there.
Only finitely many periods and finitely many points of the
curve are omitted. An auxiliary curve mapping into the open
also gives a dominant regular map with finite fibers.
-/

/-!
## Encoding the periods represented on an auxiliary curve

Periods carried by the curve are classified by their nonempty
finite sets of representatives. The associated moment map is
generically regular under every irreducible regular precomposition.
-/

namespace ZilberPink.Coordinates

open Set Function AffineTest

def ProjectiveModel.GenericallyRegular {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {n m : ℕ} (M : ProjectiveModel X n) (N : ProjectiveModel T m) (f : X → T) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ (W : Set X) (hw : IsOpen W), W.Nonempty ∧ W ⊆ U ∧ (M.restrictOpen hw).RegularInCharts N (f ∘ Subtype.val)

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) (hp : V.data.p (whole X) = 1)
    (A : M.SurjectiveCurve)

include hs hl hp in
theorem exists_curve_code :
    ∃ (d : ℕ) (c : FlagQuotient V.label Γ → Ambient.Space (d+1)),
      InjOn c (range (V.chosenPeriodMap hΓ ∘ A.f)) ∧
      ∀ {Y : Type} [TopologicalSpace Y] [IrreducibleSpace Y] {m : ℕ} {N : ProjectiveModel Y m}
        {f : Y → X}, N.RegularInCharts M f → N.GenericallyRegular (Ambient.model (d+1)) (c ∘ V.chosenPeriodMap hΓ ∘ f) := by
  classical
  let P := V.chosenPeriodMap hΓ
  let a := A.C.M.chart A.proj.j
  let R := fun b => (P ∘ A.f) ⁻¹' {b}
  have hr (b) : (R b).Finite := V.finite_chosen_fiber_on_curve hs hΓ hl hp A b
  let F := fun b => ((hr b).image a).toFinset
  have he (b) : ↑(F b) = a '' R b := Set.Finite.coe_toFinset _
  obtain ⟨B,hB⟩ := V.bound_period_fibers_one hs hΓ hl hp.le A.regular
  have hb (b) : (F b).card ≤ B := by
    rw [← ncard_coe_finset,he]
    exact (ncard_image_le (hr b)).trans ((hB b).2.2 (hr b))
  refine ⟨count A.C.n B,code B ∘ F,?_,?_⟩
  · rintro b ⟨u,hu⟩ b' _ hh
    have heq := (code_eq_iff (hb b)).mp hh
    have hv : a u ∈ a '' R b' := by
      rw [← he,← heq,he]
      exact ⟨u,hu,rfl⟩
    obtain ⟨v,hv,hvu⟩ := hv
    have hvu' := A.C.M.eq_of_chart_eq (A.proj.coord_ne v) (A.proj.coord_ne u) hvu
    rw [hvu'] at hv
    exact hu.symm.trans hv
  intro Y _ _ m N f hf U ho hn
  let T : Set (N.Product A.C.M) := {u | P (A.f u.snd) = P (f u.fst)}
  have ht : IsClosed T := V.isClosed_equal_period_one hs hΓ hl (A.regular.comp (N.regular_snd A.C.M))
    (hf.comp (N.regular_fst A.C.M)) hp.le
  obtain ⟨S,hS,hfS⟩ := A.proj.exists_test ht
  exact regular_code (M := N) hS (F ∘ P ∘ f) (fun y => hb (P (f y))) (fun j y hy =>
    (hfS j y hy).trans (he (P (f y))).symm) ho hn

end Variation
end ZilberPink.Coordinates

/-! ## Constructing the projective curve -/

namespace ZilberPink.Coordinates.Variation

open Set Function ProjectiveModel

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

structure PeriodCurveModel where
  W : Set X
  openW : IsOpen W
  nonempty : W.Nonempty
  d : ℕ
  C : Subvariety (Ambient.Space (d+1))
  dimension : sdim C = 1
  code : FlagQuotient V.label Γ → Ambient.Space (d+1)
  injective : InjOn code (V.chosenPeriodMap hΓ '' W)
  regular : (M.restrictOpen openW).RegularInCharts (Ambient.model (d+1)) (code ∘ V.chosenPeriodMap hΓ ∘ Subtype.val)
  lands : (code ∘ V.chosenPeriodMap hΓ) '' W ⊆ (C : Set _)
  missingPeriods : (range (V.chosenPeriodMap hΓ) \ V.chosenPeriodMap hΓ '' W).Finite
  missingPoints : ((C : Set _) \ (code ∘ V.chosenPeriodMap hΓ) '' W).Finite
  curve : M.SurjectiveCurve
  contained : range curve.f ⊆ W
  curveRegular : curve.C.M.RegularInCharts (Ambient.model (d+1)) (code ∘ V.chosenPeriodMap hΓ ∘ curve.f)
  dominant : curveRegular.imageClosure (whole curve.C.X) = C
  finite : ∀ x, ((code ∘ V.chosenPeriodMap hΓ ∘ curve.f) ⁻¹' {x}).Finite

variable (hs : M.Smooth) (hl : V.DomainLevel hs z Γ) (hp : V.data.p (whole X) = 1)

variable {W : Set X} (hw : IsOpen W) (hnw : W.Nonempty)
  {d : ℕ} (c : FlagQuotient V.label Γ → Ambient.Space (d+1))
  (hcinj : InjOn c (V.chosenPeriodMap hΓ '' W))
  (hf : (M.restrictOpen hw).RegularInCharts (Ambient.model (d+1)) (c ∘ V.chosenPeriodMap hΓ ∘ Subtype.val))

variable (B : M.SurjectiveCurve) (hbw : range B.f ⊆ W)
    (hg : B.C.M.RegularInCharts (Ambient.model (d+1)) (c ∘ V.chosenPeriodMap hΓ ∘ B.f))

include hs hl hp hcinj hbw in
private theorem code_finite : ∀ x, ((c ∘ V.chosenPeriodMap hΓ ∘ B.f) ⁻¹' {x}).Finite := by
  let P := V.chosenPeriodMap hΓ
  let g := c ∘ P ∘ B.f
  have hfin (x) : (g ⁻¹' {x}).Finite := by
    by_cases he : x ∈ range g
    · obtain ⟨u,rfl⟩ := he
      apply (V.finite_chosen_fiber_on_curve hs hΓ hl hp B (P (B.f u))).subset
      exact fun v hv => hcinj (mem_image_of_mem _ (hbw (mem_range_self v))) (mem_image_of_mem _ (hbw (mem_range_self u))) hv
    exact finite_empty.subset fun y hy => (he ⟨y,hy⟩).elim
  exact hfin

private theorem classified_subset {X T Y F : Type} [TopologicalSpace X] [TopologicalSpace T]
    (P : X → F) (c : F → T) (f : Y → X) (W : Set X) [IrreducibleSpace W] (U : Set X)
    (hu : IsOpen U) (hn : (W ∩ U).Nonempty) (he : ∀ x ∈ U, ∃ y, P (f y) = P x)
    (hc : Continuous (c ∘ P ∘ (Subtype.val : W → X))) :
    (c ∘ P) '' W ⊆ closure ((c ∘ P ∘ f) '' univ) := by
  let S := (Subtype.val : W → X) ⁻¹' U
  obtain ⟨x,hx,hux⟩ := hn
  have hd : Dense S := (hu.preimage continuous_subtype_val).dense ⟨⟨x,hx⟩,hux⟩
  have hsub : S ⊆ (c ∘ P ∘ (Subtype.val : W → X)) ⁻¹' closure ((c ∘ P ∘ f) '' univ) := by
    intro z hz
    obtain ⟨y,hy⟩ := he z.val hz
    exact subset_closure ⟨y,mem_univ _,congrArg c hy⟩
  have h := closure_minimal hsub (isClosed_closure.preimage hc)
  rintro _ ⟨z,hz,rfl⟩
  exact h (hd ⟨z,hz⟩)

include hs hl hp hf hbw in
private theorem code_lands [IrreducibleSpace W] :
    (c ∘ V.chosenPeriodMap hΓ) '' W ⊆ (hg.imageClosure (whole B.C.X) : Set (Ambient.Space (d+1))) := by
  let U : Set X := ProjectiveModel.Product.fst '' V.curveCorrespondence hΓ B
  have ho := (V.open_curveCorrespondence hs hΓ hl hp B).1
  have hn : (W ∩ U).Nonempty := by
    let u := B.C.M.value B.w
    exact ⟨B.f u,hbw (mem_range_self u),⟨⟨B.f u,u⟩,rfl,rfl⟩⟩
  have he : ∀ x ∈ U, ∃ y, V.chosenPeriodMap hΓ (B.f y) = V.chosenPeriodMap hΓ x := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u.snd,hu.symm⟩
  exact classified_subset (V.chosenPeriodMap hΓ) c B.f W U ho hn he hf.continuous

include hs hl hp hw hnw hcinj hf in
private theorem model_of_code [IrreducibleSpace W] (B : M.SurjectiveCurve) (hbw : range B.f ⊆ W)
    (hg : B.C.M.RegularInCharts (Ambient.model (d+1)) (c ∘ V.chosenPeriodMap hΓ ∘ B.f)) :
    Nonempty (V.PeriodCurveModel hΓ) := by
  let P := V.chosenPeriodMap hΓ
  let g := c ∘ P ∘ B.f
  have hfin := code_finite V hΓ hs hl hp c hcinj B hbw
  let C := hg.imageClosure (whole B.C.X)
  have hd : sdim C = 1 := by
    unfold C
    rw [hg.sdim_imageClosure_of_finite_fibers hfin]
    simp only [sdim,← B.proj.smooth.eq_height,Nat.cast_one]
  have hrange : range (P ∘ B.f) ⊆ P '' W := by rintro _ ⟨x,rfl⟩; exact mem_image_of_mem _ (hbw (mem_range_self x))
  have hmiss := (V.finite_missing_chosen hs hΓ hl hp.le B).subset (diff_subset_diff_right hrange)
  have hsub : g '' (whole B.C.X : Set B.C.X) ⊆ (c ∘ P) '' W := by
    rintro _ ⟨x,_,rfl⟩
    exact mem_image_of_mem _ (hbw (mem_range_self x))
  letI := Ambient.irreducible (Nat.zero_lt_succ d)
  have hpoints := (hg.finite_omitted_of_image_dim _ hd.le).subset (diff_subset_diff_right hsub)
  refine ⟨⟨W,hw,hnw,d,C,hd,c,hcinj,hf,?_,hmiss,hpoints,B,hbw,hg,rfl,hfin⟩⟩
  exact code_lands V hΓ hs hl hp hw c hf B hbw hg

include hs hl hp hw hnw hcinj hf in
private theorem model_of_regular_code [IrreducibleSpace W] : Nonempty (V.PeriodCurveModel hΓ) := by
  let P := V.chosenPeriodMap hΓ
  let N := M.restrictOpen hw
  let i := (M.sameCoordinates_restrictOpen hw).regular
  obtain ⟨A'⟩ := N.exists_surjective_curve (M.smooth_restrictOpen hw hs)
  let B : M.SurjectiveCurve :=
    ⟨A'.C,A'.P,A'.proj,_,i.comp A'.regular,A'.w,
      PathCover.surjective_comp (M.restrictOpen_loops hs hw _) A'.loops⟩
  have hbw : range B.f ⊆ W := by rintro _ ⟨x,rfl⟩; exact (A'.f x).property
  let g := c ∘ P ∘ B.f
  have hg : B.C.M.RegularInCharts (Ambient.model (d+1)) g := hf.comp A'.regular
  exact model_of_code V hΓ hs hl hp hw hnw c hcinj hf B hbw hg

include hs hl hp in
theorem exists_period_curve_model : Nonempty (V.PeriodCurveModel hΓ) := by
  let P := V.chosenPeriodMap hΓ
  obtain ⟨A⟩ := M.exists_surjective_curve hs
  obtain ⟨d,c,hi,hreg⟩ := V.exists_curve_code hs hΓ hl hp A
  obtain ⟨hu,hn⟩ := V.open_curveCorrespondence hs hΓ hl hp A
  obtain ⟨W,hw,hnw,hwu,hf⟩ := hreg M.regular_id _ hu hn
  have hir : IsIrreducible W := by
    rw [← isIrreducible_iff_closure,(hw.dense hnw).closure_eq]
    exact (whole X).isIrreducible
  letI := Subtype.irreducibleSpace hir
  have hcinj : InjOn c (P '' W) := hi.mono (by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu,rfl⟩ := hwu hx
    exact ⟨u.snd,hu.symm⟩)
  exact model_of_regular_code V hΓ hs hl hp hw hnw c hcinj hf

end ZilberPink.Coordinates.Variation

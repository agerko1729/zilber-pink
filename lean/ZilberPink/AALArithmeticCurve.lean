import ZilberPink.AALCoverProjection
import ZilberPink.AALLine
import ZilberPink.AALCurveProjection

/-!
# Arithmetic structure on the inverse image of the line
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open PrimeChart.ArithmeticProjection Set PathCover

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n d : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T n}

theorem SameCoordinates.act_eq {f : T → X} (h : N.SameCoordinates M f)
    (hN : N.StableOverAlgebraics) (hM : M.StableOverAlgebraics) (σ : ArithmeticAut) (x : T) :
    f (hN.act σ x) = hM.act σ (f x) := by
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (N.nonzero x)
  obtain ⟨hx,he⟩ := hN.chart_act σ hj
  obtain ⟨hy,hf⟩ := hM.chart_act σ ((h.chart_ne_iff _ _).mpr hj)
  apply eq_of_chart_eq ((h.chart_ne_iff _ _).mpr hx) hy
  rw [h.chart_eq,he,hf,h.chart_eq]

namespace CoverProjection

variable {F : M.CoverProjection d} {L : AffineSlice F.p} {hM : M.StableOverAlgebraics}
    (hF : F.Arithmetic hM) (hL : L.Arithmetic)

include hF hL

theorem Arithmetic.stable_slice : (F.model L).StableOverAlgebraics := by
  intro σ y
  let z := hM.act σ y.val
  have hu := hF.2.2 σ _ y.property.1
  have hj := F.coord_ne _ y.property.1
  have he : M.chart F.j z = σ ∘ M.chart F.j y.val := (hM.chart_act σ hj).2
  have hp : Algebraic (F.parameter L) := Chow.algebraic_bind₁ hL.2.2 hF.2.1
  have hc : z ∈ F.cut L := by
    refine mem_iInter.mpr fun i _ => (F.constraint_iff L _ i).mpr ?_
    have hh := (F.constraint_iff L _ i).mp (mem_iInter.mp y.property.2 i hj)
    rw [he,eval_arithmetic σ _ (hF.2.1 i),eval_arithmetic σ _ hp,L.vector_arithmetic hL,hh]
    rfl
  obtain ⟨c,hc',he⟩ := hM.act_spec σ y.val
  exact ⟨⟨z,hu,hc⟩,c,hc',he⟩

theorem Arithmetic.curve : (F.curve L).Arithmetic :=
  ⟨hF.stable_slice hL,L.algebraic_punctures hL hF.1,Chow.algebraic_bind₁ hL.2.2 hF.2.1⟩

end CoverProjection

def SurjectiveCurve.rebase (A : M.SurjectiveCurve) (y : A.C.X) : M.SurjectiveCurve :=
  { A with w := A.C.M.point y, loops := A.loops_at _ }

theorem SurjectiveCurve.exists_arithmetic_rebase (A : M.SurjectiveCurve) (hM : M.StableOverAlgebraics)
    (h : A.proj.Arithmetic) (he : ∀ σ y, A.f (h.stable.act σ y) = hM.act σ (A.f y)) :
    ∃ y, (A.rebase y).Arithmetic hM := by
  let N := A.C.M
  let x := N.value A.w
  obtain ⟨y,_,_,_,hy⟩ := h.stable.exists_algebraicPoint_in_chart N.definedOverAlgebraics_univ
    (mem_univ x) (A.proj.coord_ne x) Filter.univ_mem
  exact ⟨y,h,he,hy⟩

variable [IrreducibleSpace X]

theorem StableOverAlgebraics.exists_embedded_surjective_curve [Nontrivial X]
    (hM : M.StableOverAlgebraics) (hs : M.Smooth) :
    ∃ A : M.SurjectiveCurve, A.Arithmetic hM ∧ Topology.IsEmbedding A.f ∧
      IsLocallyClosed (range A.f) ∧ Topology.IsEmbedding A.regular.onPoints := by
  obtain ⟨d,F,hF⟩ := hM.exists_coverProjection
  cases d with
  | zero =>
    obtain ⟨x,y,hxy⟩ := exists_pair_ne X
    exact (hxy ((M.subsingleton_of_coverProjection_zero F).elim x y)).elim
  | succ d =>
    obtain ⟨L,hL⟩ := exists_arithmetic_affineSlice F.ne_zero
    haveI := F.irreducible_slice L
    let C : ModelObj := { X := F.slice L, n := n, M := F.model L, smooth := (F.curve L).smooth.smooth }
    obtain ⟨y,hy⟩ := F.loops_slice L hs
    have h := F.coordinates L
    let A : M.SurjectiveCurve := ⟨C,L.P,F.curve L,Subtype.val,h.regular,y,hy⟩
    obtain ⟨w,hw⟩ := A.exists_arithmetic_rebase hM (hF.curve hL) (h.act_eq _ hM)
    exact ⟨A.rebase w,hw,h.isEmbedding,h.isLocallyClosed_range,h.isEmbedding_points⟩

theorem StableOverAlgebraics.exists_surjective_curve (hM : M.StableOverAlgebraics) (hs : M.Smooth) :
    ∃ A : M.SurjectiveCurve, A.Arithmetic hM := by
  rcases subsingleton_or_nontrivial X with h | h
  · haveI := h
    haveI : Subsingleton M.Points := ⟨fun x y => congrArg M.point (Subsingleton.elim (M.value x) (M.value y))⟩
    haveI : Nontrivial (AffineLine.Space ∅) := ⟨⟨AffineLine.of 0 (by simp),AffineLine.of 1 (by simp),
      fun he => zero_ne_one (congrArg AffineLine.coord he)⟩⟩
    obtain ⟨B,hB,_⟩ := AffineLine.stable.exists_embedded_surjective_curve (AffineLine.smooth ∅)
    obtain ⟨x,_⟩ := (whole X).isIrreducible.nonempty
    let hf := B.C.M.regular_const M x
    have hl : Function.Surjective (FundamentalGroup.map hf.onPoints B.w) := by
      intro a
      refine ⟨1,?_⟩
      rw [map_one]
      obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
      have he : Path.refl (hf.onPoints B.w) = γ := by ext t; exact Subsingleton.elim _ _
      change Path.Homotopic.Quotient.mk (Path.refl (hf.onPoints B.w)) = a.toPath
      rwa [he]
    exact ⟨⟨B.C,B.P,B.proj,fun _ => x,hf,B.w,hl⟩,hB.proj,fun _ _ => Subsingleton.elim _ _,hB.marked⟩
  haveI := h
  obtain ⟨A,hA,_⟩ := hM.exists_embedded_surjective_curve hs
  exact ⟨A,hA⟩

end ZilberPink.Coordinates.ProjectiveModel

import ZilberPink.AAGCurveTransport
import ZilberPink.AALDescent
import ZilberPink.ArithmeticLine
import ZilberPink.ProjectiveDensity
import ZilberPink.FiniteProjectionTest

/-!
# Arithmetic structure on a curve projection

The punctures and the polynomial parameter are algebraic.
Every point of a fiber over an algebraic parameter is
algebraic, since its arithmetic orbit is finite.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set PrimeChart.ArithmeticProjection

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}

theorem StableOverAlgebraics.algebraicPoint_of_finite_orbit (h : M.StableOverAlgebraics) (x : X)
    (hf : (range fun σ : ArithmeticAut => h.act σ x).Finite) : M.AlgebraicPoint x := by
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (M.nonzero x)
  apply M.algebraicPoint_of_chart hj
  intro i
  apply algebraic_of_finite_orbit
  apply (hf.image (fun u => M.chart j u i)).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨h.act σ x,mem_range_self σ,congrFun (h.chart_act σ hj).2 i⟩

namespace CurveProjection

variable {P : Finset ℂ} (G : N.CurveProjection P)

structure Arithmetic : Prop where
  stable : N.StableOverAlgebraics
  punctures : ∀ z ∈ P, IsAlgebraic ℚ z
  parameter : Algebraic G.param

namespace Arithmetic

variable {G} (h : G.Arithmetic)

theorem apply_coord (σ : ArithmeticAut) (x : T) :
    AffineLine.coord (G.f (h.stable.act σ x)) = σ (AffineLine.coord (G.f x)) := by
  rw [← G.parameter,← G.parameter,(h.stable.chart_act σ (G.coord_ne x)).2,eval_arithmetic σ _ h.parameter]

include h in
theorem algebraicPoint_iff (x : T) : N.AlgebraicPoint x ↔ IsAlgebraic ℚ (AffineLine.coord (G.f x)) := by
  constructor
  · intro hx
    apply algebraic_of_finite_orbit
    apply (finite_singleton (AffineLine.coord (G.f x))).subset
    rintro _ ⟨σ,rfl⟩
    exact (h.apply_coord σ x).symm.trans (congrArg (AffineLine.coord ∘ G.f) (h.stable.act_of_algebraicPoint σ hx))
  intro hx
  apply h.stable.algebraicPoint_of_finite_orbit
  apply ((G.finite ((AffineLine.model P).point (G.f x))).image N.value).subset
  rintro _ ⟨σ,rfl⟩
  refine ⟨N.point (h.stable.act σ x),?_,rfl⟩
  exact congrArg (AffineLine.model P).point (AffineLine.coord_injective ((h.apply_coord σ x).trans (σ.fix hx)))

include h in
theorem equations : ∃ F : Finset (PrimeChart.Pol m), (∀ p ∈ F, Algebraic p) ∧
    ∀ v, v ∈ range (N.chart G.j) ↔ (∀ p ∈ F, MvPolynomial.eval v p = 0) ∧ MvPolynomial.eval v G.param ∉ P := by
  classical
  let V := range (N.chart G.j)
  have hv : Invariant V := by
    rintro σ _ ⟨x,rfl⟩
    exact ⟨h.stable.act σ x,(h.stable.chart_act σ (G.coord_ne x)).2⟩
  let S := {p : PrimeChart.Pol m | Algebraic p ∧ ∀ v ∈ V, MvPolynomial.eval v p = 0}
  obtain ⟨F,hF⟩ := finite_nonzero_tests (Subtype.val : S → _)
  refine ⟨F.image Subtype.val,?_,fun v => ?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact q.property.1
  constructor
  · intro hx
    refine ⟨fun p hp => ?_,((G.image v).mp hx).2⟩
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact q.property.2 v hx
  rintro ⟨he,hp⟩
  refine (G.image v).mpr ⟨fun p hq => ?_,hp⟩
  by_contra hn
  obtain ⟨q,ha,hq',hn'⟩ := hv.separator (fun y hy => ((G.image y).mp hy).1 _ hq) hn
  obtain ⟨r,hr,hr'⟩ := hF v ⟨q,ha,hq'⟩ hn'
  exact hr' (he _ (Finset.mem_image_of_mem _ hr))

end Arithmetic
end CurveProjection

structure SurjectiveCurve.Arithmetic (A : M.SurjectiveCurve) (hM : M.StableOverAlgebraics) : Prop where
  proj : A.proj.Arithmetic
  commutes : ∀ σ y, A.f (proj.stable.act σ y) = hM.act σ (A.f y)
  marked : A.C.M.AlgebraicPoint (A.C.M.value A.w)

namespace SurjectiveCurve.Arithmetic

variable {A : M.SurjectiveCurve} {hM : M.StableOverAlgebraics} (h : A.Arithmetic hM)

include h in
theorem algebraic_image {y : A.C.X} (hy : A.C.M.AlgebraicPoint y) : M.AlgebraicPoint (A.f y) := by
  apply hM.algebraicPoint_of_finite_orbit
  apply (finite_singleton (A.f y)).subset
  rintro _ ⟨σ,rfl⟩
  exact (h.commutes σ y).symm.trans (congrArg A.f (h.proj.stable.act_of_algebraicPoint σ hy))

end SurjectiveCurve.Arithmetic

end ZilberPink.Coordinates.ProjectiveModel

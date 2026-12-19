import ZilberPink.PeriodRationalSums
import ZilberPink.EqualPeriodCurve
import ZilberPink.FiniteProjectionTest
import ZilberPink.ZLCut

/-!
# Affine tests for an algebraic correspondence with a curve

The curve is in one fixed affine chart. The equations on
the Segre model can be evaluated on the tensor of any two
affine chart representatives.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set MvPolynomial AffineTest

variable {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T] {m n : ℕ}
  {M : ProjectiveModel Y m} {N : ProjectiveModel T n} {P : Finset ℂ}

theorem CurveProjection.test_image (A : N.CurveProjection P) : Test (range (N.chart A.j)) := by
  classical
  obtain ⟨F,hF⟩ := finite_nonzero_tests (Subtype.val : A.relations → MvPolynomial (Fin n) ℂ)
  have h : Test {v : Vec n | ∀ t : F, eval v t.val.val = 0} := Test.forall' fun t => Test.zero _
  have ht : Test {v : Vec n | ∃ t : P, eval v A.param = t.val} :=
    Test.exists' fun t => Test.eq ⟨_,fun _ => rfl⟩ (Expression.const _)
  convert h.inter ht.compl using 1
  ext v
  rw [A.image]
  change _ ↔ (∀ t : F, eval v t.val.val = 0) ∧ ¬ ∃ t : P, eval v A.param = t.val
  constructor
  · exact fun hv => ⟨fun t => hv.1 _ t.val.property,fun ⟨t,he⟩ => hv.2 (he.symm ▸ t.property)⟩
  intro hv
  refine ⟨fun p hp => ?_,fun h => hv.2 ⟨⟨_,h⟩,rfl⟩⟩
  by_contra hn
  obtain ⟨j,hj,hne⟩ := hF v ⟨p,hp⟩ hn
  exact hne (hv.1 ⟨j,hj⟩)

theorem CurveProjection.exists_test (A : N.CurveProjection P) {R : Set (M.Product N)} (hR : IsClosed R) :
    ∃ S : Set (Fin m ⊕ Fin n → ℂ), Test S ∧ ∀ (j : Fin m) (y : Y), M.rep y j ≠ 0 →
      fiber S (M.chart j y) = N.chart A.j '' {t | Product.mk y t ∈ R} := by
  classical
  obtain ⟨_,F,hF,he⟩ := (M.segre N).exists_degreeCut hR
  let q := fun v : Fin m ⊕ Fin n → ℂ => Segre.tensor (v ∘ Sum.inl) (v ∘ Sum.inr)
  have hq (k) : Expression (fun v => q v k) := by
    refine ⟨X (Sum.inl (finProdFinEquiv.symm k).1) * X (Sum.inr (finProdFinEquiv.symm k).2),fun v => ?_⟩
    rw [map_mul,eval_X,eval_X]
    rfl
  let S := {v : Fin m ⊕ Fin n → ℂ | v ∘ Sum.inr ∈ range (N.chart A.j) ∧ ∀ p : F, eval (q v) p.val = 0}
  have hs : Test S := (A.test_image.preimage (fun k => Expression.proj (Sum.inr k : Fin m ⊕ Fin n))).inter
    (Test.forall' fun p : F => (Test.zero p.val).preimage hq)
  refine ⟨S,hs,fun j y hy => ?_⟩
  have hh (t : T) : (∀ p : F, eval (Segre.tensor (M.chart j y) (N.chart A.j t)) p.val = 0) ↔ Product.mk y t ∈ R := by
    let a : M.Product N := ⟨y,t⟩
    have hn : (M.segre N).rep a (Segre.index j A.j) ≠ 0 := (M.segre_nonzero_iff N).mpr ⟨hy,A.coord_ne _⟩
    have h (p : F) : eval (Segre.tensor (M.chart j y) (N.chart A.j t)) p.val = 0 ↔ eval ((M.segre N).rep a) p.val = 0 := by
      obtain ⟨_,_,hd⟩ := hF _ p.property
      have ht := (M.segre N).chart_zero_homogeneous hd hn
      rw [M.segre_chart N] at ht
      exact ht
    rw [he]
    exact ⟨fun ht p hp => (h ⟨p,hp⟩).mp (ht ⟨p,hp⟩),fun ht p => (h p).mpr (ht _ p.property)⟩
  ext w
  change w ∈ range (N.chart A.j) ∧ (∀ p : F, eval (Segre.tensor (M.chart j y) w) p.val = 0) ↔ _
  exact ⟨fun ⟨⟨t,he⟩,ht⟩ => ⟨t,(hh t).mp (he.symm ▸ ht),he⟩,
    fun ⟨t,ht,he⟩ => ⟨⟨t,he⟩,he ▸ (hh t).mpr ht⟩⟩

end ZilberPink.Coordinates.ProjectiveModel

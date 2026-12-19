import ZilberPink.PeriodRationalRelation

/-!
# Constructible tests on the target of an algebraic projection
-/

namespace ZilberPink.Coordinates

open Set AffineTest

variable {n m : ℕ}

theorem AlgebraicCone.test {S : Set (Vec n)} (h : AlgebraicCone S) : Test S := by
  classical
  obtain ⟨T,he⟩ := h.1
  obtain ⟨F,hF⟩ := finite_nonzero_tests (Subtype.val : T → MvPolynomial (Fin n) ℂ)
  have ht : Test {v : Vec n | ∀ t : F, MvPolynomial.eval v t.val.val = 0} := Test.forall' fun t => Test.zero _
  convert ht using 1
  ext v
  rw [he]
  constructor
  · exact fun h t => h _ t.val.property
  intro h p hp
  by_contra hn
  obtain ⟨j,hj,hne⟩ := hF v ⟨p,hp⟩ hn
  exact hne (h ⟨j,hj⟩)

namespace ProjectiveModel

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  (M : ProjectiveModel X n) (N : ProjectiveModel T m)

theorem test_snd_image {R : Set (M.Product N)} (hR : IsClosed R) :
    ∃ S : Set (Vec m), Test S ∧ ∀ y j, N.rep y j ≠ 0 →
      (N.chart j y ∈ S ↔ y ∈ Product.snd '' R) := by
  obtain ⟨C,D,hC,hD,he⟩ := M.locallyClosed
  obtain ⟨B,hB,hr⟩ := ((M.segre N).closed_iff R).mp hR
  let S := {w : Vec m | ∃ v : Vec n, v ≠ 0 ∧ v ∈ C \ D ∧ Segre.tensor v w ∈ B}
  have hT : Test S := by
    apply Test.for_some
    let f := fun z : Fin m ⊕ Fin n → ℂ => z ∘ Sum.inr
    have hf (j) : Expression (fun z => f z j) := Expression.proj _
    have hq (k) : Expression (fun z : Fin m ⊕ Fin n → ℂ => Segre.tensor (f z) (z ∘ Sum.inl) k) := by
      refine ⟨MvPolynomial.X (Sum.inr (finProdFinEquiv.symm k).1) *
        MvPolynomial.X (Sum.inl (finProdFinEquiv.symm k).2),fun v => ?_⟩
      rw [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_X]
      rfl
    exact (Test.tuple_eq (g := fun _ => (0 : Vec n)) hf (fun _ => Expression.const _)).compl.inter
      (((hC.test.inter hD.test.compl).preimage hf).inter (hB.test.preimage hq))
  refine ⟨S,hT,fun y j hj => ?_⟩
  have ht : N.chart j y = (N.rep y j)⁻¹ • N.rep y := funext fun i => div_eq_inv_mul _ _
  have hall (x : X) (a : ℂ) (ha : a ≠ 0) :
      Segre.tensor (a • M.rep x) (N.chart j y) ∈ B ↔ Product.mk x y ∈ R := by
    rw [ht,Segre.tensor_smul,hr]
    change _ ↔ Segre.tensor (M.rep x) (N.rep y) ∈ B
    have hn := mul_ne_zero ha (inv_ne_zero hj)
    refine ⟨fun h => ?_,fun h => hB.2 _ h _ hn⟩
    simpa only [inv_smul_smul₀ hn] using hB.2 _ h _ (inv_ne_zero hn)
  constructor
  · rintro ⟨v,hv,hc,hb⟩
    obtain ⟨x,a,ha,rfl⟩ := (he _ hv).mp hc
    exact ⟨⟨x,y⟩,(hall x a ha).mp hb,rfl⟩
  rintro ⟨⟨x,t⟩,hx,heq⟩
  change t = y at heq
  subst t
  refine ⟨M.rep x,M.nonzero x,(he _ (M.nonzero x)).mpr ⟨x,1,one_ne_zero,(one_smul _ _).symm⟩,?_⟩
  simpa only [one_smul] using (hall x 1 one_ne_zero).mpr hx

end ProjectiveModel
end ZilberPink.Coordinates

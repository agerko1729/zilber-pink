import ZilberPink.PeriodRationalImageTest

/-!
# All nonzero representatives of fibers of a projective relation
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
open AffineTest
variable (M : ProjectiveModel X n) (N : ProjectiveModel T m)

def representatives (A : Set X) : Set (Vec n) :=
  {v | ∃ x ∈ A, ∃ a : ℂ, a ≠ 0 ∧ v = a • M.rep x}

theorem test_fibers {R : Set (M.Product N)} (hR : IsClosed R) :
    ∃ S : Set (Fin m ⊕ Fin n → ℂ), Test S ∧ ∀ y j, N.rep y j ≠ 0 →
      fiber S (N.chart j y) = M.representatives {x | Product.mk x y ∈ R} := by
  obtain ⟨C,D,hC,hD,he⟩ := M.locallyClosed
  obtain ⟨B,hB,hr⟩ := ((M.segre N).closed_iff R).mp hR
  let S := {z : Fin m ⊕ Fin n → ℂ | (z ∘ Sum.inr) ≠ 0 ∧ (z ∘ Sum.inr) ∈ C \ D ∧
    Segre.tensor (z ∘ Sum.inr) (z ∘ Sum.inl) ∈ B}
  have hT : Test S := by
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
  ext v
  change (v ≠ 0 ∧ v ∈ C \ D ∧ Segre.tensor v (N.chart j y) ∈ B) ↔ _
  constructor
  · rintro ⟨hv,hc,hb⟩
    obtain ⟨x,a,ha,rfl⟩ := (he _ hv).mp hc
    exact ⟨x,(hall x a ha).mp hb,a,ha,rfl⟩
  rintro ⟨x,hx,a,ha,rfl⟩
  have hn := smul_ne_zero ha (M.nonzero x)
  exact ⟨hn,(he _ hn).mpr ⟨x,a,ha,rfl⟩,(hall x a ha).mpr hx⟩

end ProjectiveModel
end
end ZilberPink.Coordinates

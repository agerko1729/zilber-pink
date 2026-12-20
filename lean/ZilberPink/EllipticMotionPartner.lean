import ZilberPink.EllipticMotionWitness

/-!
# All conjugates meet the same projective germ in the invariant coordinate
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

variable {A : ℂ → Mat 2} {p q : Polynomial ℂ}
namespace RelativeWitness

variable (H : RelativeWitness A p q x)

def movedRatio (σ : ArithmeticAut) (p q : Polynomial ℂ) :=
  ratio (p.map σ.toRingHom) (q.map σ.toRingHom)

include H in
theorem at_center (σ : ArithmeticAut) : movedRatio σ p q (σ x) = ratio p q x :=
  (ratio_map σ _ _ _).trans (σ.fix H.value)

include H in
theorem ratio_jets (σ : ArithmeticAut) :
    GermPair σ (fun t => ratio p q (x+t)-ratio p q x) (fun t => movedRatio σ p q (σ x+t)-ratio p q x) := by
  have h := (ratio_pair σ p q H.denominator).sub (GermPair.const σ (ratio p q x))
  apply congr_pair h (EventuallyEq.rfl)
  refine Eventually.of_forall fun t => ?_
  change σ (ratio p q (σ.symm (σ x+t))) - σ (ratio p q x) = _
  rw [σ.fix H.value,← ratio_map σ,σ.apply_symm_apply]
  rfl

private theorem product {B C D E : ℂ → Mat 2}
    (h : ∀ i j, GermPair σ (fun t => B t i j) (fun t => C t i j))
    (k : ∀ i j, GermPair σ (fun t => D t i j) (fun t => E t i j)) (i j : Fin 2) :
    GermPair σ (fun t => (B t * D t) i j) (fun t => (C t * E t) i j) := by
  have a := (h i 0).mul (k 0 j)
  have b := (h i 1).mul (k 1 j)
  simp only [mul_apply,Fin.sum_univ_two]
  refine ⟨a.left.add b.left,a.right.add b.right,fun n => ?_⟩
  rw [iteratedDeriv_fun_add a.left.contDiffAt b.left.contDiffAt,
    iteratedDeriv_fun_add a.right.contDiffAt b.right.contDiffAt,map_add,a.derivatives,b.derivatives]

include H in
theorem partner (ha : Regular P A) (hx : x ∉ P) (σ : ArithmeticAut) :
    ∃ W : ℂ → Mat 2, (∀ᶠ t in 𝓝 (σ x), LinearAt (conjugate σ A) W t) ∧ (W (σ x)).det ≠ 0 ∧
      ∀ᶠ t in 𝓝 (σ x), W t 1 0 = -(W t 1 1 * H.slope (movedRatio σ p q t)) := by
  obtain ⟨W,hW,hd,he⟩ := exists_conjugate ha hx H.linear H.invertible σ
  let F := fun t => H.F (ratio p q (x+t)-ratio p q x)
  let G := fun t => H.F (movedRatio σ p q (σ x+t)-ratio p q x)
  have hg : movedRatio σ p q (σ x+0)-ratio p q x = 0 := by rw [add_zero,H.at_center,sub_self]
  have hF (i j) : GermPair σ (fun t => F t i j) (fun t => G t i j) :=
    (H.rationalJets σ i j).compose (H.ratio_jets σ) (by simp) hg
  have hu := (product (B:=fun t => H.U (x+t)) (C:=fun t => W (σ x+t)) he hF 1 0).zero_iff.mp
    ((translate x).eventually H.upper)
  have ht := (H.ratio_jets σ).right.continuousAt.tendsto
  rw [hg] at ht
  refine ⟨W,hW,hd,untranslate ?_⟩
  filter_upwards [hu,ht.eventually H.denominator_near] with t hu hd
  rw [mul_apply,Fin.sum_univ_two] at hu
  rw [slope,← mul_div_assoc,← neg_div,eq_div_iff hd]
  exact eq_neg_of_add_eq_zero_left hu

end RelativeWitness
end EllipticMotion
end
end ZilberPink.Fuchsian

import ZilberPink.CauchyJetTranslate
import ZilberPink.FrameTaylorTransport

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open CauchyJet FrameTaylor RiemannCover MonoidAlgebra
namespace Frame
variable {I G : Type} [Fintype I] [DecidableEq I] [Group G] [Finite G] {d l : ℕ}
    {P : Finset ℂ} {n : ℕ} {M : Model P n} {D : Deck M G} {h : M.IsArithmetic}
    (A : Frame D h) (ρ : G →* Equiv.Perm I)

private theorem permute_fixed (u : MonoidAlgebra ℂ G) (hu : augmentation G u = 1)
    (w : I → ℂ) (hw : ∀ g, w ∘ ((ρ g)⁻¹ : Equiv.Perm I) = w) : (permute ℂ ρ u).mulVec w = w := by
  letI := Fintype.ofFinite G
  rw [permute_sum,Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec,Matrix.permMatrix_mulVec,hw,← Finset.sum_smul,← augmentation_eq,hu,one_smul]

/-- On the fixed subrepresentation of a permutation register a
normalized frame transports every polynomial exactly. -/
theorem transport_fixed (ha : ∀ x, augmentation G (A.value x) = 1 ∧ augmentation G (A.inverse x) = 1)
    (x y : M.Ω) (hd : d ≤ l) (v : Modes I d → ℂ)
    (hv : ∀ g k i, v (k,(ρ g)⁻¹ i) = v (k,i)) :
    (A.cauchyTransport ρ x y d l).mulVec v = v := by
  let p := (M.π x).val
  let q := (M.π y).val
  have hw (z : ℂ) (g) : polynomial v z ∘ ((ρ g)⁻¹ : Equiv.Perm I) = polynomial v z := by
    funext i
    simp only [comp_apply,polynomial,hv]
  have he (z : M.Ω) (b : Bool) (s t : ℂ) : (A.germ ρ z b s).mulVec (polynomial v t) = polynomial v t := by
    cases b
    · exact permute_fixed ρ _ (ha _).2 _ (hw t)
    exact permute_fixed ρ _ (ha _).1 _ (hw t)
  rw [A.cauchyTransport_apply]
  simp only [he,read_polynomial]
  rw [← shift_read p q,← shift_read q p,shift_twice p q hd]

end Frame
end
end ZilberPink.ArithmeticFrame

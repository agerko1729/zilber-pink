import ZilberPink.ArithmeticFrameAugmentation
import ZilberPink.ArithmeticFrameAlgebra

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover MonoidAlgebra
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G]
    {D : Deck M G} {h : M.IsArithmetic}

private theorem good_sub {f g : M.Ω → ℂ} (hf : Good h f) (hg : Good h g) :
    Good h (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add ((Good.const h (-1)).mul hg)

private theorem regular_sub (h : M.IsArithmetic) {f g : M.Ω → ℂ} (hf : Regular M f) (hg : Regular M g) :
    Regular M (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add ((Good.const h (-1)).regular.mul hg)

/-- Normalization leaves the deck transformation rule and the inverse
identities unchanged. -/
def Frame.normalized [Fintype G] (A : Frame D h) : Frame D h where
  value x := normalize (A.value x)
  inverse x := normalize (A.inverse x)
  left x := by rw [← normalize_mul,A.left,normalize_one]
  right x := by rw [← normalize_mul,A.right,normalize_one]
  action g x := by rw [A.action,normalize_mul,normalize_of]
  good g := by
    simp only [coeff_normalize]
    have ht : Good h (fun _ => (Fintype.card G : ℂ)⁻¹) := by
      simpa using Good.const h (Fintype.card G : K)⁻¹
    exact (A.good g).add ((good_sub (Good.one h) (Good.sum _ A.good)).mul ht)
  inverse_regular g := by
    simp only [coeff_normalize]
    have ht : Regular M (fun _ => (Fintype.card G : ℂ)⁻¹) := by
      simpa using (Good.const h (Fintype.card G : K)⁻¹).regular
    exact (A.inverse_regular g).add ((regular_sub h (Good.one h).regular (Regular.sum _ A.inverse_regular)).mul ht)

theorem Deck.normalized_frame [ConnectedSpace M.Ω] [Finite G] (D : Deck M G) (h : M.IsArithmetic) :
    ∃ A : Frame D h, ∀ x, augmentation G (A.value x) = 1 ∧ augmentation G (A.inverse x) = 1 := by
  letI := Fintype.ofFinite G
  obtain ⟨A⟩ := D.frame h
  exact ⟨A.normalized,fun _ => ⟨augmentation_normalize _,augmentation_normalize _⟩⟩

end
end ZilberPink.ArithmeticFrame

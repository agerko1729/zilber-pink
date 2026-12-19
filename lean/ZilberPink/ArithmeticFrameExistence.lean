import ZilberPink.ArithmeticFrameNormal
import ZilberPink.ArithmeticFrameNormalized
import ZilberPink.RiemannMomentExistence

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover PathCover
variable {P : Finset ℂ} {G : Type} [Group G] [Finite G] {z : punctured P}

/-- Every finite quotient of the fundamental group of an arithmetically
punctured affine line admits a normalized equivariant arithmetic frame.
No arithmeticity of the basepoint is needed. -/
theorem exists_normal_frame (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    (ρ : FundamentalGroup (punctured P) z →* G) (hs : Surjective ρ) :
    ∃ (n : ℕ) (M : Model P n) (h : M.IsArithmetic) (D : Deck M G)
      (x : M.layer z) (A : Frame D h),
      PathConnectedSpace M.Ω ∧ M.HasConjugates ∧
      (∀ a, (M.permutes z a x).val = D.act (ρ a)⁻¹ x.val) ∧
      ∀ y, augmentation G (A.value y) = 1 ∧ augmentation G (A.inverse y) = 1 := by
  letI := pathConnected_punctured P
  let b := hasBasis_of_isOpen (isOpen_punctured P)
  let T := NormalCover.sheets ρ b
  letI : PathConnectedSpace T.Total := NormalCover.connected ρ b hs
  obtain ⟨S⟩ := exists_sheets T.covering z (NormalCover.finite_fiber ρ b)
  obtain ⟨n,F,h,hF⟩ := S.exists_arithmetic_coordinates hP
  let M := Model.of F
  let D := Normal.deck ρ b F
  haveI : PathConnectedSpace M.Ω := inferInstanceAs (PathConnectedSpace T.Total)
  obtain ⟨A,hA⟩ := D.normalized_frame h
  exact ⟨n,M,h,D,⟨NormalCover.origin ρ b,rfl⟩,A,inferInstance,hF,Normal.endpoint ρ b F,hA⟩

end
end ZilberPink.ArithmeticFrame

import ZilberPink.GramLeakAnchor
import ZilberPink.GramLeakGroupModes
import ZilberPink.GramLeakCauchy

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor Matrix
variable {P : Finset ℂ} {n : ℕ} {M : Model P n}
    {G : Type} [Group G] [Finite G] {D : ArithmeticFrame.Deck M G} {h : M.IsArithmetic}
    (A : ArithmeticFrame.Frame D h) {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (d l : ℕ)

open CauchyGate
open scoped Kronecker
variable (X : Frame I)

theorem register_modes (e : Equiv.Perm I) :
    register I d e = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ e⁻¹.permMatrix ℂ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b <;> simp [register,modes,Matrix.permMatrixHom,h]

theorem commute_register {e : Equiv.Perm I} (he : Commute (e⁻¹.permMatrix ℂ) (gram X)) :
    Commute (register I d e) (gram (copies d X)) := by
  unfold Commute SemiconjBy
  rw [gram_copies,register_modes,← mul_kronecker_mul,← mul_kronecker_mul,he.eq]

theorem commute_transport (hX : Parallel ρ X) :
    Commute (A.cauchyTransport ρ x y d l) (gram (copies d X)) := by
  letI := Fintype.ofFinite G
  rw [← operator_transport]
  exact hX.intertwine _

theorem commute_word (hX : Parallel ρ X) (s : List (Step M I))
    (hs : ∀ a ∈ s, Commute (a.ideal⁻¹.permMatrix ℂ) (gram X)) :
    Commute (product A ρ d l s) (gram (copies d X)) := by
  induction s with
  | nil => exact Commute.one_left _
  | cons a s ih =>
    have hx : Commute (Step.actual A ρ d l a) (gram (copies d X)) := by
      have ha := hs a (List.mem_cons_self ..)
      cases a with
      | perm e =>
        simp only [Step.ideal] at ha
        exact commute_register d X ha
      | path x y γ => exact commute_transport A ρ x y d l X hX
    exact hx.mul_left (ih fun i hi => hs i (List.mem_cons_of_mem _ hi))

theorem commute_gate {T U : Matrix I I ℂ}
    (hT : Commute T (gram X)) (hU : Commute U (gram X)) :
    Commute (gate T U) (gram (double X)) := by
  have hd : gram (double X) = fromBlocks (gram X) 0 0 (gram X) := by
    simp [gram,double,fromBlocks_conjTranspose,fromBlocks_multiply]
  have h₁ := ((hT.add_left hT).sub_left ((hT.mul_left hU).mul_left hT)).eq
  have h₂ := ((hT.mul_left hU).sub_left (Commute.one_left _)).eq
  have h₃ := ((Commute.one_left (gram X)).sub_left (hU.mul_left hT)).eq
  unfold Commute SemiconjBy
  simp only [hd,gate,fromBlocks_multiply,mul_zero,zero_mul,add_zero,zero_add,h₁,h₂,h₃,hU.eq]

theorem parallel_gate (hX : Parallel ρ X) (s t : List (Step M I))
    (hs : ∀ a ∈ s, Commute (a.ideal⁻¹.permMatrix ℂ) (gram X))
    (ht : ∀ a ∈ t, Commute (a.ideal⁻¹.permMatrix ℂ) (gram X)) :
    let U := gate (product A ρ d l s) (product A ρ d l t)
    let Z := double (copies d X)
    leak U⁻¹ Z Z = logVol U ∧ leak U Z Z = logVol U := by
  have he := leak_of_intertwine (commute_gate _ (commute_word A ρ d l X hX s hs)
    (commute_word A ρ d l X hX t ht)).eq
  exact ⟨(leak_inv _ _ (det_gate ..)).trans he,he⟩

end
end ZilberPink.GramLeak

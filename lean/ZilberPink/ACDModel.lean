import ZilberPink.MetricCompact
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear tests on the negative weight quotients

The maps `J j` give integral coordinates modulo a descending
filtration. The maps `P j` test the limiting Hodge filtration
on the same quotients. The last coordinates are faithful.
-/

namespace ZilberPink.Coordinates.WeightDescent

open Set

abbrev Space (I : Type) := I → ℂ

def Integral {I : Type} (u : Space I) : Prop := ∀ i, ∃ n : ℤ, (n : ℂ) = u i

/-- Only the part at and below weight zero is needed for the induction.
`opposed` is an independence test on one quotient at a time. -/
structure Model (I : Type) where
  d : ℕ
  W : Submodule ℂ (Space I)
  N : Space I →ₗ[ℂ] Space I
  J : ℕ → Space I →ₗ[ℂ] Space I
  P : ℕ → Space I →ₗ[ℂ] Space I
  real : ∀ a, star a = a → star (N a) = N a
  integral : ∀ j ≤ d, ∀ a, Integral a → Integral (J j a)
  last : Function.Injective (J d)
  first : ∀ a ∈ W, J 0 (N a) = 0
  nested : ∀ j < d, ∀ b, J (j+1) b = 0 → J j b = 0
  lowers : ∀ j < d, ∀ b, J j b = 0 → J (j+1) (N b) = 0
  tests : ∀ j ≤ d, ∀ b, J j b = 0 → P j b = 0
  opposed : ∀ j < d, ∀ a ∈ W, star a = a → P j a = 0 → J j (N a) = 0 →
    ∀ b, star b = b → J j b = 0 → P (j+1) (b + Complex.I • N a) = 0 →
      J (j+1) b = 0 ∧ J (j+1) (N a) = 0

variable {I : Type}

theorem map_real (F : Space I →ₗ[ℂ] Space I) (c : ℝ) (x : Space I) :
    F (c • x) = c • F x := (F.restrictScalars ℝ).map_smul c x

theorem real_smul_star {x : Space I} (h : star x = x) (c : ℝ) : star (c • x) = c • x := by
  rw [star_smul,star_trivial,h]

private theorem factor {E F G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (h : ∀ x, A x = 0 → B x = 0) :
    ∃ L : F →ₗ[ℝ] G, ∀ x, L (A x) = B x := by
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨L,hL⟩ := (B.comp g).exists_extend
  refine ⟨L,fun x => (LinearMap.congr_fun hL (A.rangeRestrict x)).trans ?_⟩
  have he : A (g (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (LinearMap.congr_fun hg (A.rangeRestrict x))
  have hz := h (g (A.rangeRestrict x) - x) (by rw [map_sub,he,sub_self])
  rw [map_sub,sub_eq_zero] at hz
  exact hz

namespace Model

variable (D : Model I) {j : ℕ}

theorem stable (hj : j ≤ D.d) {b : Space I} (hb : D.J j b = 0) : D.J j (D.N b) = 0 := by
  rcases hj.lt_or_eq with h | rfl
  · exact D.nested j h _ (D.lowers j h b hb)
  have he := D.last (hb.trans (map_zero _).symm)
  rw [he,map_zero,map_zero]

/-- The two real pieces of the next quotient can be read linearly
from the single complex Hodge test. -/
theorem exists_recovery (hj : j < D.d) :
    ∃ L : Space I →ₗ[ℝ] Space I × Space I,
      ∀ a ∈ D.W, star a = a → D.P j a = 0 → D.J j (D.N a) = 0 →
        ∀ b, star b = b → D.J j b = 0 →
          L (D.P (j+1) (b + Complex.I • D.N a)) = (D.J (j+1) b,D.J (j+1) (D.N a)) := by
  let U : Submodule ℝ (Space I × Space I) :=
    { carrier := {p | p.1 ∈ D.W ∧ star p.1 = p.1 ∧ D.P j p.1 = 0 ∧ D.J j (D.N p.1) = 0 ∧
        star p.2 = p.2 ∧ D.J j p.2 = 0}
      zero_mem' := by simp
      add_mem' := by
        rintro x y ⟨hx,hx₁,hx₂,hx₃,hx₄,hx₅⟩ ⟨hy,hy₁,hy₂,hy₃,hy₄,hy₅⟩
        refine ⟨D.W.add_mem hx hy,?_⟩
        simp [hx₁,hx₂,hx₃,hx₄,hx₅,hy₁,hy₂,hy₃,hy₄,hy₅]
      smul_mem' := by
        rintro c x ⟨hx,hx₁,hx₂,hx₃,hx₄,hx₅⟩
        refine ⟨(D.W.restrictScalars ℝ).smul_mem c hx,?_⟩
        simp [real_smul_star hx₁,real_smul_star hx₄,hx₂,hx₃,hx₅] }
  let Z := LinearMap.fst ℂ (Space I) (Space I)
  let Y := LinearMap.snd ℂ (Space I) (Space I)
  let A := ((D.P (j+1)).comp (Y + Complex.I • D.N.comp Z)).restrictScalars ℝ
  let B := (((D.J (j+1)).comp Y).prod ((D.J (j+1)).comp (D.N.comp Z))).restrictScalars ℝ
  have hh (p : U) (h : (A.comp U.subtype) p = 0) : (B.comp U.subtype) p = 0 := by
    obtain ⟨hw,ha,ht,hn,hb,hj'⟩ := p.property
    obtain ⟨h₁,h₂⟩ := D.opposed j hj _ hw ha ht hn _ hb hj' h
    exact Prod.ext h₁ h₂
  obtain ⟨L,hL⟩ := factor _ _ hh
  exact ⟨L,fun a ha ha' hp hn b hb hb' => hL ⟨(a,b),ha,ha',hp,hn,hb,hb'⟩⟩

end Model
end ZilberPink.Coordinates.WeightDescent

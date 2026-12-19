import ZilberPink.FrameConjugateComponents
import ZilberPink.FrameConjugateTransport

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover ArithmeticFrame CauchyGate FrameTaylor
variable {P Q : Finset ℂ} {n : ℕ} {M : Model P n} {N : Model Q n} {σ : ℂ ≃+* ℂ}
    (c : M.Conjugate σ N) {I : Type}

/-- Choose a path between the conjugate lifts. Only the endpoints
affect the matrix, and the chosen path need not be short. -/
def step : Step M I → Step N I
  | .perm e => .perm e
  | .path x y γ => .path (c.map x) (c.map y) (Classical.choice (c.joined ⟨γ⟩))

theorem centers (a : Step M I) {K : Set ℂ} (ha : a.centers K) : (step c a).centers (σ '' K) := by
  rcases a with e|⟨x,y,γ⟩
  · exact True.intro
  simp only [step,Step.centers,c.proj]
  exact ⟨mem_image_of_mem _ ha.1,mem_image_of_mem _ ha.2⟩

@[simp] theorem ideal (a : Step M I) : (step c a).ideal = a.ideal := by cases a <;> rfl

@[simp] theorem ideal_word (s : List (Step M I)) : permutation (s.map (step c)) = permutation s := by
  simp [permutation,List.map_map,Function.comp_def]

variable {h : M.IsArithmetic} {G : Type} [Group G] [Finite G] {D : Deck M G}
    (A : Frame D h) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)

theorem actual (d l : ℕ) (a : Step M I) (ha : a.centers {t | IsAlgebraic ℚ t}) :
    Step.actual (frame c A) ρ d l (step c a) = (Step.actual A ρ d l a).map σ.toRingHom := by
  rcases a with e|⟨x,y,γ⟩
  · exact (map_register σ e d).symm
  exact cauchyTransport c A ρ ha.1 ha.2 d l

theorem word (d l : ℕ) (s : List (Step M I)) (hs : ∀ a ∈ s, a.centers {t | IsAlgebraic ℚ t}) :
    product (frame c A) ρ d l (s.map (step c)) = (product A ρ d l s).map σ.toRingHom := by
  induction s with
  | nil => simp [product]
  | cons a s ih =>
    have h' := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    change Step.actual (frame c A) ρ d l (step c a) * product (frame c A) ρ d l (s.map (step c)) =
      (Step.actual A ρ d l a * product A ρ d l s).map σ.toRingHom
    rw [Matrix.map_mul,actual c A ρ d l a (hs a (List.mem_cons_self ..)),h']

theorem gates (d l : ℕ) (s t : List (Step M I))
    (hs : ∀ a ∈ s, a.centers {t | IsAlgebraic ℚ t}) (ht : ∀ a ∈ t, a.centers {t | IsAlgebraic ℚ t}) :
    let U := gate (product A ρ d l s) (product A ρ d l t)
    let V := gate (product (frame c A) ρ d l (s.map (step c))) (product (frame c A) ρ d l (t.map (step c)))
    V = U.map σ.toRingHom ∧ V⁻¹ = U⁻¹.map σ.toRingHom := by
  dsimp only
  rw [word c A ρ d l s hs,word c A ρ d l t ht,gate_map,map_inverse]
  exact ⟨rfl,rfl⟩

end
end ZilberPink.FrameConjugate

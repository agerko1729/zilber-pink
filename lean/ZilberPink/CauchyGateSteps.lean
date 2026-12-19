import ZilberPink.FrameTaylorTransport

namespace ZilberPink.CauchyGate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor ArithmeticFrame
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {I : Type}

/-- A permutation of the register acts identically on the mode index. -/
def modes (I : Type) (d : ℕ) : Equiv.Perm I →* Equiv.Perm (Modes I d) where
  toFun e := (Equiv.refl (Fin d)).prodCongr e
  map_one' := by apply Equiv.ext; intro x; rfl
  map_mul' _ _ := by apply Equiv.ext; intro x; rfl

def register (I : Type) [Fintype I] [DecidableEq I] (d : ℕ) :
    Equiv.Perm I →* Matrix (Modes I d) (Modes I d) ℂ :=
  Matrix.permMatrixHom.comp (modes I d)

/-- A path specifies the flat labels at its endpoints. -/
inductive Step (M : Model P n) (I : Type)
  | perm : Equiv.Perm I → Step M I
  | path : (x y : M.Ω) → Path x y → Step M I

def Step.ideal : Step M I → Equiv.Perm I
  | .perm e => e
  | .path _ _ _ => 1

def Step.short (K : Set ℂ) (δ : ℝ) : Step M I → Prop
  | .perm _ => True
  | .path _ y γ => (M.π y).val ∈ K ∧ ∀ t, dist (M.π (γ t)).val (M.π y).val ≤ δ

def Step.centers (T : Set ℂ) : Step M I → Prop
  | .perm _ => True
  | .path x y _ => (M.π x).val ∈ T ∧ (M.π y).val ∈ T

def permutation (s : List (Step M I)) : Equiv.Perm I := (s.map Step.ideal).prod

variable {G : Type} [Group G] [Finite G] {D : Deck M G} {h : M.IsArithmetic}
    (A : Frame D h) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)

def Step.actual (d l : ℕ) : Step M I → Matrix (Modes I d) (Modes I d) ℂ
  | .perm e => register I d e
  | .path x y _ => A.cauchyTransport ρ x y d l

/-- Lists use the matrix product order. The last step acts first. -/
def product (d l : ℕ) (s : List (Step M I)) : Matrix (Modes I d) (Modes I d) ℂ :=
  (s.map (Step.actual A ρ d l)).prod

theorem register_permutation (d : ℕ) (s : List (Step M I)) :
    register I d (permutation s) = (s.map (fun a => register I d a.ideal)).prod := by
  induction s with
  | nil => simp [permutation]
  | cons a s ih =>
    simpa only [permutation,List.map_cons,List.prod_cons,map_mul] using
      congrArg (register I d a.ideal * ·) ih

end
end ZilberPink.CauchyGate

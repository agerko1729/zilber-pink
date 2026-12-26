import ZilberPink.Spectrum.Presentations.Expansion
import ZilberPink.Spectrum.Presentations.Mesh

/-!
# Scored expressions for relative tests

Each leaf occurrence has its own real score. The tree fixes the
rational equation and output matrices before any place or
functional is chosen. Shifts add to the scores and leave both
matrices unchanged. See §§B2–B3 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
noncomputable section
variable {γ : Type} {α : Type*} {L : Ultrafilter α} {X : Type*} [Lattice X]

namespace Formula
variable (T : Shifted L X) (A : γ → X)

def eval : (a : Formula γ) → (Sigma a.μ → ℝ) → X
  | .leaf t, s => T.sh (s (first t)) (A t)
  | .join a b, s => eval a (leftScore s) ⊔ eval b (rightScore s)
  | .meet a b, s => eval a (leftScore s) ⊓ eval b (rightScore s)

theorem eval_shift (a : Formula γ) (s : Sigma a.μ → ℝ) (r : ℝ) :
    eval T A a (fun i => r + s i) = T.sh r (eval T A a s) := by
  induction a with
  | leaf t => exact (T.add r (s (first t)) (A t)).symm
  | join a b ha hb =>
    exact (congrArg₂ (· ⊔ ·) (ha (leftScore s)) (hb (rightScore s))).trans ((T.sh r).map_sup _ _).symm
  | meet a b ha hb =>
    exact (congrArg₂ (· ⊓ ·) (ha (leftScore s)) (hb (rightScore s))).trans ((T.sh r).map_inf _ _).symm

end Formula

structure Expr (γ : Type) where
  tree : Formula γ
  score : Sigma tree.μ → ℝ

namespace Expr

def leaf (t : γ) (r : ℝ := 0) : Expr γ := ⟨.leaf t, fun _ => r⟩

variable (e f : Expr γ)

private def scores (i : Σ t, e.tree.μ t ⊕ f.tree.μ t) :=
  Sum.elim (fun j => e.score ⟨i.1,j⟩) (fun j => f.score ⟨i.1,j⟩) i.2

def join : Expr γ := ⟨.join e.tree f.tree,e.scores f⟩
def meet : Expr γ := ⟨.meet e.tree f.tree,e.scores f⟩
def shift (r : ℝ) : Expr γ := ⟨e.tree,fun i => r + e.score i⟩

def threshold (r : ℝ) := e.join (f.shift (-r))

private def fold : List ℝ → Expr γ
  | [] => e.meet f
  | r :: rs => ((e.shift r).meet (f.shift (-r))).join (fold rs)

/-- Use the unshifted meet once and sort the remaining shifts. -/
def mesh (M : Transport.Mesh) := e.fold f ((M.points.erase 0).sort (· ≤ ·))

variable (T : Shifted L X) (A : γ → X)

def eval := Formula.eval T A e.tree e.score

@[simp] theorem eval_leaf (t : γ) (r : ℝ) : (leaf t r).eval T A = T.sh r (A t) := rfl

@[simp] theorem eval_join : (e.join f).eval T A = e.eval T A ⊔ f.eval T A := rfl
@[simp] theorem eval_meet : (e.meet f).eval T A = e.eval T A ⊓ f.eval T A := rfl

@[simp] theorem eval_shift (r : ℝ) : (e.shift r).eval T A = T.sh r (e.eval T A) :=
  Formula.eval_shift T A e.tree e.score r

theorem eval_threshold (r : ℝ) :
    (e.threshold f r).eval T A = e.eval T A ⊔ T.sh (-r) (f.eval T A) := by
  rw [threshold,eval_join,eval_shift]

theorem call_eq (r : ℝ) :
    T.call (e.eval T A) (f.eval T A) r =
      T.v ((e.threshold f r).eval T A) - T.v (e.eval T A) := by
  rw [eval_threshold,T.call_neg]
  rfl

private theorem fold_le (rs : List ℝ) (u : X) :
    (e.fold f rs).eval T A ≤ u ↔ e.eval T A ⊓ f.eval T A ≤ u ∧
      ∀ r ∈ rs, T.sh r (e.eval T A) ⊓ T.sh (-r) (f.eval T A) ≤ u := by
  induction rs with
  | nil => simp [fold]
  | cons r rs ih => simp [fold,ih,and_left_comm]

theorem eval_mesh (M : Transport.Mesh) :
    (e.mesh f M).eval T A = T.mesh (e.eval T A) (f.eval T A) M := by
  apply eq_of_forall_ge_iff
  intro u
  rw [mesh,fold_le,Shifted.mesh,Finset.sup'_le_iff]
  simp only [Finset.mem_sort,Finset.mem_erase]
  constructor
  · rintro ⟨h,h'⟩ r hr
    by_cases he : r = 0
    · simpa [he,T.zero] using h
    exact h' r ⟨he,hr⟩
  intro h
  exact ⟨by simpa [T.zero] using h 0 M.zero_mem,fun r hr => h r hr.2⟩

end Expr
end
end ZilberPink.Spectrum.Presentation

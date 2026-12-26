import ZilberPink.Spectrum.Presentations.Formula
import ZilberPink.Spectrum.Presentations.System

/-!
# Expanding a formula in a common output space

Each occurrence receives its own real score. The same rational system
acts on every output coordinate, with an exponential weight on each
column. See §B2 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Formula
open Matrix
noncomputable section
variable {γ : Type}

def slots : Formula γ → ℕ → Type
  | .leaf _, _ => Empty
  | .join a b, d => a.slots d ⊕ b.slots d
  | .meet a b, d => (a.slots d ⊕ b.slots d) ⊕ Fin d

instance finiteSlots (a : Formula γ) (d : ℕ) : Fintype (a.slots d) := by
  induction a <;> simp only [slots] <;> infer_instance

private def appendIndex {A B I J X : Type} (u : A ≃ I × X) (v : B ≃ J × X) :
    A ⊕ B ≃ (I ⊕ J) × X := (u.sumCongr v).trans (Equiv.sumProdDistrib I J X).symm

def eqIndex : (a : Formula γ) → (d : ℕ) → a.slots d ≃ a.I × Fin d
  | .leaf _, d => Equiv.equivOfIsEmpty Empty (Empty × Fin d)
  | .join a b, d => appendIndex (a.eqIndex d) (b.eqIndex d)
  | .meet a b, d => appendIndex (appendIndex (a.eqIndex d) (b.eqIndex d)) (Equiv.punitProd _).symm

def rowIndex (a : Formula γ) (d : ℕ) : a.slots d ⊕ Fin d ≃ (a.I ⊕ Unit) × Fin d :=
  appendIndex (a.eqIndex d) (Equiv.punitProd _).symm

def first (t : γ) : Sigma (leaf t).μ := ⟨t,⟨rfl⟩⟩

theorem eq_first (t : γ) (x : Sigma (leaf t).μ) : x = first t := by
  rcases x with ⟨s,⟨h⟩⟩
  subst s
  rfl

def leftScore {a b : Formula γ} (s : (Σ t, a.μ t ⊕ b.μ t) → ℝ) (x : Sigma a.μ) : ℝ :=
  s ⟨x.1,.inl x.2⟩

def rightScore {a b : Formula γ} (s : (Σ t, a.μ t ⊕ b.μ t) → ℝ) (x : Sigma b.μ) : ℝ :=
  s ⟨x.1,.inr x.2⟩

variable [Fintype γ]

private abbrev Rows (a : Formula γ) (d : ℕ) :=
  {A : Matrix (a.slots d ⊕ Fin d) (Register (fun _ => Fin d) a.μ) ℂ // Full A}

def atom (t : γ) (d : ℕ) (u : ℝ) : System (fun _ : γ => Fin d) (Fin d) where
  μ := (leaf t).μ
  I := Empty
  rows i x := if Sum.elim Empty.elim id i = x.2 then (Real.exp u : ℂ) else 0
  full := by
    classical
    apply (full_iff_surjective _).mpr
    intro v
    refine ⟨fun x => v (.inr x.2) / Real.exp u,funext fun i => ?_⟩
    rcases i with i|i
    · exact Empty.elim i
    rw [mulVec,dotProduct,Fintype.sum_sigma,Fintype.sum_eq_single (first t)]
    · simp [ite_mul,mul_div_cancel₀]
    exact fun j hj => (hj (eq_first t j)).elim

private def package {a : Formula γ} {d : ℕ} (A : Rows a d) :
    System (fun _ : γ => Fin d) (Fin d) where
  μ := a.μ
  I := a.slots d
  rows := A.1
  full := A.2

private def build : (a : Formula γ) → (d : ℕ) → (Sigma a.μ → ℝ) → ℝ → Rows a d
  | .leaf t,d,s,τ =>
    let A := atom t d (s (first t)/τ)
    ⟨A.rows,A.full⟩
  | .join a b,d,s,τ =>
    let A := package (build a d (leftScore s) τ)
    let B := package (build b d (rightScore s) τ)
    ⟨(A.join B).rows,(A.join B).full⟩
  | .meet a b,d,s,τ =>
    let A := package (build a d (leftScore s) τ)
    let B := package (build b d (rightScore s) τ)
    ⟨(A.meet B).rows,(A.meet B).full⟩

def system (a : Formula γ) (d : ℕ) (s : Sigma a.μ → ℝ) (τ : ℝ) :
    System (fun _ : γ => Fin d) (Fin d) :=
  package (build a d s τ)

theorem system_leaf (t : γ) (d : ℕ) (s : Sigma (leaf t).μ → ℝ) (τ : ℝ) :
    (leaf t).system d s τ = atom t d (s (first t)/τ) := rfl

theorem system_join (a b : Formula γ) (d : ℕ) (s : Sigma (join a b).μ → ℝ) (τ : ℝ) :
    (join a b).system d s τ = (a.system d (leftScore s) τ).join (b.system d (rightScore s) τ) := rfl

theorem system_meet (a b : Formula γ) (d : ℕ) (s : Sigma (meet a b).μ → ℝ) (τ : ℝ) :
    (meet a b).system d s τ = (a.system d (leftScore s) τ).meet (b.system d (rightScore s) τ) := rfl

private def entry {d : ℕ} (v w : Fin d) (q : ℚ) (u : ℝ) : ℂ :=
  if v = w then (q : ℂ) * Real.exp u else 0

private theorem entry_zero {d : ℕ} (v w : Fin d) (u : ℝ) : 0 = entry v w 0 u := by
  simp [entry]

private theorem entry_left {d : ℕ} {v w : Fin d} {q : ℚ} {u : ℝ} {x : ℂ}
    (c : ℂ) (z : ℚ) (hc : c = z) (h : x = entry v w q u) :
    c*x + 0 = entry v w (z*q + 0) u := by
  simp [hc,h,entry,mul_ite,mul_assoc]

private theorem entry_right {d : ℕ} {v w : Fin d} {q : ℚ} {u : ℝ} {x : ℂ}
    (c : ℂ) (z : ℚ) (h : x = entry v w q u) :
    c*0 + x = entry v w (z*0 + q) u := by simpa using h

theorem rows_apply (a : Formula γ) (d : ℕ) (s : Sigma a.μ → ℝ) (τ : ℝ)
    (i : a.slots d ⊕ Fin d) (x : Register (fun _ => Fin d) a.μ) :
    (a.system d s τ).rows i x =
      if (a.rowIndex d i).2 = x.2 then
        (a.scalar (a.rowIndex d i).1 x.1 : ℂ) * Real.exp (s x.1 / τ) else 0 := by
  change _ = entry _ _ _ _
  induction a with
  | leaf t =>
    rcases i with i | v
    · exact Empty.elim i
    change (if v = x.2 then (Real.exp (s (first t) / τ) : ℂ) else 0) =
      entry v x.2 1 (s x.1 / τ)
    rw [eq_first t x.1]
    simp [entry]
  | join a b ha hb =>
    rcases i with ((i | j) | v) <;> rcases x with ⟨⟨t,k|l⟩,w⟩
    · exact ha (leftScore s) (.inl i) ⟨⟨t,k⟩,w⟩
    · exact entry_zero _ _ _
    · exact entry_zero _ _ _
    · exact hb (rightScore s) (.inl j) ⟨⟨t,l⟩,w⟩
    · exact entry_left 1 1 (by simp) (ha (leftScore s) (.inr v) ⟨⟨t,k⟩,w⟩)
    · exact entry_right 1 1 (hb (rightScore s) (.inr v) ⟨⟨t,l⟩,w⟩)
  | meet a b ha hb =>
    rcases i with (((i | j) | v) | v) <;> rcases x with ⟨⟨t,k|l⟩,w⟩
    · exact ha (leftScore s) (.inl i) ⟨⟨t,k⟩,w⟩
    · exact entry_zero _ _ _
    · exact entry_zero _ _ _
    · exact hb (rightScore s) (.inl j) ⟨⟨t,l⟩,w⟩
    · exact entry_left (-1) (-1) (by simp) (ha (leftScore s) (.inr v) ⟨⟨t,k⟩,w⟩)
    · exact entry_right (-1) (-1) (hb (rightScore s) (.inr v) ⟨⟨t,l⟩,w⟩)
    · exact ha (leftScore s) (.inr v) ⟨⟨t,k⟩,w⟩
    · exact entry_zero _ _ _

theorem equations_apply (a : Formula γ) (d : ℕ) (s : Sigma a.μ → ℝ) (τ : ℝ)
    (i : a.slots d) (x : Register (fun _ => Fin d) a.μ) :
    Presentation.equations (a.system d s τ).rows i x =
      if (a.eqIndex d i).2 = x.2 then
        (a.equations (a.eqIndex d i).1 x.1 : ℂ) * Real.exp (s x.1 / τ) else 0 :=
  a.rows_apply d s τ (.inl i) x

end
end ZilberPink.Spectrum.Presentation.Formula

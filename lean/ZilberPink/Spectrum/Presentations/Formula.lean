import ZilberPink.Spectrum.Presentations.Rows

/-!
# Scalar rational presentations

A formula has one variable for each occurrence of a generator, grouped
by generator name. A join adds the two outputs. A meet sets the right
output minus the left to zero and retains the left output. The joint
rows are onto even before enlarging the output space or adding scores.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix
noncomputable section

inductive Formula (γ : Type)
  | leaf (t : γ)
  | join (a b : Formula γ)
  | meet (a b : Formula γ)

namespace Formula
variable {γ : Type}

def μ : Formula γ → γ → Type
  | .leaf t, s => PLift (s = t)
  | .join a b, s => a.μ s ⊕ b.μ s
  | .meet a b, s => a.μ s ⊕ b.μ s

def I : Formula γ → Type
  | .leaf _ => Empty
  | .join a b => a.I ⊕ b.I
  | .meet a b => (a.I ⊕ b.I) ⊕ Unit

instance finiteμ (a : Formula γ) (s : γ) : Fintype (a.μ s) := by
  classical
  induction a <;> simp only [μ] <;> infer_instance

instance finiteI (a : Formula γ) : Fintype a.I := by
  induction a <;> simp only [I] <;> infer_instance

/-- The parameter multiplies the left output in the combined row. -/
def blend (a b : Formula γ) (z : ℚ)
    (A : Matrix (a.I ⊕ Unit) (Sigma a.μ) ℚ) (B : Matrix (b.I ⊕ Unit) (Sigma b.μ) ℚ) :
    Matrix (Target a.I b.I Unit) (Σ s, a.μ s ⊕ b.μ s) ℚ :=
  let T := (fromBlocks A 0 0 B).submatrix id (Equiv.sigmaSumDistrib a.μ b.μ)
  fun i x => match i with
    | .inl (.inr v) => z*T (.inl (.inr v)) x + T (.inr (.inr v)) x
    | i => T (shuffle i) x

def scalar : (a : Formula γ) → Matrix (a.I ⊕ Unit) (Sigma a.μ) ℚ
  | .leaf _ => fun _ _ => 1
  | .join a b => (blend a b 1 a.scalar b.scalar).submatrix Sum.inl id
  | .meet a b => blend a b (-1) a.scalar b.scalar

def equations (a : Formula γ) : Matrix a.I (Sigma a.μ) ℚ := a.scalar.submatrix Sum.inl id

variable [Fintype γ]

private theorem blend_surjective (a b : Formula γ) (z : ℚ)
    (ha : Function.Surjective a.scalar.mulVec) (hb : Function.Surjective b.scalar.mulVec) :
    Function.Surjective (blend a b z a.scalar b.scalar).mulVec := by
  intro u
  let U := Sum.elim (fun i => u (.inl (.inl (.inl i)))) (fun v => u (.inr v))
  let V := Sum.elim (fun i => u (.inl (.inl (.inr i)))) (fun v => u (.inl (.inr v)) - z*u (.inr v))
  obtain ⟨x,hx⟩ := ha U
  obtain ⟨y,hy⟩ := hb V
  let e := Equiv.sigmaSumDistrib a.μ b.μ
  let w := Sum.elim x y ∘ e
  let T := (fromBlocks a.scalar 0 0 b.scalar).submatrix id e
  have hw : w ∘ e.symm = Sum.elim x y := by ext i; simp [w]
  have h : T.mulVec w = Sum.elim U V := by
    unfold T
    rw [submatrix_mulVec_equiv,hw,Function.comp_id,fromBlocks_mulVec,
      zero_mulVec,zero_mulVec,add_zero,zero_add]
    exact congrArg₂ Sum.elim hx hy
  refine ⟨w,funext fun i => ?_⟩
  rcases i with (((i|j)|v)|v)
  · exact congrFun h (.inl (.inl i))
  · exact congrFun h (.inr (.inl j))
  · change ∑ k, (z*T (.inl (.inr v)) k + T (.inr (.inr v)) k)*w k = _
    simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    change z*T.mulVec w (.inl (.inr v)) + T.mulVec w (.inr (.inr v)) = _
    rw [h]
    simp [U,V]
  · exact congrFun h (.inl (.inr v))

private theorem left_surjective {I J X : Type} [Fintype X] {M : Matrix (I ⊕ J) X ℚ}
    (h : Function.Surjective M.mulVec) :
    Function.Surjective (M.submatrix Sum.inl id).mulVec := by
  intro u
  obtain ⟨x,hx⟩ := h (Sum.elim u 0)
  exact ⟨x,funext fun i => congrFun hx (.inl i)⟩

theorem surjective (a : Formula γ) : Function.Surjective a.scalar.mulVec := by
  classical
  induction a with
  | leaf t =>
    intro u
    let k : Sigma (leaf t).μ := ⟨t,⟨rfl⟩⟩
    refine ⟨fun i => if i = k then u (.inr ()) else 0,funext fun i => ?_⟩
    rcases i with i|⟨⟩
    · exact Empty.elim i
    simp [Matrix.mulVec,dotProduct,scalar]
  | join a b ha hb => exact left_surjective (blend_surjective a b 1 ha hb)
  | meet a b ha hb => exact blend_surjective a b (-1) ha hb

theorem equations_surjective (a : Formula γ) : Function.Surjective a.equations.mulVec :=
  left_surjective a.surjective

private theorem rank_of_onto {I X : Type} [Fintype I] [Fintype X] {A : Matrix I X ℚ}
    (h : Function.Surjective A.mulVec) : A.rank = Fintype.card I := by
  change Function.Surjective A.mulVecLin at h
  rwa [← LinearMap.range_eq_top,Submodule.eq_top_iff_finrank_eq,Module.finrank_pi] at h

theorem scalar_rank (a : Formula γ) : a.scalar.rank = Fintype.card (a.I ⊕ Unit) :=
  rank_of_onto a.surjective

theorem equations_rank (a : Formula γ) : a.equations.rank = Fintype.card a.I :=
  rank_of_onto a.equations_surjective

end Formula
end
end ZilberPink.Spectrum.Presentation

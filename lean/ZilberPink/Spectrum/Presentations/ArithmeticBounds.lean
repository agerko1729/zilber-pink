import ZilberPink.Spectrum.Presentations.Queries

/-!
# Arithmetic data for a common list of operands

Choose the field and the local offsets once for an entire alphabet,
before the size of the register, the code, the final marks, and the
numbering. A permutation applied to both mode blocks has determinant
one. Row and column marks may differ. See Appendix A.2 of the
manuscript and §H9 of OpenAI, *Adelic comparison for tensors and
Hodge filtrations*.
-/

namespace ZilberPink.CauchyGate.WireProgram.Cloud
open Trace Entropy RiemannCover ArithmeticFrame FrameTaylor NumberField Matrix Precision.LineApprox
noncomputable section

section
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (d : ℕ) (e : Block I d ≃ J) (g h : Equiv.Perm I)

/-- The marks act after doubling. The column permutation acts inversely
as a change of the input. -/
def numbered (V : Matrix (Block I d) (Block I d) R) : Matrix J J R :=
  reindex e e (V.submatrix (bothRows d g) (bothRows d h))

theorem numbered_inv [Field R] (V : Matrix (Block I d) (Block I d) R) :
    (numbered d e g h V)⁻¹ = numbered d e h g V⁻¹ := by
  rw [numbered,inv_reindex,inv_submatrix_equiv]
  rfl

omit [Fintype J] [DecidableEq J] in
/-- The opposite block inverts the program without reversing either mark. -/
theorem numbered_ideal (u : Equiv.Perm I) :
    numbered d e g h (ideal d u) =
      reindex e e (fromBlocks (register I d (g*u*h⁻¹)) 0 0 (register I d (g*u⁻¹*h⁻¹))) := by
  have he (w : Equiv.Perm I) : register I d (g*w*h⁻¹) =
      (register I d w).submatrix (modes I d g⁻¹) (modes I d h⁻¹) := by
    have ha : register I d (g*w) = (register I d w).submatrix (modes I d g⁻¹) id := by
      rw [map_mul,map_inv]
      exact PEquiv.toMatrix_toPEquiv_mul _ _
    rw [map_mul,ha]
    exact PEquiv.mul_toMatrix_toPEquiv _ _
  rw [numbered,he,he]
  apply congrArg
  ext (i|i) (j|j) <;> rfl

variable {L : FieldOfConstants} [NumberField L] {S : Finset L} {b : FinitePlace L → ℝ}
    {E C H : ℝ} {Q k l : ℕ} (V : Matrix (Block I d) (Block I d) L)

theorem numbered_price (hp : PlaceBounds S b E C H Q k d l V) (hv : V.det = 1) :
    PlaceBounds S b E C H Q k d l (numbered d e g h V) ∧ (numbered d e g h V).det = 1 := by
  obtain ⟨hp',hv'⟩ := directed_price d g V hp hv
  refine ⟨(hp'.relabel (Equiv.refl _) (bothRows d h)).reindex e,?_⟩
  rw [numbered,det_reindex_self]
  change ((directed d g V).submatrix id (bothRows d h)).det = 1
  rw [det_permute',bothRows,Equiv.Perm.sign_sumCongr,Int.units_mul_self,hv']
  simp

end

section
variable {F : Type} {P : Finset ℂ} {n : ℕ} {M : Model P n} [PathConnectedSpace M.Ω]
    {G : Type} [Group G] {D : Deck M G} {a : M.IsArithmetic}
    {A : Frame D a} {x : M.Ω} {v : F → List M.Ω} {δ : ℝ} {m b₀ Q : ℕ}
    {K : FieldOfConstants} [NumberField K] {p q : Finset K}

/-- All choices of code, marks and column numbering share the field,
offsets and approximation rate. The ideal matrix is permuted in exactly
the same way as the arithmetic matrix. -/
theorem program_bounds (H : Program.Estimates A x v δ m b₀ p q Q) :
    ∃ (L : FieldOfConstants) (_ : NumberField L) (hKL : K ≤ L)
      (b : FinitePlace L → ℝ) (E C Z : ℝ),
      (∀ w, 1 ≤ b w) ∧ Function.HasFiniteMulSupport b ∧ 0 ≤ E ∧ 0 ≤ C ∧ 1 ≤ Z ∧
      let f := (IntermediateField.inclusion hKL).toRingHom
      let S := factors (p.image f) (q.image f)
      ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (s : List (Instruction F I)) (d : ℕ) (J : Type) [Fintype J] [DecidableEq J]
        (e : Block I d ≃ J) (g h : Equiv.Perm I),
        let k := s.length * (b₀ + 1)
        let U := Program.matrix A x v ρ s m d
        ∃ V : Matrix J J L,
          V.map (algebraMap L ℂ) = numbered d e g h U ∧
          (V⁻¹).map (algebraMap L ℂ) = numbered d e h g U⁻¹ ∧ V.det = 1 ∧
          PlaceBounds S b E C (coordinateCost p q) Q k d (m*d) V ∧
          ∀ R : Reading M x v δ m,
            let τ := R.σ.toRingHom.comp (algebraMap L ℂ)
            let u := Program.eval (fun j => ρ (R.label D j)) s
            Approx ((1/2:ℝ)^d) (1+cost (Z^k)) (numbered d e g h (ideal d u)) (V.map τ) ∧
              Approx ((1/2:ℝ)^d) (1+cost (Z^k)) (numbered d e h g (ideal d u⁻¹)) ((V⁻¹).map τ) := by
  obtain ⟨L,hL,hKL,b,E,C,Z,hb,hf,hE,hC,hZ,hV⟩ := H
  haveI := hL
  refine ⟨L,hL,hKL,b,E,C,Z,hb,hf,hE,hC,hZ,?_⟩
  intro f S I _ _ ρ s d J _ _ e g h k U
  obtain ⟨V,h₁,h₂,hdet,hp,ha⟩ := hV I ρ s d
  obtain ⟨hb',hd'⟩ := numbered_price d e g h V hp hdet
  refine ⟨numbered d e g h V,congrArg (numbered d e g h) h₁,?_,hd',hb',fun R => ?_⟩
  · rw [numbered_inv]
    exact congrArg (numbered d e h g) h₂
  rw [numbered_inv]
  exact ⟨((ha R).1.relabel (bothRows d g) (bothRows d h)).reindex e,
    ((ha R).2.relabel (bothRows d h) (bothRows d g)).reindex e⟩

end

/-- A uniform bound on expanded instruction counts. -/
def lengthLimit (N : ℕ) := (1+3*N)*(N+1)

theorem pointed_length_le {W F H D T Γ : Type} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype T] (B : Markings W F H D T Γ)
    (t s n : ℕ) (X : Type) {N b₀ : ℕ} (hT : Fintype.card T ≤ N) (hb : b₀ ≤ N) :
    (pad X (pointedCode B t s n)).length * (b₀+1) ≤ lengthLimit N := by
  rw [length_pad,pointedCode_length,lengthLimit]
  gcongr

def slopeLimit (N : ℕ) : ℝ :=
  24*lengthLimit N*(1+(N:ℝ))*(8+(N:ℝ)^2 + 2*(N:ℝ)^2*(1+2*N))

section
variable {K L : FieldOfConstants} [NumberField K] [NumberField L]
    (p q : Finset K) (f : K →+* L) {N k m r l : ℕ} {Z : ℝ}

/-- Take Z = 1 + the base height + the level parameter.
Only the catalogue size, path bounds, rank and coordinate heights
are charged to the slope. It is independent of the replica count. -/
theorem slope_uniform (hz : 1 ≤ Z) (hp : p.card ≤ N) (hq : q.card ≤ N)
    (hP : ∀ x ∈ p, absoluteHeight x ≤ N*Z) (hQ : ∀ x ∈ q, absoluteHeight x ≤ N*Z)
    (hr : r ≤ N) (hl : 0 < l) (hl' : (l:ℝ) ≤ N*Z) (hk : k ≤ lengthLimit N) (hm : m ≤ N) :
    slope (factors (p.image f) (q.image f)) (JetBound.levelCost r l) k m ≤ slopeLimit N * Z := by
  have h₀ : 0 ≤ Z := zero_le_one.trans hz
  have h₂ : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₈ : Real.log 8 ≤ 8*Z := by
    linarith only [hz,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have ha : coordinateCost p q ≤ (8+(N:ℝ)^2 + (N:ℝ)^2*(1+2*N))*Z := by
    calc
      _ ≤ _ := coordinateCost_le p q hP hQ
      _ ≤ 8*Z + N*(N*Z) + (N:ℝ)*N*(Z+2*(N*Z)) := by
        have := h₂.trans hz
        gcongr
      _ = _ := by ring
  have hb : Real.log (JetBound.levelCost r l : ℝ) ≤ (N:ℝ)^2*(1+2*N)*Z := by
    calc
      _ ≤ _ := log_levelCost r l hl
      _ ≤ (N:ℝ)^2*(2*(N*Z)+Z)*1 := by gcongr
      _ = _ := by ring
  rw [slope_coordinates]
  calc
    _ ≤ 24*k*(1+(m:ℝ))*((8+(N:ℝ)^2 + 2*(N:ℝ)^2*(1+2*N))*Z) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [ha,hb]
    _ ≤ 24*lengthLimit N*(1+(N:ℝ))*((8+(N:ℝ)^2 + 2*(N:ℝ)^2*(1+2*N))*Z) := by gcongr
    _ = _ := by simp only [slopeLimit,mul_assoc]

open Spectrum Thermal
variable [Scaling L] {i j d n : ℕ} (a : Matrix (Fin i) (Fin j) ℚ) (u : Fin i ↪ Fin j)
    (V : Fin j → Matrix (Fin n) (Fin n) L) {b : FinitePlace L → ℝ} {E C : ℝ}
    {step : Fin j → ℕ}
local notation "S" => factors (p.image f) (q.image f)
local notation "Q" => JetBound.levelCost r l

/-- The normalized matrix budget consists of a fixed offset for this
scalar minor and a uniform linear term in the number of modes. -/
theorem budget_uniform
    (h : ∀ j, PlaceBounds S b E C (coordinateCost p q) Q (step j) d (m*d) (V j))
    (hlen : ∀ j, step j ≤ k) (hE : 0 ≤ E) (hb : ∀ v, 1 ≤ b v) (hs : Function.HasFiniteMulSupport b)
    (hz : 1 ≤ Z) (hp : p.card ≤ N) (hq : q.card ≤ N)
    (hP : ∀ x ∈ p, absoluteHeight x ≤ N*Z) (hQ : ∀ x ∈ q, absoluteHeight x ≤ N*Z)
    (hr : r ≤ N) (hl : 0 < l) (hl' : (l:ℝ) ≤ N*Z) (hk : k ≤ lengthLimit N) (hm : m ≤ N) :
    (Rows.budget a u V h hlen (JetBound.levelCost_pos r l) hE hb hs).total ≤
      Rows.meanOffset a u k E b + slopeLimit N * Z * d := by
  rw [Rows.budget_total]
  calc
    _ = Rows.meanOffset a u k E b + slope S Q k m * d := by rw [slope,Nat.cast_mul]; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (slope_uniform p q f hz hp hq hP hQ hr hl hl' hk hm) (Nat.cast_nonneg d))

end

end
end ZilberPink.CauchyGate.WireProgram.Cloud

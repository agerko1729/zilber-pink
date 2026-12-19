import ZilberPink.TSOperators
import ZilberPink.TSTate

/-!
# Tensor operations on individual slots

At each point take finite sums and tensor products of the
individual slots, their duals and trivial representations.
One may interleave these operations with rational
subquotients. No global choices of subquotient maps are
needed for the optimality comparison.
-/

namespace ZilberPink.Coordinates.PureSlot

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : List (PureSlot M)} {S : PureSlot M} {x : X}

theorem represents_of_mem (h : S ∈ L) : Represents L S := by
  intro x
  induction L with
  | nil => simp at h
  | cons T L ih =>
    rcases List.mem_cons.mp h with rfl | hS
    · exact (S.single x).represents_left (frame x L)
    · exact ((T.single x).represents_right (frame x L)).trans (ih hS)

/-- Closure under concrete finite operations on torus
matrices at a point. Only nonzero parameters matter. -/
inductive GeneratedTorus (L : List (PureSlot M)) (x : X) : {r : ℕ} → (ℂ → Mat r) → Prop
  | slot {S : PureSlot M} (h : S ∈ L) : GeneratedTorus L x (S.single x).torus
  | joint : GeneratedTorus L x (frame x L).torus
  | trivial (r : ℕ) : GeneratedTorus L x (fun _ => (1 : Mat r))
  | dual {r : ℕ} {A : ℂ → Mat r} (h : GeneratedTorus L x A) :
      GeneratedTorus L x (fun z => (A z)⁻¹.transpose)
  | plus {r s : ℕ} {A : ℂ → Mat r} {B : ℂ → Mat s}
      (h : GeneratedTorus L x A) (k : GeneratedTorus L x B) :
      GeneratedTorus L x (fun z => HodgeSum.block (A z) (B z))
  | tensor {r s : ℕ} {A : ℂ → Mat r} {B : ℂ → Mat s}
      (h : GeneratedTorus L x A) (k : GeneratedTorus L x B) :
      GeneratedTorus L x (fun z => tensorMatrix (A z) (B z))
  | subquotient {r s : ℕ} {A : ℂ → Mat r} {B : ℂ → Mat s}
      (h : GeneratedTorus L x A) (P : RationalSubquotient r s)
      (he : ∀ z ≠ 0, P.Intertwines (A z) (B z)) : GeneratedTorus L x B

theorem GeneratedTorus.represents {r : ℕ} {A : ℂ → Mat r} (h : GeneratedTorus L x A) :
    (frame x L).RepresentsOperators A := by
  induction h with
  | slot h => exact represents_of_mem h x
  | joint => exact (frame x L).represents_self
  | trivial r => exact ⟨_, (TensorExpr.trivial r).regularHom (rational_torusHull (frame x L).torus_ne),
      fun _ _ => rfl⟩
  | dual _ ih => exact ih.dual
  | plus _ _ ih ik => exact ih.sum ik
  | tensor _ _ ih ik => exact ih.tensor ik
  | subquotient _ P he ih => exact ih.subquotient P he

theorem GeneratedTorus.expression {r s : ℕ} {A : ℂ → Mat r} (h : GeneratedTorus L x A)
    (T : TensorExpr r s) : GeneratedTorus L x (T.action ∘ A) := by
  induction T with
  | standard => exact h
  | dual => exact h.dual
  | trivial s => exact .trivial s
  | plus _ _ ih ik => exact ih.plus ik
  | tensor _ _ ih ik => exact ih.tensor ik

/-- Include the constant line of type (1,1), so both signs
of Tate twist are available. -/
def TensorGenerated (L : List (PureSlot M)) (S : PureSlot M) : Prop :=
  ∀ x, GeneratedTorus (tate M :: L) x (S.single x).torus

theorem TensorSubquotient.generated (h : TensorSubquotient (tate M :: L) S) : TensorGenerated L S := by
  intro x
  obtain ⟨s, T, P, hp⟩ := h x
  exact (GeneratedTorus.joint.expression T).subquotient P hp

theorem TensorGenerated.represents (h : TensorGenerated L S) : Represents (tate M :: L) S :=
  fun x => (h x).represents

variable [IrreducibleSpace X]

theorem TensorGenerated.adjoin (h : TensorGenerated L S) (Z : Subvariety X) :
    a (S :: L) Z = a L Z := by
  refine le_antisymm ?_ (le_cons L S Z)
  have hl : (S :: L).Sublist (S :: tate M :: L) :=
    ((List.Sublist.refl L).cons _).cons_cons S
  have he := (WeightedVariation.quotient_of_sublist (hl.map End)).orbit_le Z
  change (endSum (S :: L)).V.data.a Z ≤ (endSum (S :: tate M :: L)).V.data.a Z at he
  rwa [← a_eq_endSum, ← a_eq_endSum, h.represents.adjoin, adjoin_tate] at he

theorem TensorGenerated.increment (h : TensorGenerated L S) (hs : M.Smooth) {Z Y : Subvariety X} (hle : Z ≤ Y) :
    a L Z - S.V.data.a Z ≤ a L Y - S.V.data.a Y := by
  simpa only [adjoin_tate] using h.represents.increment hs hle

theorem TensorGenerated.optima_subset (h : TensorGenerated L S) (hs : M.Smooth) (A : Set (Subvariety X)) :
    optima S.V.data.e A ⊆ optima (endSum L).V.data.e A := by
  rw [← endSum_tate_defect L]
  exact h.represents.optima_subset hs A

theorem TensorGenerated.finiteOptima (h : TensorGenerated L S) (hs : M.Smooth)
    (hf : (endSum L).V.FiniteOptima) : S.V.FiniteOptima :=
  fun A hA => (hf A hA).subset (h.optima_subset hs (inside A))

end ZilberPink.Coordinates.PureSlot

import ZilberPink.TSJointRank

/-!
# Operations on represented Hodge tori

These rules are pointwise. The intermediate operator
families need no common weight or polarization.
-/

namespace ZilberPink.Coordinates.JointFrame

open HodgeSum Set

variable {r s t u v : ℕ} {J : JointFrame r u} {K : JointFrame s v}
    {A : ℂ → Mat s} {B : ℂ → Mat t}

/-- Representation of a family of operators on an additional
space, even if its splitting is not specified. -/
def RepresentsOperators (J : JointFrame r u) (A : ℂ → Mat s) : Prop :=
  ∃ φ : Mat r → Mat s, RegularHom (torusHull J.torus) φ ∧ ∀ z ≠ 0, φ (J.torus z) = A z

namespace RepresentsOperators

theorem sum (h : J.RepresentsOperators A) (k : J.RepresentsOperators B) :
    J.RepresentsOperators (fun z => block (A z) (B z)) := by
  obtain ⟨φ, h, ht⟩ := h
  obtain ⟨ψ, k, kt⟩ := k
  exact ⟨_, h.sumMatrix k, fun z hz => congrArg₂ block (ht z hz) (kt z hz)⟩

theorem tensor (h : J.RepresentsOperators A) (k : J.RepresentsOperators B) :
    J.RepresentsOperators (fun z => tensorMatrix (A z) (B z)) := by
  obtain ⟨φ, h, ht⟩ := h
  obtain ⟨ψ, k, kt⟩ := k
  exact ⟨_, h.tensorMatrix k, fun z hz => congrArg₂ tensorMatrix (ht z hz) (kt z hz)⟩

theorem compose (h : J.RepresentsOperators A) {ψ : Mat s → Mat t} (k : RegularHom (torusHull A) ψ)
    (he : ∀ z ≠ 0, ψ (A z) = B z) : J.RepresentsOperators B := by
  obtain ⟨φ, h, ht⟩ := h
  have hm : MapsTo φ (torusHull J.torus) (torusHull A) := by
    intro X hx
    rw [← h.frameClosure_image_torusHull J.torus_ne ht]
    exact ⟨h.det_ne (rational_torusHull J.torus_ne) hx, MatrixWords.subset_affine _ ⟨X, hx, rfl⟩⟩
  obtain ⟨F, hf⟩ := RegularHom.exists_composite h.regular k.regular
  obtain ⟨hr, hh⟩ := hf (rational_torusHull J.torus_ne) h k hm
  refine ⟨F, hr, fun z hz => ?_⟩
  rw [hh (mem_torusHull _ hz), Function.comp_apply, ht z hz, he z hz]

theorem dual (h : J.RepresentsOperators A) :
    J.RepresentsOperators (fun z => (A z)⁻¹.transpose) := by
  have hd : ∀ z ≠ 0, (A z).det ≠ 0 := by
    obtain ⟨φ, hr, ht⟩ := h
    intro z hz
    rw [← ht z hz]
    exact hr.det_ne (rational_torusHull J.torus_ne) (mem_torusHull _ hz)
  exact h.compose (RegularHom.inverseTranspose (rational_torusHull hd)) (fun _ _ => rfl)

theorem subquotient (h : J.RepresentsOperators A) (P : RationalSubquotient s t)
    (he : ∀ z ≠ 0, P.Intertwines (A z) (B z)) : J.RepresentsOperators B := by
  obtain ⟨φ, hr, ht⟩ := h
  have hi : ∀ z ≠ 0, P.Intertwines (φ (J.torus z)) (B z) := fun z hz => by rw [ht z hz]; exact he z hz
  exact ⟨_, (P.regularHom J.torus_ne hr hi).1, fun z hz => P.induced_eq (hi z hz)⟩

end RepresentsOperators

theorem Represents.trans {e : ℕ} {L : JointFrame t e} (h : J.Represents K) (k : K.Represents L) :
    J.Represents L := by
  obtain ⟨φ, hr, ht⟩ := k
  exact RepresentsOperators.compose h hr ht

variable (J K)

theorem represents_quotient (P : MTQuotient r s)
    (hp : ∀ z ≠ 0, P.q * J.torus z = K.torus z * P.q) : J.Represents K := by
  have he : ∀ T ∈ torusHull J.torus, P.Respects T := by
    intro T hT
    refine (hT _ P.rational_respects fun z hz => ⟨J.torus_ne z hz, ?_⟩).2
    rw [MTQuotient.Respects, P.l_eq (hp z hz), hp z hz]
  exact ⟨_, P.regularHom_quotient ((TensorExpr.standard (r := r)).regularHom (rational_torusHull J.torus_ne)) he,
    fun z hz => P.l_eq (hp z hz)⟩

theorem represents_left : (J.plus K).Represents J :=
  (J.plus K).represents_quotient J (projLeft r s) (fun _ _ => project_left _ _)

theorem represents_right : (J.plus K).Represents K :=
  (J.plus K).represents_quotient K (projRight r s) (fun _ _ => project_right _ _)

end ZilberPink.Coordinates.JointFrame

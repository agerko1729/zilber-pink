import ZilberPink.ABFGroup

/-!
# Monomial generators in the quotient by the group equations
-/

namespace ZilberPink.Coordinates.Jets

open MvPolynomial Module
noncomputable section

def exponentSet (d l : ℕ) : Set (Fin d →₀ ℕ) := {e | e.sum (fun _ a => a) ≤ l}

instance (d l : ℕ) : Fintype (exponentSet d l) := by
  let B : Basis (exponentSet d l) ℂ (restrictTotalDegree (Fin d) ℂ l) :=
    basisRestrictSupport ℂ (exponentSet d l)
  letI := B.linearIndependent.finite
  exact Fintype.ofFinite _

variable {r : ℕ} (G : Set (Mat r)) (l : ℕ)

def monomialOn (v : exponentSet (r*r) l) : groupPolynomials G l :=
  ⟨evaluateOn G (monomial v.val 1),_,(monomial_mem_restrictSupport ℂ).mpr (.inl v.property),rfl⟩

theorem span_monomialOn : Submodule.span ℂ (Set.range (monomialOn G l)) = ⊤ := by
  let W := groupPolynomials G l
  have he : W.subtype '' Set.range (monomialOn G l) =
      evaluateOn G '' ((fun i => monomial i 1) '' exponentSet (r*r) l) := by
    ext v
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨_,⟨i.val,i.property,rfl⟩,rfl⟩
    rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨_,⟨⟨i,hi⟩,rfl⟩,rfl⟩
  have h : (Submodule.span ℂ (Set.range (monomialOn G l))).map W.subtype = W := by
    rw [Submodule.map_span,he,← Submodule.map_span,← restrictSupport_eq_span]
    rfl
  refine top_unique fun v _ => ?_
  have hv : v.val ∈ (Submodule.span ℂ (Set.range (monomialOn G l))).map W.subtype := by rw [h]; exact v.property
  obtain ⟨u,hu,he⟩ := hv
  exact Subtype.ext he ▸ hu

end
end ZilberPink.Coordinates.Jets

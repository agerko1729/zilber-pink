import ZilberPink.EulerSubsystem
import ZilberPink.LieDescentComparison

/-!
# The constant bracket in an adjoint differential presentation
-/

namespace ZilberPink.Fuchsian

open Set Filter Coordinates AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open EndHodge

variable {P : Finset ℂ} {r s : ℕ}

theorem constant_bracket (E : IntegralEmbedding (r*r) s) :
    EquivariantBracket (fun _ : Space P => E.br ℂ) := by
  intro σ x y _ u v
  change E.br ℂ (σ ∘ u) (σ ∘ v) = σ ∘ E.br ℂ u v
  rw [← E.adjoint_mulVec,← E.adjoint_mulVec]
  funext k
  change (∑ j, (∑ i, (E.structureMatrix (Segre.index k j) i : ℂ) * σ (u i)) * σ (v j)) =
    σ (∑ j, (∑ i, (E.structureMatrix (Segre.index k j) i : ℂ) * u i) * v j)
  simp only [map_sum,map_mul,map_intCast]

theorem compress_conjugation (E : IntegralEmbedding (r*r) s) (T : Mat r)
    (h : MapsTo (action T).mulVec E.space E.space) (v : Vec s) :
    E.asMatrix ℂ ((compress E (action T)).mulVec v) = T * E.asMatrix ℂ v * T⁻¹ := by
  change unpack (E.A.mulVec ((E.L * action T * E.A).mulVec v)) = _
  rw [Matrix.mulVec_mulVec,E.induce h,← Matrix.mulVec_mulVec,action,unpack_mulVec]
  rfl

theorem compress_preserves_bracket (E : IntegralEmbedding (r*r) s)
    (he : ∀ u v, E.asMatrix ℂ (E.br ℂ u v) = E.asMatrix ℂ u * E.asMatrix ℂ v - E.asMatrix ℂ v * E.asMatrix ℂ u)
    (T : Mat r) (hd : T.det ≠ 0) (h : MapsTo (action T).mulVec E.space E.space) (u v : Vec s) :
    (compress E (action T)).mulVec (E.br ℂ u v) =
      E.br ℂ ((compress E (action T)).mulVec u) ((compress E (action T)).mulVec v) := by
  apply (E.left_asMatrix ℂ).injective
  simp only [he,compress_conjugation E T h,mul_sub,sub_mul,mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]

namespace Realization

variable {V : Variation (model P) r} {A : ℂ → Mat r} {z : Space P} {hs : (model P).Smooth}
    (C : Realization V A) (D : V.MonodromySplit hs z)
    (h : (C.based hs z).endomorphisms.Preserves D.E)

def moving : Realization D.moving.variation (compress D.E ∘ ad ∘ A) :=
  (C.based hs z).endomorphisms.subsystem D.moving h

theorem moving_bracket : (C.moving D h).bracket (D.E.br ℂ) = fun _ => D.E.br ℂ := by
  let B := C.moving D h
  funext x y z'
  obtain ⟨u,rfl⟩ := B.surjective x y
  obtain ⟨v,rfl⟩ := B.surjective x z'
  rw [B.bracket_frame]
  exact compress_preserves_bracket D.E D.moving_br_matrix _ ((C.based hs z).det x) (h x) u v

theorem moving_filtration {x : Space P} (hf : ∀ p, C.filtration x p = step V.label 1 p) (p : ℤ) :
    (C.moving D h).filtration x p = D.E.A.mulVec ⁻¹' step (label V.label) 1 p := by
  have he (q : ℤ) : (C.based hs z).filtration x q = step (V.based hs z).label 1 q :=
    (C.based_filtration hs z x q).trans (hf q)
  rw [moving,subsystem_filtration,endomorphisms_standard _ he]
  rfl

end Realization
end
end ZilberPink.Fuchsian

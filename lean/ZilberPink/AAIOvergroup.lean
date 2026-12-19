import ZilberPink.AAIOrbit
import ZilberPink.AZCriterion
import ZilberPink.AAITraceOrbit

/-!
# The adjoint extension from a line trace orbit

An external group must realize the indicated geometric
completion and act compatibly on the two traces. The
theorem does not construct an arithmetic fundamental group.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.LineRestriction

open Set Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth}
    (D : M.LineRestriction) (x : D.curve.C.X) (B : V.MonodromySplit hs (D.curve.f x))
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {N : Subgroup Γ} [N.Normal]
    (e : N ≃* D.BaseGroup x)

noncomputable abbrev geometricRep := (D.baseRep x B.moving.variation).comp e.toMonoidHom

noncomputable def onBase (b : Γ) : MulAut (D.BaseGroup x) := e.symm.trans ((conj N b).trans e)

theorem adjointExtension (hc : Continuous e)
    (α : Γ → MulAut (D.LineGroup x)) (β : Γ → MulAut (D.CurveGroup x))
    (hl : ∀ b c, (D.lineRep x B.moving.variation (D.toLine x (β b c))).trace =
      (D.lineRep x B.moving.variation (α b (D.toLine x c))).trace)
    (hb : ∀ b c, (D.baseRep x B.moving.variation (D.toBase x (β b c))).trace =
      (D.baseRep x B.moving.variation (D.onBase x e b (D.toBase x c))).trace)
    (hf : (traceOrbit α (matrixTrace (D.lineRep x B.moving.variation))).Finite) :
    ∃ H : Subgroup Γ, N ≤ H ∧ H.FiniteIndex ∧ IsOpen (H : Set Γ) ∧
      ∃ A : B.AdjointExtension (insideRep (D.geometricRep x B e) H),
        (∀ C : B.AdjointExtension (insideRep (D.geometricRep x B e) H), C = A) ∧
        (∀ v, Continuous (fun g => A.action g v)) ∧
        (∀ g, InClosure ℚ_[2] (range (D.geometricRep x B e)) (A.matrixAction g)) ∧
        ∃ L : Submodule ℤ_[2] (Fin B.s → ℚ_[2]), L.FG ∧ Submodule.span ℚ_[2] (L : Set (Fin B.s → ℚ_[2])) = ⊤ ∧
          ∀ g v, v ∈ L → A.action g v ∈ L := by
  let W := B.moving.variation
  let σ := D.geometricRep x B e
  obtain ⟨R,hR⟩ := W.exists_integral_monodromy_matrices (D.curve.f x)
  have he : range σ = closure (range fun j => (R j).map (Int.castRingHom ℚ_[2])) := by
    change range (W.dyadicPi _ ∘ e) = _
    rw [range_comp, e.surjective.range_eq, image_univ, Variation.dyadicPi, Trace.range_dyadic,
      W.integerPi_cast_range _ ℚ_[2] R hR]
  have hσ : Continuous σ := (Trace.dyadic_continuous _).comp hc
  apply (B.padic_orbit_iff_geometric R hR σ hσ (subset_closure.trans he.symm.subset) he.subset).mp
  have h₁ := D.finite_orbit x W α β (D.onBase x e) hl hb hf
  refine (h₁.image fun χ => χ ∘ e).subset ?_
  rintro _ ⟨b,rfl⟩
  refine ⟨_,mem_range_self b,funext fun z => ?_⟩
  change (D.baseRep x W (e (conj N b (e.symm (e z))))).trace = _
  rw [e.symm_apply_apply]
  rfl

end ZilberPink.Coordinates.ProjectiveModel.LineRestriction

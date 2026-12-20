import ZilberPink.GaugeRigidityLoops
import ZilberPink.GaugeRigidityLocal
import ZilberPink.RealParabolic

/-!
# The exact Lie-ideal obstruction to local rigidity

Conversely to the Betti comparison bound, exponentiating a
direction in the ideal gives a family of filtered horizontal
automorphism germs in any moving presentation.
-/

namespace ZilberPink

open Coordinates
noncomputable section

namespace Coordinates.Variation.MonodromySplit

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

theorem flatIdeal_eq_bot_of_betti
    (hr : ∀ T : Mat D.s, T.det ≠ 0 → D.E.PreservesBracket T → D.moving.variation.FlatFlagGerm z z T → T = 1) :
    D.flatIdeal = ⊥ := by
  let W := D.moving.variation
  have hle : W.algebraicMonodromy z ⊆ D.E.bracketGroup := by
    apply matrixClosure_le _ D.E.rational_bracketGroup
    rintro _ ⟨γ,rfl⟩
    exact ⟨(W.transportChange γ).det_left_ne_zero,D.transport_preserves_bracket γ⟩
  apply D.invisible_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  let A := D.E.adjointMap ℂ x
  have hA : W.FlatFlagGerm z z A := (D.mem_flatIdeal_iff _).mp hx
  have ht (t : ℝ) : expFlow A t = 1 := by
    have h := hle ((W.rational_algebraicMonodromy z).expFlow_mem (D.adjointMap_mem_monodromyLie x) t)
    refine hr _ h.1 h.2 ?_
    refine hA.mono fun y hy => ?_
    apply exp_mem_parabolic
    exact (parabolicSpace _ _).smul_mem (t:ℂ) hy
  have hz : A = 0 := by
    ext i j
    rw [← (expFlow_deriv A i j).deriv]
    simp only [ht,deriv_const,Matrix.zero_apply]
  exact D.adjointMap_injective ℂ (hz.trans (map_zero _).symm)

theorem flatIdeal_eq_bot_of_visible_factors
    (hf : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J →
      ∃ x : Vec D.s, D.movingLieEquiv ℂ x ∈ J ∧
        x ∉ piece D.moving.variation.label (D.moving.variation.H z z) 0) :
    D.flatIdeal = ⊥ := by
  rcases eq_bot_or_exists_atom_le D.flatIdeal with h | ⟨J,hJ,h⟩
  · exact h
  obtain ⟨x,hx,hn⟩ := hf J hJ
  exact (hn (D.flatIdeal_piece_zero (h hx))).elim

theorem flatIdeal_eq_bot_of_rational_factors
    (hf : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J → ∀ (σ : ℂ ≃+* ℂ) x,
      D.movingLieEquiv ℂ x ∈ J → D.movingLieEquiv ℂ (σ ∘ x) ∈ J) :
    D.flatIdeal = ⊥ := by
  rcases eq_bot_or_exists_atom_le D.flatIdeal with h | ⟨J,hJ,h⟩
  · exact h
  let S := J.toSubmodule.comap (D.movingLieEquiv ℂ).toLinearMap
  have he : S = ⊥ := D.invisible_no_rational_subspace (hf _ hJ) (fun _ hx => h hx)
  exfalso
  apply hJ.ne_bot
  refine bot_unique fun v hv => ?_
  obtain ⟨u,rfl⟩ := (D.movingLieEquiv ℂ).surjective v
  have hu : u ∈ S := hv
  rw [he] at hu
  rw [show u = 0 from hu,map_zero]
  exact LieSubmodule.zero_mem _

theorem flatIdeal_eq_bot_of_simple [LieAlgebra.IsSimple ℂ (D.movingLie ℂ)] : D.flatIdeal = ⊥ := by
  apply D.flatIdeal_eq_bot_of_rational_factors
  intro J hJ σ x _
  rw [(LieAlgebra.IsSimple.eq_bot_or_eq_top J).resolve_left hJ.ne_bot]
  trivial

end Coordinates.Variation.MonodromySplit

namespace Fuchsian.FilteredLine

open AffineLine

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    {D : V.MonodromySplit (smooth P) z} {a : Fin D.s → ℤ} {A : Data D.s}

theorem Presents.rigidAt_iff (h : Presents D a A) : RigidAt a A (coord z) ↔ D.flatIdeal = ⊥ :=
  ⟨fun hr => D.flatIdeal_eq_bot_of_betti fun _ => h.betti_eq_one hr,h.rigidAt⟩

theorem Presents.rigidAt_simple [LieAlgebra.IsSimple ℂ (D.movingLie ℂ)] (h : Presents D a A) :
    RigidAt a A (coord z) := h.rigidAt D.flatIdeal_eq_bot_of_simple

end Fuchsian.FilteredLine
end
end ZilberPink

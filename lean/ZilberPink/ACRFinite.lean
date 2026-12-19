import ZilberPink.ACRMoving
import ZilberPink.AACDeligne

/-!
# Finitely many filtered Lie systems of bounded moving rank

The variations giving the moving systems may have different
ranks, weights and polarizations. A finite list can be
chosen inside any family with bounded moving rank.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {W : Variation M s} {z : X} {hs : M.Smooth}
    (D : V.MonodromySplit hs z) (E : W.MonodromySplit hs z)

noncomputable def movingCharacter : FundamentalGroup M.Points (M.point z) → ℤ :=
  D.moving.variation.pointedCharacter (Homeomorph.refl M.Points) (M.point z)

theorem movingCharacter_path (γ : Path (M.point z) (M.point z)) :
    (D.moving.variation.transportChange γ).l.trace =
      (D.movingCharacter (.fromPath (Path.Homotopic.Quotient.mk γ)) : ℂ) := by
  let e := Homeomorph.refl M.Points
  have hγ : γ.map e.continuous = γ := by ext; rfl
  unfold movingCharacter
  rw [← pointedCharacter_spec, loopMatrices_path, hγ]
  rfl

theorem comparison_of_movingCharacter (h : D.movingCharacter = E.movingCharacter) :
    ∃! F, D.LieComparison E F ∧ D.moving.variation.RationalFiltered E.moving.variation F := by
  apply D.existsUnique_filtered_comparison E
  intro γ
  rw [D.movingCharacter_path, E.movingCharacter_path, h]

theorem LieComparison.character_eq {F : X → Vec D.s ≃ₗ[ℂ] Vec E.s} (hf : D.LieComparison E F) :
    D.movingCharacter = E.movingCharacter := by
  funext g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  apply Int.cast_injective (α := ℂ)
  rw [← D.movingCharacter_path, ← E.movingCharacter_path]
  let A := (D.moving.variation.transportChange γ).l
  let B := (E.moving.variation.transportChange γ).l
  have he : (F z).conj (Matrix.toLin' A) = Matrix.toLin' B := by
    refine LinearMap.ext fun v => ?_
    change F z (A.mulVec ((F z).symm v)) = B.mulVec v
    rw [hf.path γ, LinearEquiv.apply_symm_apply]
  rw [← Matrix.trace_toLin'_eq A, ← Matrix.trace_toLin'_eq B, ← he, LinearMap.trace_conj']

theorem LieComparison.rationalFiltered {F : X → Vec D.s ≃ₗ[ℂ] Vec E.s} (hf : D.LieComparison E F) :
    D.moving.variation.RationalFiltered E.moving.variation F := by
  obtain ⟨G,⟨hg,hr⟩,_⟩ := D.comparison_of_movingCharacter E (LieComparison.character_eq D E hf)
  rwa [LieComparison.unique D E hf hg]

variable {J : Type} {u : J → ℕ} {U : ∀ i, Variation M (u i)}
    (B : ∀ i, (U i).MonodromySplit hs z)

theorem countable_movingCharacters : (range (fun i => (B i).movingCharacter)).Countable := by
  refine (countable_iUnion (fun k => (M.finite_VHS_characters hs k (M.point z)).countable)).mono ?_
  rintro _ ⟨i,rfl⟩
  exact mem_iUnion.mpr ⟨(B i).s,(B i).moving.variation,rfl⟩

theorem finite_movingCharacters {k : ℕ} (hb : ∀ i, (B i).s ≤ k) :
    (range (fun i => (B i).movingCharacter)).Finite := by
  refine (finite_iUnion (fun l : Fin (k+1) => M.finite_VHS_characters hs l.val (M.point z))).subset ?_
  rintro _ ⟨i,rfl⟩
  exact mem_iUnion.mpr ⟨⟨(B i).s,Nat.lt_succ_of_le (hb i)⟩,(B i).moving.variation,rfl⟩

theorem finite_filtered_comparisons {k : ℕ} (hb : ∀ i, (B i).s ≤ k) :
    ∃ L : Finset J, ∀ i, ∃ j ∈ L, ∃! F,
      (B i).LieComparison (B j) F ∧ (B i).moving.variation.RationalFiltered (B j).moving.variation F := by
  classical
  let c := fun i => (B i).movingCharacter
  letI : Fintype (range c) := (finite_movingCharacters B hb).fintype
  choose f hf using fun χ : range c => χ.property
  refine ⟨Finset.univ.image f,fun i => ?_⟩
  let χ : range c := ⟨c i, i, rfl⟩
  exact ⟨f χ,Finset.mem_image.mpr ⟨χ,Finset.mem_univ _,rfl⟩,
    (B i).comparison_of_movingCharacter (B (f χ)) (hf χ).symm⟩

end ZilberPink.Coordinates.Variation.MonodromySplit

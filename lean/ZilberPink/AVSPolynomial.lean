import ZilberPink.AVSGeometric

/-!
# Polynomial and linear spans of square matrices

Separate linearity of the two-sided action transfers
polynomial containment and linear span comparisons to
the square over arbitrary coefficient fields.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) {K : Type*} [Field K]

private noncomputable def inFirst (P : Square K r) : Square K r →ₗ[K] Square K B.s where
  toFun L := B.sandwichMatrix K L P
  map_add' x y := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [Matrix.add_mulVec, sandwichMatrix_mulVec, mul_add, map_add]
  map_smul' c x := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [Matrix.smul_mulVec, sandwichMatrix_mulVec, mul_smul_comm, map_smul, RingHom.id_apply]

private noncomputable def inSecond (L : Square K r) : Square K r →ₗ[K] Square K B.s where
  toFun P := B.sandwichMatrix K L P
  map_add' x y := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [Matrix.add_mulVec, sandwichMatrix_mulVec, add_mul, map_add]
  map_smul' c x := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [Matrix.smul_mulVec, sandwichMatrix_mulVec, smul_mul_assoc, map_smul, RingHom.id_apply]

theorem inClosure_sandwich {S : Set (Square K r)} {L P : Square K r}
    (hl : InClosure K S L) (hp : InClosure K S P) :
    InClosure K ((fun t : Square K r × Square K r => B.sandwichMatrix K t.1 t.2) '' (S ×ˢ S))
      (B.sandwichMatrix K L P) := by
  intro d v p h
  refine hl d (fun i => (v i).comp (inFirst B P)) p ?_
  intro x hx
  refine hp d (fun i => (v i).comp (inSecond B x)) p ?_
  exact fun y hy => h _ ⟨(x,y),⟨hx,hy⟩,rfl⟩

theorem span_sandwich_le {S T : Set (Square K r)}
    (h : Submodule.span K S ≤ Submodule.span K T) :
    Submodule.span K ((fun t : Square K r × Square K r => B.sandwichMatrix K t.1 t.2) '' (S ×ˢ S)) ≤
    Submodule.span K ((fun t : Square K r × Square K r => B.sandwichMatrix K t.1 t.2) '' (T ×ˢ T)) := by
  let U := Submodule.span K ((fun t : Square K r × Square K r => B.sandwichMatrix K t.1 t.2) '' (T ×ˢ T))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨L,P⟩,⟨hl,hp⟩,rfl⟩
  have he : Submodule.span K T ≤ U.comap (inFirst B P) := by
    refine Submodule.span_le.mpr fun x hx => ?_
    have hf : Submodule.span K T ≤ U.comap (inSecond B x) :=
      Submodule.span_le.mpr fun y hy => Submodule.subset_span ⟨(x,y),⟨hx,hy⟩,rfl⟩
    exact hf (h (Submodule.subset_span hp))
  exact he (h (Submodule.subset_span hl))

variable [CharZero K] {Γ : Type*} [Group Γ]
    {N : Subgroup Γ} (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l) (σ : N →* Square K r)
    (he : Submodule.span K (range σ) = Submodule.span K (range fun j => (R j).map (Int.castRingHom K)))
    (ρ : Γ →* Square K r) (hz : ∀ g, InClosure K (range σ) (ρ g)) [N.Normal]
    (hr : ∀ a : N, ρ a = σ a)

include hr

theorem squareAction_inClosure (g : Γ × Γ) :
    InClosure K (range (B.geometricAction R hR σ he ρ hz)) (B.squareAction R hR σ he ρ hz g) := by
  rw [B.range_geometricAction R hR σ he ρ hz hr, B.squareAction_eq]
  exact B.inClosure_sandwich (hz _) (hz _)

theorem fiberAction_inClosure (g : fiberPair N) :
    InClosure K (range (B.geometricAction R hR σ he ρ hz)) (B.fiberAction R hR σ he ρ hz g) :=
  B.squareAction_inClosure R hR σ he ρ hz hr g.val

theorem span_geometricAction (S : B.sub.variation.monodromyGroup ⟨z,z⟩ → Square ℤ B.s)
    (hS : ∀ j, (S j).map (Int.castRingHom ℂ) = j.val.l) :
    Submodule.span K (range (B.geometricAction R hR σ he ρ hz)) =
      Submodule.span K (range fun j => (S j).map (Int.castRingHom K)) := by
  rw [B.range_geometricAction R hR σ he ρ hz hr, ← B.range_sandwichMatrix K R hR S hS]
  exact le_antisymm (B.span_sandwich_le he.le) (B.span_sandwich_le he.ge)

end ZilberPink.Coordinates.Variation.SquareSpan

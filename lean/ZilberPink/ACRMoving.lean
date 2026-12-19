import ZilberPink.ACRBracket

/-!
# Rational filtered Lie comparisons of moving systems

The loop character determines the rank, so no identification
of the coordinates of the two moving systems is prescribed.
Uniqueness holds even among complex flat bracket isomorphisms.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s t k : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {W : Variation M s} {z : X} {hs : M.Smooth}

structure FlatBrackets (V : Variation M r) (W : Variation M s)
    (b : Vec r → Vec r → Vec r) (c : Vec s → Vec s → Vec s) (F : X → Vec r ≃ₗ[ℂ] Vec s) : Prop where
  path : ∀ {x y : X} (γ : Path (M.point x) (M.point y)) v,
    F y ((V.transportChange γ).l.mulVec v) = (W.transportChange γ).l.mulVec (F x v)
  bracket : ∀ x u v, F x (b u v) = c (F x u) (F x v)

structure RationalFiltered (V : Variation M r) (W : Variation M s) (F : X → Vec r ≃ₗ[ℂ] Vec s) : Prop where
  rational : ∀ x i j, ∃ q : ℚ, (q : ℂ) = F x (Pi.single j 1) i
  inverse : ∀ x i j, ∃ q : ℚ, (q : ℂ) = (F x).symm (Pi.single j 1) i
  local_markings : ∀ x, M.Near x fun y => ∃ (hv : y ∈ V.patch x) (hw : y ∈ W.patch x), ∀ v,
    F y ((V.transition (V.covers y) hv).l.mulVec v) = (W.transition (W.covers y) hw).l.mulVec (F x v)
  pieces : ∀ x p, F x '' piece V.label (V.H x x) p = piece W.label (W.H x x) p
  steps : ∀ x p, F x '' step V.label (V.H x x) p = step W.label (W.H x x) p

private theorem exists_filtered_bracket_iso
    {D : IntegralEmbedding (t*t) r} {E : IntegralEmbedding (k*k) s}
    (hD : V.AdjointCoordinates z D) (hE : W.AdjointCoordinates z E)
    (hv : V.weight = 0) (hw : W.weight = 0) (hV : V.FullMonodromyLie hs z) (hW : W.FullMonodromyLie hs z)
    (h : ∀ γ : Path (M.point z) (M.point z), (V.transportChange γ).l.trace = (W.transportChange γ).l.trace) :
    ∃ F, V.FlatBrackets W (D.br ℂ) (E.br ℂ) F ∧ V.RationalFiltered W F := by
  have hk : r = s := by
    have he := h (Path.refl _)
    simpa only [transportChange_refl_l, Matrix.trace_one, Fintype.card_fin, Nat.cast_inj] using he
  subst s
  obtain ⟨J, hJ⟩ := hD.exists_bracket_iso hE hs h
  let F := fun x => (J.change x).flatEquiv
  have hp {x y : X} {a b : RationalChange r} (he : J.change y * a = b * J.change x) (v : Vec r) :
      F y (a.l.mulVec v) = b.l.mulVec (F x v) := by
    change (J.change y).l.mulVec (a.l.mulVec v) = b.l.mulVec ((J.change x).l.mulVec v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← RationalChange.mul_l, ← RationalChange.mul_l, he]
  have ht : V.FlatIdentification W J.change := fun _ _ γ => J.path γ
  refine ⟨F, ⟨fun γ => hp (J.path γ),hJ⟩, ?_, ?_, ?_, ht.piece_image hv hw hV hW, ht.step_image hv hw hV hW⟩
  · intro x i j
    change ∃ q : ℚ, (q : ℂ) = (J.change x).l.mulVec (Pi.single j 1) i
    rw [Matrix.mulVec_single_one]
    exact (J.change x).l_rat i j
  · intro x i j
    change ∃ q : ℚ, (q : ℂ) = (J.change x).v.mulVec (Pi.single j 1) i
    rw [Matrix.mulVec_single_one]
    exact (J.change x).v_rat i j
  intro x
  apply (J.flat x).mono
  rintro y ⟨h₁,h₂,he⟩
  exact ⟨h₁,h₂,hp he⟩

namespace MonodromySplit

variable (D : V.MonodromySplit hs z) (E : W.MonodromySplit hs z)

abbrev LieComparison (F : X → Vec D.s ≃ₗ[ℂ] Vec E.s) : Prop :=
  D.moving.variation.FlatBrackets E.moving.variation (D.E.br ℂ) (E.E.br ℂ) F

theorem LieComparison.unique {F G : X → Vec D.s ≃ₗ[ℂ] Vec E.s}
    (hf : D.LieComparison E F) (hg : D.LieComparison E G) : F = G := by
  have hz : F z = G z := by
    apply D.unique_lie_comparison _ (hf.bracket z) (hg.bracket z)
      (Δ := D.moving.variation.monodromyGroup z) (by simp)
    rintro _ ⟨γ,rfl⟩
    exact ⟨_, hf.path γ, hg.path γ⟩
  letI := M.pathConnected_points
  funext x
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  apply LinearEquiv.ext
  intro v
  apply (show Function.Injective (E.moving.variation.transportChange γ).l.mulVec from
    (E.moving.variation.transportChange γ).flatEquiv.injective)
  rw [← hf.path γ, ← hg.path γ, hz]

theorem existsUnique_filtered_comparison
    (h : ∀ γ : Path (M.point z) (M.point z),
      (D.moving.variation.transportChange γ).l.trace = (E.moving.variation.transportChange γ).l.trace) :
    ∃! F, D.LieComparison E F ∧ D.moving.variation.RationalFiltered E.moving.variation F := by
  obtain ⟨F,hF,hr⟩ := exists_filtered_bracket_iso D.adjointCoordinates E.adjointCoordinates
    rfl rfl D.fullLie E.fullLie h
  exact ⟨F,⟨hF,hr⟩,fun _ h => LieComparison.unique D E h.1 hF⟩

end MonodromySplit
end ZilberPink.Coordinates.Variation

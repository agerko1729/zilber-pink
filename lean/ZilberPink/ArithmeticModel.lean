import ZilberPink.ArithmeticAutomorphism
import ZilberPink.DistinctDegrees
import ZilberPink.ProjectiveChow

/-!
# Arithmetic automorphisms on a fixed projective model

Stability of the projective image under automorphisms of the complex
numbers fixing the algebraic numbers gives a canonical action on the
base. Its continuity uses the relative Zariski topology. Equations
with algebraic coefficients give a sufficient condition for stability.
Homogeneous equations over the same field define invariant loci.
-/

namespace ZilberPink.Coordinates

open Set MvPolynomial

variable {n : ℕ}

private theorem comp_smul (σ : ArithmeticAut) (c : ℂ) (v : Vec n) :
    σ ∘ (c • v) = σ c • (σ ∘ v) := by
  funext i
  exact map_mul σ _ _

private theorem eval_pullback (σ : ArithmeticAut) (v : Vec n) (f : MvPolynomial (Fin n) ℂ) :
    eval v (MvPolynomial.map σ.symm.toRingHom f) = σ.symm (eval (σ ∘ v) f) := by
  have he : σ.symm.toRingHom ∘ (σ ∘ v) = v := funext fun i => σ.symm_apply_apply (v i)
  have h := MvPolynomial.map_eval σ.symm.toRingHom (σ ∘ v) f
  rw [he] at h
  exact h.symm

theorem eval_arithmetic (σ : ArithmeticAut) (v : Vec n) {f : MvPolynomial (Fin n) ℂ}
    (hf : ∀ e, IsAlgebraic ℚ (f.coeff e)) : eval (σ ∘ v) f = σ (eval v f) := by
  have he : MvPolynomial.map σ.toRingHom f = f := by
    ext e
    rw [MvPolynomial.coeff_map]
    exact ArithmeticAut.fix σ (hf e)
  have h := MvPolynomial.map_eval σ.toRingHom v f
  rw [he] at h
  exact h.symm

private theorem AlgebraicCone.smul_iff {C : Set (Vec n)} (hC : AlgebraicCone C)
    {c : ℂ} (hc : c ≠ 0) (v : Vec n) : c • v ∈ C ↔ v ∈ C := by
  refine ⟨fun h => ?_, fun h => hC.2 _ h c hc⟩
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hC.2 _ h c⁻¹ (inv_ne_zero hc)

/-- Pulling back a cone conjugates the coefficients of its equations. -/
theorem AlgebraicCone.arithmetic_preimage {C : Set (Vec n)}
    (hC : AlgebraicCone C) (σ : ArithmeticAut) : AlgebraicCone {v | σ ∘ v ∈ C} := by
  constructor
  · obtain ⟨F, rfl⟩ := hC.1
    refine ⟨MvPolynomial.map σ.symm.toRingHom '' F, ?_⟩
    ext v
    constructor
    · rintro hv _ ⟨f, hf, rfl⟩
      rw [eval_pullback, hv f hf, map_zero]
    · intro hv f hf
      have h := hv _ (mem_image_of_mem (MvPolynomial.map σ.symm.toRingHom) hf)
      rwa [eval_pullback, map_eq_zero] at h
  · intro v hv c hc
    change σ ∘ (c • v) ∈ C
    rw [comp_smul]
    exact hC.2 _ hv (σ c) (by simpa using hc)

namespace ProjectiveModel

variable {X : Type*} [TopologicalSpace X] (M : ProjectiveModel X n)

/-- Stability of the embedded projective image under all field
automorphisms fixing the algebraic numbers. -/
def StableOverAlgebraics : Prop :=
  ∀ (σ : ArithmeticAut) (x : X), ∃ (y : X) (c : ℂ), c ≠ 0 ∧ M.rep y = c • (σ ∘ M.rep x)

/-- It suffices that equations over the algebraic numbers cut out
the nonzero representatives as a difference of two zero loci. -/
theorem stableOverAlgebraics_of_equations (F G : Set (MvPolynomial (Fin n) ℂ))
    (ha : ∀ f ∈ F ∪ G, ∀ e, IsAlgebraic ℚ (f.coeff e))
    (he : ∀ v : Vec n, v ≠ 0 →
      ((∀ f ∈ F, eval v f = 0) ∧ ¬ (∀ f ∈ G, eval v f = 0) ↔
        ∃ (x : X) (c : ℂ), c ≠ 0 ∧ v = c • M.rep x)) : M.StableOverAlgebraics := by
  intro σ x
  have hn : σ ∘ M.rep x ≠ 0 := by
    intro h
    apply M.nonzero x
    funext i
    simpa using congrFun h i
  have hl (S : Set (MvPolynomial (Fin n) ℂ)) (hS : S ⊆ F ∪ G) :
      (∀ f ∈ S, eval (σ ∘ M.rep x) f = 0) ↔ ∀ f ∈ S, eval (M.rep x) f = 0 := by
    apply forall₂_congr
    intro f hf
    rw [eval_arithmetic σ _ (ha f (hS hf)), map_eq_zero]
  have h := (he _ (M.nonzero x)).mpr ⟨x, 1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨y, c, hc, hy⟩ := (he _ hn).mp
    ⟨(hl F subset_union_left).mpr h.1, mt (hl G subset_union_right).mp h.2⟩
  exact ⟨y, c⁻¹, inv_ne_zero hc, by rw [hy, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

namespace StableOverAlgebraics

variable {M} (h : M.StableOverAlgebraics)

private noncomputable def point (σ : ArithmeticAut) (x : X) : X := (h σ x).choose

private theorem point_spec (σ : ArithmeticAut) (x : X) :
    ∃ c : ℂ, c ≠ 0 ∧ M.rep (h.point σ x) = c • (σ ∘ M.rep x) :=
  (h σ x).choose_spec

private theorem point_eq (σ : ArithmeticAut) (x y : X) {c : ℂ} (hc : c ≠ 0)
    (hy : M.rep y = c • (σ ∘ M.rep x)) : h.point σ x = y := by
  obtain ⟨a, ha, he⟩ := h.point_spec σ x
  exact M.injective _ _ (a / c) (div_ne_zero ha hc)
    (by rw [he, hy, smul_smul, div_mul_cancel₀ _ hc])

private theorem point_refl (x : X) : h.point AlgEquiv.refl x = x :=
  h.point_eq _ x x one_ne_zero (by rw [one_smul]; rfl)

private theorem point_trans (σ τ : ArithmeticAut) (x : X) :
    h.point (σ.trans τ) x = h.point τ (h.point σ x) := by
  obtain ⟨a, ha, he⟩ := h.point_spec σ x
  obtain ⟨b, hb, hf⟩ := h.point_spec τ (h.point σ x)
  apply h.point_eq _ _ _ (mul_ne_zero hb (show τ a ≠ 0 by simpa using ha))
  rw [hf, he, comp_smul, smul_smul]
  rfl

private theorem point_continuous (σ : ArithmeticAut) : Continuous (h.point σ) := by
  apply continuous_iff_isClosed.mpr
  intro A hA
  obtain ⟨C, hC, rfl⟩ := (M.closed_iff A).mp hA
  apply (M.closed_iff _).mpr
  refine ⟨_, hC.arithmetic_preimage σ, ?_⟩
  ext x
  obtain ⟨c, hc, he⟩ := h.point_spec σ x
  change M.rep (h.point σ x) ∈ C ↔ σ ∘ M.rep x ∈ C
  rw [he, hC.smul_iff hc]

/-- The action by homeomorphisms for the relative Zariski topology. -/
noncomputable def act (σ : ArithmeticAut) : X ≃ₜ X where
  toFun := h.point σ
  invFun := h.point σ.symm
  left_inv x := by rw [← h.point_trans, AlgEquiv.self_trans_symm, h.point_refl]
  right_inv x := by rw [← h.point_trans, AlgEquiv.symm_trans_self, h.point_refl]
  continuous_toFun := h.point_continuous σ
  continuous_invFun := h.point_continuous σ.symm

theorem act_spec (σ : ArithmeticAut) (x : X) :
    ∃ c : ℂ, c ≠ 0 ∧ M.rep (h.act σ x) = c • (σ ∘ M.rep x) :=
  h.point_spec σ x

theorem act_eq_of_rep (σ : ArithmeticAut) (x y : X) {c : ℂ} (hc : c ≠ 0)
    (hy : M.rep y = c • (σ ∘ M.rep x)) : h.act σ x = y :=
  h.point_eq σ x y hc hy

@[simp] theorem act_refl : h.act AlgEquiv.refl = Homeomorph.refl X :=
  Homeomorph.ext (h.point_refl)

@[simp] theorem act_symm (σ : ArithmeticAut) : h.act σ.symm = (h.act σ).symm :=
  Homeomorph.ext (fun _ => rfl)

@[simp] theorem act_trans (σ τ : ArithmeticAut) : h.act (σ.trans τ) = (h.act σ).trans (h.act τ) :=
  Homeomorph.ext (h.point_trans σ τ)

/-- The homomorphism into the group of Zariski homeomorphisms. -/
noncomputable def actionHom : ArithmeticAut →* (X ≃ₜ X) where
  toFun := h.act
  map_one' := h.act_refl
  map_mul' σ τ := h.act_trans τ σ

theorem eval_eq_zero_iff (σ : ArithmeticAut) (x : X) {f : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hd : f.IsHomogeneous d) (ha : ∀ e, IsAlgebraic ℚ (f.coeff e)) :
    eval (M.rep (h.act σ x)) f = 0 ↔ eval (M.rep x) f = 0 := by
  obtain ⟨c, hc, he⟩ := h.act_spec σ x
  rw [he, Chow.eval_smul_of_homogeneous hd, eval_arithmetic σ _ ha,
    mul_eq_zero, or_iff_right (pow_ne_zero _ hc), map_eq_zero]

/-- Projective loci cut out over the algebraic numbers are invariant. -/
theorem image_eq_of_definedOverAlgebraics {X : Type} [TopologicalSpace X]
    {M : ProjectiveModel X n} (h : M.StableOverAlgebraics) {Z : Set X}
    (hZ : Chow.DefinedOverAlgebraics M.chow Z) (σ : ArithmeticAut) : h.act σ '' Z = Z := by
  obtain ⟨F, hF, rfl⟩ := hZ
  let A := {x : X | x ∈ M.chow.ambient ∧ ∀ f ∈ F, eval (M.rep x) f = 0}
  have he (x : X) : h.act σ x ∈ A ↔ x ∈ A := by
    simp only [A, mem_setOf_eq, chow, mem_univ, true_and]
    apply forall₂_congr
    intro f hf
    obtain ⟨⟨d, hd⟩, ha⟩ := hF f hf
    exact h.eval_eq_zero_iff σ x hd ha
  change h.act σ '' A = A
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (he x).mpr hx
  · intro y hy
    obtain ⟨x, rfl⟩ := (h.act σ).surjective y
    exact ⟨x, (he x).mp hy, rfl⟩

end StableOverAlgebraics
end ProjectiveModel
end ZilberPink.Coordinates

import ZilberPink.SPProjection

/-!
# Embeddings with unchanged projective coordinates

Keeping the coordinates up to a nonzero scalar defines an
embedding, even for the Segre topology on a product.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Topology

variable {X T U : Type} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace U]
    {n m : ℕ}

/-- Each image point is represented by the same projective coordinates. -/
def SameCoordinates (M : ProjectiveModel X n) (N : ProjectiveModel T n) (f : X → T) : Prop :=
  ∀ x, ∃ c : ℂ, c ≠ 0 ∧ N.rep (f x) = c • M.rep x

namespace SameCoordinates

variable {M : ProjectiveModel X n} {N : ProjectiveModel T n} {f : X → T}
    (h : M.SameCoordinates N f)

include h

theorem regular : M.RegularInCharts N f := by
  intro x
  obtain ⟨j, hj⟩ := Segre.exists_nonzero (M.nonzero x)
  refine ⟨_, j, j, MvPolynomial.X, fun _ => 1, M.isOpen_chartDomain j, hj, fun y hy => ?_⟩
  obtain ⟨c, hc, he⟩ := h y
  have hny : N.rep (f y) j ≠ 0 := by rw [he]; exact mul_ne_zero hc hy
  refine ⟨hy, hny, fun i => ?_⟩
  simp only [map_one, MvPolynomial.eval_X, div_one, chart, he, Pi.smul_apply, smul_eq_mul]
  exact ⟨one_ne_zero, mul_div_mul_left _ _ hc⟩

theorem isEmbedding : IsEmbedding f := by
  have hinj : Function.Injective f := by
    intro x y he
    obtain ⟨a, ha, hx⟩ := h x
    obtain ⟨b, hb, hy⟩ := h y
    apply M.injective x y (a⁻¹ * b) (mul_ne_zero (inv_ne_zero ha) hb)
    rw [mul_smul, ← hy, ← he, hx, inv_smul_smul₀ ha]
  refine ⟨⟨TopologicalSpace.ext_isClosed fun S => ?_⟩, hinj⟩
  rw [isClosed_induced_iff]
  constructor
  · intro hS
    obtain ⟨C, hC, rfl⟩ := (M.closed_iff S).mp hS
    refine ⟨N.rep ⁻¹' C, (N.closed_iff _).mpr ⟨C, hC, rfl⟩, ?_⟩
    ext x
    obtain ⟨c, hc, he⟩ := h x
    change N.rep (f x) ∈ C ↔ M.rep x ∈ C
    rw [he, hC.nonzero_smul_iff _ hc]
  · rintro ⟨S, hS, rfl⟩
    exact hS.preimage h.regular.continuous

theorem isLocallyClosed_range : IsLocallyClosed (range f) := by
  obtain ⟨C, D, hc, hd, he⟩ := M.locallyClosed
  have hC : IsClosed (N.rep ⁻¹' C) := (N.closed_iff _).mpr ⟨C, hc, rfl⟩
  have hD : IsClosed (N.rep ⁻¹' D) := (N.closed_iff _).mpr ⟨D, hd, rfl⟩
  refine ⟨_, _, hD.isOpen_compl, hC, ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hy := (he _ (N.nonzero (f x))).mpr ⟨x, h x⟩
    exact ⟨hy.2, hy.1⟩
  · rintro ⟨hyD, hyC⟩
    obtain ⟨x, a, ha, hx⟩ := (he _ (N.nonzero y)).mp ⟨hyC, hyD⟩
    obtain ⟨b, hb, hf⟩ := h x
    refine ⟨x, N.injective _ _ (b * a⁻¹) (mul_ne_zero hb (inv_ne_zero ha)) ?_⟩
    rw [mul_smul, hx, inv_smul_smul₀ ha, hf]

theorem segre_right (P : ProjectiveModel U m) :
    (M.segre P).SameCoordinates (N.segre P) (fun t => Product.mk (f t.fst) t.snd) := by
  intro t
  obtain ⟨c, hc, he⟩ := h t.fst
  refine ⟨c, hc, ?_⟩
  change Segre.tensor (N.rep (f t.fst)) (P.rep t.snd) = c • Segre.tensor (M.rep t.fst) (P.rep t.snd)
  rw [he]
  simpa only [one_smul, mul_one] using Segre.tensor_smul (M.rep t.fst) (P.rep t.snd) c 1

end SameCoordinates
end ZilberPink.Coordinates.ProjectiveModel

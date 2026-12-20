import ZilberPink.BKUDetectorFixed

/-!
# Short integral vectors in a single tensor representation

This is a local version of the spanning condition named `Short` in
OpenAI's `MumfordTate/Detector.lean`. We use the padded tensors of this
library and express the rational span inside the complex vector space.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open Set
noncomputable section

variable {r m k : ℕ} {G : Set (Mat r)} {H : ℝ}

def small (G : Set (Mat r)) (m k : ℕ) (H : ℝ) : Set (Word r m k → ℂ) :=
  {v | IntegralVec v ∧ Fixed G v ∧ ∀ i, ‖v i‖ ≤ H}

def Short (G : Set (Mat r)) (m k : ℕ) (H : ℝ) : Prop :=
  ∀ v, IntegralVec v → Fixed G v → v ∈ Submodule.span ℚ (small G m k H)

/-- The rational-coordinate formulation gives exactly the same test. -/
theorem short_iff_integer_span :
    Short G m k H ↔ ∀ v : Word r m k → ℤ, Fixed G (fun i => (v i : ℂ)) →
      (fun i => (v i : ℚ)) ∈ Submodule.span ℚ {y : Word r m k → ℚ |
        ∃ u : Word r m k → ℤ, Fixed G (fun i => (u i : ℂ)) ∧
          (∀ i, |(u i : ℝ)| ≤ H) ∧ (fun i => (u i : ℚ)) = y} := by
  classical
  let L : (Word r m k → ℚ) →ₗ[ℚ] (Word r m k → ℂ) :=
    { toFun := fun v i => (v i : ℂ)
      map_add' := by intros; ext i; simp
      map_smul' := by intros; ext i; simp [Algebra.smul_def] }
  have hL (v : Word r m k → ℤ) : L (fun i => (v i : ℚ)) = fun i => (v i : ℂ) := by
    ext i
    exact Rat.cast_intCast _
  let S := {y : Word r m k → ℚ | ∃ u : Word r m k → ℤ, Fixed G (fun i => (u i : ℂ)) ∧
    (∀ i, |(u i : ℝ)| ≤ H) ∧ (fun i => (u i : ℚ)) = y}
  have he : L '' S = small G m k H := by
    ext w
    constructor
    · rintro ⟨_,⟨u,hu,hb,rfl⟩,rfl⟩
      rw [hL]
      exact ⟨fun i => ⟨u i,rfl⟩,hu,fun i => by simpa using hb i⟩
    · rintro ⟨hi,hu,hb⟩
      choose v hv using hi
      rw [← funext hv] at hu hb ⊢
      exact ⟨_,⟨v,hu,fun i => by simpa using hb i,rfl⟩,hL v⟩
  have hm : (Submodule.span ℚ S).map L = Submodule.span ℚ (small G m k H) := by
    rw [Submodule.map_span,he]
  constructor
  · intro h v hv
    have hh := h _ (fun i => ⟨v i,rfl⟩) hv
    rw [← hm,← hL] at hh
    obtain ⟨u,hu,heq⟩ := hh
    have ec : u = fun i => (v i : ℚ) := funext fun i => Rat.cast_injective (congrFun heq i)
    exact ec ▸ hu
  · intro h v hi hv
    choose u hu using hi
    rw [← funext hu] at hv ⊢
    rw [← hm]
    exact ⟨_,h u hv,hL u⟩

private theorem independent_small :
    ∃ (n : ℕ) (b : Fin n → Word r m k → ℂ), LinearIndependent ℂ b ∧
      (∀ i, b i ∈ small G m k H) ∧
      Submodule.span ℂ (range b) = Submodule.span ℂ (small G m k H) := by
  classical
  obtain ⟨t,ht,he,hi⟩ := exists_linearIndependent ℂ (small G m k H)
  letI := hi.finite
  letI := Fintype.ofFinite t
  let e := (Fintype.equivFin t).symm
  let b := fun i => (e i).val
  have hr : range b = t := by
    ext v
    exact ⟨fun ⟨i,h⟩ => h ▸ (e i).property,fun hv => ⟨e.symm ⟨v,hv⟩,by simp [b]⟩⟩
  exact ⟨_,b,hi.comp e e.injective,fun i => ht (e i).property,by rw [hr,he]⟩

theorem Short.exists_family (h : Short G m k H) :
    ∃ (n : ℕ) (b : Fin n → Word r m k → ℂ), LinearIndependent ℂ b ∧
      (∀ i, b i ∈ small G m k H) ∧
      ∀ v, IntegralVec v → Fixed G v → v ∈ Submodule.span ℂ (range b) := by
  obtain ⟨n,b,hi,hb,he⟩ := independent_small (G := G) (m := m) (k := k) (H := H)
  refine ⟨n,b,hi,hb,fun v hv hf => ?_⟩
  rw [he]
  have hl : Submodule.span ℚ (small G m k H) ≤
      (Submodule.span ℂ (small G m k H)).restrictScalars ℚ :=
    Submodule.span_le.mpr Submodule.subset_span
  exact hl (h v hv hf)

end
end ZilberPink.Coordinates.Tensor.BKUDetector

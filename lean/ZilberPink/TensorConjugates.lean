import ZilberPink.TensorSpan

/-!
# Field automorphisms on rational groups and their tensor spans

An automorphism of the complex field fixes rational coefficients. Acting
entrywise therefore preserves the group and commutes with its padded
tensor powers. The action on their complex span is semilinear.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {G : Set (Mat r)}

/-- Rational defining equations are preserved by every field automorphism. -/
theorem RationalGroup.map_mem (hG : RationalGroup G) (σ : ℂ ≃+* ℂ)
    {T : Mat r} (hT : T ∈ G) : T.map σ ∈ G := by
  have he : σ.toRingHom.comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := by ext; simp
  obtain ⟨F, hf⟩ := hG.equations
  rw [hf] at hT ⊢
  constructor
  · change (σ.mapMatrix T).det ≠ 0
    rw [← σ.map_det]
    simpa using hT.1
  · intro p hp
    have h := congrArg σ.toRingHom (hT.2 p hp)
    rw [MvPolynomial.eval₂_comp_left, he, map_zero] at h
    exact h

namespace Tensor

theorem pad_map (σ : ℂ ≃+* ℂ) (T : Mat r) :
    pad (T.map σ) = (pad T).map σ := by
  ext i j
  cases i <;> cases j <;> simp [pad]

theorem act_map (m : ℕ) (σ : ℂ ≃+* ℂ) (T : Mat r) :
    act m (T.map σ) = (act m T).map σ := by
  ext i j
  simp only [act, pad_map, Matrix.map_apply, map_prod]

/-- The span of tensor matrices of a rational group is stable under
entrywise field automorphisms. -/
theorem map_mem_hull (m : ℕ) (hG : RationalGroup G) (σ : ℂ ≃+* ℂ)
    {X : Square r m} (hX : X ∈ hull m G) : X.map σ ∈ hull m G := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨T, hT, rfl⟩ := hX
    rw [← act_map]
    exact act_mem m G (hG.map_mem σ hT)
  | zero => simp
  | add X Y _ _ hx hy =>
    rw [Matrix.map_add σ (map_add σ)]
    exact (hull m G).add_mem hx hy
  | smul a X _ hx =>
    have he : (a • X).map σ = σ a • X.map σ := by
      ext i j
      exact map_mul σ a (X i j)
    rw [he]
    exact (hull m G).smul_mem _ hx

end Tensor
end ZilberPink.Coordinates

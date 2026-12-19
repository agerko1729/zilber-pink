import ZilberPink.ABLDense

/-!
# Passing to a finite-index part of geometric monodromy

Only finite relative index of the dyadic image in the
geometric image is needed for polynomial density. For
containment in the generic group one must separately
check all elements of the given image.
-/

namespace ZilberPink.Coordinates.Variation

open Set MatrixWords
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

open RationalLocus DyadicOrbit.MatrixRows

variable {V hs z} (h : V.FullMonodromyLie hs z) (x : X)

include h in
theorem FullMonodromyLie.finiteLoops_equations (H : Subgroup (V.genericLoops hs x)) (hi : H.index ≠ 0)
    (K : Type) [Field K] [CharZero K] (p : MvPolynomial (Fin r × Fin r) K) :
    (∀ g : H, MvPolynomial.eval (coordinates ((V.integralLoops hs x g.val).map (Int.castRingHom K))) p = 0) ↔
      ∀ T ∈ points K (V.genericGroup x), MvPolynomial.eval (coordinates T) p = 0 := by
  let L := V.genericLoops hs x
  let J := H.map L.subtype
  have hj : J.relIndex L ≠ 0 := by
    change ((H.map L.subtype).comap L.subtype).index ≠ 0
    rwa [Subgroup.comap_map_eq_self_of_injective L.subtype_injective]
  have hg := (h.at_point x).generic_le_finite (Subgroup.relIndex_ne_zero_trans hj (V.genericLoops_index hs x))
  let T := fun g : H => V.integralLoops hs x g.val
  have he : V.genericGroup x ⊆ frameClosure (range (fun j => (T j).map (Int.castRingHom ℂ))) := by
    intro B hB
    refine ⟨(hg hB).1,fun q hq => (hg hB).2 q ?_⟩
    rintro _ ⟨j,⟨g,hm,rfl⟩,rfl⟩
    exact hq _ ⟨⟨g,hm⟩,V.integralLoops_cast hs x g⟩
  exact ⟨fun hp _ hT => dense_of_complex K _ T he p hp hT,fun hp g => hp _ (V.integralLoops_points hs x K g.val)⟩

include h in
theorem FullMonodromyLie.denseAtDegree_of_relIndex {Γ : Type} [Group Γ] (τ : Γ →* Square ℤ_[2] r)
    (he : τ.toHomUnits.range.relIndex (V.dyadicLoops hs x).toHomUnits.range ≠ 0) (d : ℕ) :
    DenseAtDegree τ d (points ℚ_[2] (V.genericGroup x)) := by
  let H := τ.toHomUnits.range.comap (V.dyadicLoops hs x).toHomUnits
  have hi : H.index ≠ 0 := by simpa only [H,Subgroup.index_comap] using he
  intro p _ hp T hT
  let F := algebraMap ℤ_[2] ℚ_[2]
  let q := MvPolynomial.map F p
  have ht (g : H) : MvPolynomial.eval (coordinates ((V.integralLoops hs x g.val).map (Int.castRingHom ℚ_[2]))) q = 0 := by
    obtain ⟨j,hj⟩ := g.property
    have he : τ j = V.dyadicLoops hs x g.val := congrArg Units.val hj
    rw [← V.dyadicLoops_map,← he]
    change MvPolynomial.eval (F ∘ coordinates (τ j)) (MvPolynomial.map F p) = 0
    rw [MvPolynomial.eval_map,← MvPolynomial.eval₂_comp,hp,map_zero]
  exact (MvPolynomial.eval_map _ _ _).symm.trans ((h.finiteLoops_equations x H hi _ q).mp ht T hT)

end
end ZilberPink.Coordinates.Variation

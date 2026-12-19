import ZilberPink.BBTSingular

/-!
# The algebraic and analytic atypical families are equal at a factored level
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

variable [IrreducibleSpace T] {f : X → T}

/-- Use the algebraic dimension of each Zariski image closure and
regularity of the local rings on the whole dominant target. -/
def algebraicAtypical (V : Variation M r) (hf : M.RegularInCharts N f) : Set (Subvariety X) :=
  {Y | Y ∈ V.pathSpecial ∧
    (V.data.a Y - sdim (hf.imageClosure Y) < V.data.a (whole X) - sdim (whole T) ∨
      ∀ t ∈ (hf.imageClosure Y : Set T), ∀ (j : Fin m) (hj : N.rep t j ≠ 0),
        ¬ IsRegularLocalRing (N.localRing (whole T) (mem_univ t) hj))}

namespace AlgebraicPeriodFactor

variable {hs : M.Smooth} {hΓ : V.monodromyGroup z ≤ Γ}
  (F : V.AlgebraicPeriodFactor hs hΓ N) (hl : V.DomainLevel hs z Γ) (hd : DenseRange F.f)

include hd

theorem atypical_eq : V.atypicalBySheaf hs hΓ hl = V.algebraicAtypical F.regular := by
  rw [V.atypicalBySheaf_eq hs hΓ hl]
  have ht (t : T) : t ∈ N.coordinateSingular ↔ ∀ (j : Fin m) (hj : N.rep t j ≠ 0),
      ¬ IsRegularLocalRing (N.localRing (whole T) (mem_univ t) hj) := by
    refine ⟨fun h _ hj => (N.mem_coordinateSingular_iff_not_regularLocalRing hj).mp h,fun h => ?_⟩
    obtain ⟨j,hj⟩ : ∃ j, N.rep t j ≠ 0 := by
      by_contra! h'
      exact N.nonzero t (funext h')
    exact (N.mem_coordinateSingular_iff_not_regularLocalRing hj).mpr (h j hj)
  ext Y
  simp only [atypicalByDimension,algebraicAtypical,mem_setOf_eq]
  refine and_congr_right fun _ => or_congr ?_ ?_
  · simp only [V.geometricDefect_iff hs hΓ hl, F.defect_eq hl, F.regular.imageClosure_whole hd]
    exact ⟨fun ⟨_,_,h,k,l⟩ => h ▸ k ▸ l,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  exact (F.image_singular_iff hd Y).trans (forall_congr' fun t => imp_congr_right fun _ => ht t)

end AlgebraicPeriodFactor
end
end ZilberPink.Coordinates.Variation

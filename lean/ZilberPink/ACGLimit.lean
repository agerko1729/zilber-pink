import ZilberPink.ArcSheet
import ZilberPink.AAKNeighborhood
import ZilberPink.ProjectiveDensity

/-!
# Testing containment near algebraic points
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i x : X} {G : Set (Mat r)}

theorem markedGroup_le_of_limit (hs : M.Smooth) (hi : x ∈ V.patch i)
    (hG : RationalGroup G) {t : ℕ → X} (ht : Tendsto (M.point ∘ t) atTop (𝓝 (M.point x)))
    (h : ∀ᶠ j in atTop, t j ∈ V.patch i ∧ V.markedGroup i (t j) ⊆ G) :
    V.markedGroup i x ⊆ G := by
  apply pointGroup_le _ _ _ hG
  rintro T ⟨z,hz,he⟩
  obtain ⟨E,hE⟩ := hG.equations
  rw [hE]
  have hB := (V.polarized i x hi).basis
  refine ⟨torus_invertible _ _ _ hB ⟨z,hz,he⟩,fun p hp => ?_⟩
  rw [(torusOperator_iff _ _ _ hB z T).mpr he]
  let F := fun y (j : Fin r × Fin r) => torusOperator V.weight V.label (V.H i y) z j.1 j.2
  have hF : Tendsto (F ∘ t) atTop (𝓝 (F x)) :=
    tendsto_pi_nhds.mpr fun j => (V.continuousAt_torusOperator hs hi z j.1 j.2).tendsto.comp ht
  let q := MvPolynomial.map (algebraMap ℚ ℂ) p
  rw [← MvPolynomial.eval_map]
  apply (isClosed_eq q.continuous_eval continuous_const).mem_of_tendsto hF
  filter_upwards [h] with j hj
  have hv := hj.2 (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ (V.polarized i _ hj.1).basis hz))
  rw [hE] at hv
  change MvPolynomial.eval (F (t j)) q = 0
  unfold q
  rw [MvPolynomial.eval_map]
  exact hv.2 p hp

theorem markedGroup_le_of_algebraic (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hi : x ∈ V.patch i)
    (hG : RationalGroup G) {A : Set X} (hA : Chow.DefinedOverAlgebraics M.chow A) (hx : x ∈ A)
    (h : M.Near x (fun y => y ∈ A → M.AlgebraicPoint y → y ∈ V.patch i ∧ V.markedGroup i y ⊆ G)) :
    V.markedGroup i x ⊆ G := by
  obtain ⟨j,hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  obtain ⟨t,ha,ht⟩ := hM.exists_algebraicPoint_seq hA hx hj
  have hd := M.tendsto_point_of_chart hj (Eventually.of_forall fun k => (ha k).2.1) ht
  obtain ⟨U,hU,hp⟩ := h.in_chart hj
  exact V.markedGroup_le_of_limit hs hi hG hd ((ht.eventually hU).mono fun k hk => hp _ (ha k).2.1 hk (ha k).1 (ha k).2.2)

end ZilberPink.Coordinates.Variation

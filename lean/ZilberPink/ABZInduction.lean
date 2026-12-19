import ZilberPink.ABZImage
import ZilberPink.ABZComponents

/-!
# Pullback by induction on the exceptional set

Only the image of each irreducible input that arises in
the induction has to be tested. An auxiliary property
of the optima, such as arithmetic descent, can be
transported in the same proof.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Set TopologicalSpace

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
    (hf : M.RegularInCharts N f) (V : Variation N r) (hs : N.Smooth)
    {Allowed : Set X → Prop} {P : Subvariety X → Prop} {Q : Subvariety T → Prop}

include hs

theorem pullback_induction
    (hcomp : ∀ A : Set X, IsClosed A → Allowed A → ∀ Y ∈ maximalMembers (inside A), Allowed (Y : Set X))
    (hexc : ∀ Y : Subvariety X, Allowed (Y : Set X) →
      hf.exceptional Y ⊂ (Y : Set X) ∧ Allowed (hf.exceptional Y))
    (ht : ∀ Y : Subvariety X, Allowed (Y : Set X) → FiniteWith V.data.e Q (hf.imageClosure Y : Set T))
    (hp : ∀ Y : Subvariety X, Allowed (Y : Set X) → ∀ U : Subvariety T, Q U →
      ∀ Z ∈ maximalMembers (inside ((Y : Set X) ∩ f ⁻¹' (U : Set T))), P Z)
    {A : Set X} (ha : IsClosed A) (hA : Allowed A) : FiniteWith (V.pullback hf).data.e P A := by
  letI := M.noetherian
  letI : WellFoundedLT (Subvariety X) :=
    StrictMono.wellFoundedLT (f := fun Y : Subvariety X => (⟨Y,Y.isClosed⟩ : Closeds X))
      (fun _ _ hlt => hlt)
  let e := (V.pullback hf).data.e
  have h (Y : Subvariety X) : Allowed (Y : Set X) → FiniteWith e P (Y : Set X) := by
    have wf : WellFounded ((· < ·) : Subvariety X → Subvariety X → Prop) := wellFounded_lt
    induction Y using wf.induction with
    | h Y ih =>
      intro hY
      obtain ⟨hl,hE⟩ := hexc Y hY
      have hc : IsClosed (hf.exceptional Y) := isClosed_closure
      have hb : FiniteWith e P (hf.exceptional Y) := .of_components hc (fun W hw =>
        ih W (show (W : Set X) ⊂ Y from lt_of_le_of_lt hw.1 hl) (hcomp _ hc hE _ hw))
      let F := optima V.data.e (inside (hf.imageClosure Y : Set T))
      let R := fun U : Subvariety T => maximalMembers (inside ((Y : Set X) ∩ f ⁻¹' (U : Set T)))
      have hu : (⋃ U ∈ F, R U).Finite :=
        (ht Y hY).1.biUnion fun U _ => finite_maximalMembers_inside (Y.isClosed.inter (U.isClosed.preimage hf.continuous))
      have hj : optima e (inside (Y : Set X)) ⊆ optima e (inside (hf.exceptional Y)) ∪ ⋃ U ∈ F, R U := by
        intro Z hz
        by_cases he : (Z : Set X) ⊆ hf.exceptional Y
        · exact Or.inl (optimal_restrict hz he hl.le)
        have hm := hf.liftsDimensions_of_not_subset _ _ hz.1 he
        exact Or.inr (mem_iUnion₂.mpr ⟨hf.imageClosure Z,hf.optimal_image V hs hz hm,hf.optimal_component V hs hz⟩)
      refine ⟨(hb.1.union hu).subset hj,fun Z hz => ?_⟩
      rcases hj hz with hz | hz
      · exact hb.2 Z hz
      obtain ⟨U,hU,hz⟩ := mem_iUnion₂.mp hz
      exact hp Y hY U ((ht Y hY).2 _ hU) _ hz
  exact .of_components ha fun Y hY => h Y (hcomp A ha hA _ hY)

end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

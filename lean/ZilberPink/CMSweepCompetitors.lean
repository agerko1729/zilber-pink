import ZilberPink.ArithmeticGainFinite

/-!
# Restricting competitors to arithmetic subvarieties

On any smooth stable base, nondensity of arithmetic drops on
arithmetic inputs is equivalent to finiteness with all competitors
restricted to arithmetic subvarieties. Inputs for the finiteness
statement can be arbitrary closed sets.
-/

namespace ZilberPink.Coordinates.CMSweep

open Set
noncomputable section
variable {S : ModelObj} {r : ℕ} (hs : S.M.StableOverAlgebraics) (V : Variation S.M r)

def arithmeticInside (S : ModelObj) (A : Set S.X) : Set (Subvariety S.X) :=
  {Z ∈ inside A | Chow.DefinedOverAlgebraics S.M.chow (Z : Set S.X)}

def ArithmeticCompetitors : Prop :=
  ∀ A, IsClosed A → (optima V.data.e (arithmeticInside S A)).Finite

private def cost (Y : Subvariety S.X) : ℤ := by
  classical
  exact if Chow.DefinedOverAlgebraics S.M.chow (Y : Set S.X) then V.data.e Y else V.data.a (whole S.X) + 1

private theorem defect_lt (Y : Subvariety S.X) : V.data.e Y < V.data.a (whole S.X) + 1 := by
  have ha := V.domain_mono (le_whole Y)
  have hd : 0 ≤ sdim Y := Int.natCast_nonneg _
  rw [Variation.source_defect_sdim]
  omega

private theorem cost_lt {Z Y : Subvariety S.X} (h : cost V Z < cost V Y) :
    Chow.DefinedOverAlgebraics S.M.chow (Z : Set S.X) := by
  by_contra hz
  have he := defect_lt V Y
  unfold cost at h
  rw [if_neg hz] at h
  split at h <;> omega

include hs in
theorem arithmetic_proper {Y : Subvariety S.X} (h : ¬ Chow.DefinedOverAlgebraics S.M.chow (Y : Set S.X)) :
    ∃ D : Set S.X, IsClosed D ∧ D ⊂ (Y : Set S.X) ∧ ∀ Z ∈ arithmeticInside S Y, (Z : Set S.X) ⊆ D := by
  have hn : ¬ ∀ σ, MapsTo (hs.act σ) (Y : Set S.X) (Y : Set S.X) :=
    fun hm => h (hs.defined_of_mapsTo Y.isClosed hm)
  obtain ⟨σ,hσ⟩ := not_forall.mp hn
  let D := (Y : Set S.X) ∩ hs.act σ ⁻¹' (Y : Set S.X)
  refine ⟨D,Y.isClosed.inter (Y.isClosed.preimage (hs.act σ).continuous),
    lt_of_le_of_ne inter_subset_left (fun he => hσ (fun _ hx => (he.ge hx).2)),?_⟩
  rintro Z ⟨hZ,ha⟩ x hx
  exact ⟨hZ hx,hZ ((hs.image_eq_of_definedOverAlgebraics ha σ).subset ⟨x,hx,rfl⟩)⟩

private theorem optimal_iff {A : Set S.X} {Z : Subvariety S.X}
    (ha : Chow.DefinedOverAlgebraics S.M.chow (Z : Set S.X)) :
    Z ∈ optima (cost V) (inside A) ↔ Z ∈ optima V.data.e (arithmeticInside S A) := by
  constructor
  · rintro ⟨hz,he⟩
    refine ⟨⟨hz,ha⟩,fun Y ⟨hy,hY⟩ hlt => ?_⟩
    simpa only [cost,if_pos ha,if_pos hY] using he Y hy hlt
  rintro ⟨⟨hz,_⟩,he⟩
  refine ⟨hz,fun Y hy hlt => ?_⟩
  by_cases hY : Chow.DefinedOverAlgebraics S.M.chow (Y : Set S.X)
  · simpa only [cost,if_pos ha,if_pos hY] using he Y ⟨hy,hY⟩ hlt
  simpa only [cost,if_pos ha,if_neg hY] using defect_lt V Z

include hs in
theorem arithmeticCompetitors_iff : ArithmeticCompetitors V ↔
    ∀ Y : Subvariety S.X, Chow.DefinedOverAlgebraics S.M.chow (Y : Set S.X) → V.BoundsArithmeticDrops Y := by
  letI := S.M.noetherian
  constructor
  · intro h
    have hf : ∀ Y : Subvariety S.X, (optima (cost V) (inside (Y : Set S.X))).Finite := by
      intro Y
      refine ((h _ Y.isClosed).insert Y).subset fun Z hz => ?_
      by_cases he : Z = Y
      · exact Or.inl he
      have ha := cost_lt V (hz.2 Y Subset.rfl (lt_of_le_of_ne hz.1 he))
      exact Or.inr ((optimal_iff V ha).mp hz)
    intro Y hy
    obtain ⟨D,hD,hd,he⟩ := nonDenseDrops_of_finite_optima S.smooth.1 hf Y
    exact ⟨D,hD,hd,fun Z hz ha ht => he Z hz (by simpa only [cost,if_pos ha,if_pos hy] using ht)⟩
  intro ha
  have ht : NonDenseDrops (cost V) := by
    intro Y
    by_cases hy : Chow.DefinedOverAlgebraics S.M.chow (Y : Set S.X)
    · obtain ⟨D,hD,hd,he⟩ := ha Y hy
      refine ⟨D,hD,hd,fun Z hz ht => ?_⟩
      have hZ := cost_lt V ht
      exact he Z hz hZ (by simpa only [cost,if_pos hZ,if_pos hy] using ht)
    obtain ⟨D,hD,hd,he⟩ := arithmetic_proper hs hy
    exact ⟨D,hD,hd,fun Z hz ht => he Z ⟨hz,cost_lt V ht⟩⟩
  exact fun A hA => (ht.finite_optima A hA).subset fun Z hz => (optimal_iff V hz.1.2).mpr hz

end
end ZilberPink.Coordinates.CMSweep

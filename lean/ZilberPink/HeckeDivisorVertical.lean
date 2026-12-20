import ZilberPink.HeckeDivisorProjection

/-!
# Divisors without contractions to arithmetic curves

The only triple projections to test are curves of full
generic orbit rank that contract the divisor to a point.
-/

namespace ZilberPink.Legendre.HeckeDivisor

open Set Function Coordinates ModelObj Factors DisjointCusp AffineLine TriangleCusp
noncomputable section
variable {I : Type} {S : ModelObj} {f : I → S.X → Space twice} {Y Z : Subvariety S.X}
    (hf : ∀ i, S.M.RegularInCharts line.M (f i))

def NoArithmeticContraction (Y Z : Subvariety S.X) : Prop :=
  ∀ e : Fin 3 → I, (joint 3).V.data.a (image hf e Y) = 3 → sdim (image hf e Y) = 1 → sdim (image hf e Z) = 0 →
    ¬ Chow.DefinedOverAlgebraics (power 3).M.chow (image hf e Y : Set (power 3).X)

theorem NoArithmeticContraction.eligible (h : NoArithmeticContraction hf Y Z) : Eligible hf Y Z := by
  constructor
  · exact fun e ha hd hz => cube_finite_nonarithmetic _ (h e ha hd hz)
  intro e ha hd hz
  apply finite_pairs_nonarithmetic hd.le ha
  intro he
  obtain ⟨r,hr,hr'⟩ := exists_triple hd ha
  have ht := (projection_regular r).imageClosure_defined (stable 4) (stable 3) (projection_act r) he
  have hl := (projection_regular r).sdim_imageClosure_le (image hf e Z)
  have hh (T : Subvariety S.X) : (projection_regular r).imageClosure (image hf e T) = image hf (e ∘ r) T :=
    image_projection hf T e r
  rw [hh] at hr hr' ht hl
  have hw : 0 ≤ sdim (image hf (e ∘ r) Z) := Int.natCast_nonneg _
  exact h (e ∘ r) hr' hr (by omega) ht

def Retains (f : I → S.X → Space twice) (Y Z : Subvariety S.X) : Prop :=
  ∀ i, (∃ x ∈ (Y : Set S.X), ∃ y ∈ (Y : Set S.X), f i x ≠ f i y) →
    ∃ x ∈ (Z : Set S.X), ∃ y ∈ (Z : Set S.X), f i x ≠ f i y

theorem image_positive {k : ℕ} (e : Fin k → I) (Y : Subvariety S.X) :
    0 < sdim (image hf e Y) ↔ ∃ i, ∃ x ∈ (Y : Set S.X), ∃ y ∈ (Y : Set S.X), f (e i) x ≠ f (e i) y := by
  letI := (power k).M.t1
  let C := image hf e Y
  have ht {x : S.X} (hx : x ∈ (Y : Set S.X)) : select f e x ∈ (C : Set (power k).X) := subset_closure ⟨x,hx,rfl⟩
  constructor
  · intro hd
    by_contra! hn
    obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
    have h : C ≤ ZilberPink.point (select f e x) := by
      apply closure_minimal _ isClosed_singleton
      rintro _ ⟨y,hy,rfl⟩
      apply origin.power_ext line (Subsingleton.elim ..)
      intro j
      apply coord_injective
      change values (origin.slot line k) _ j = values (origin.slot line k) _ j
      rw [select_values,select_values,comp_apply,comp_apply,values,values,hn j y hy x hx]
    have hu := (sdim_strictMono (power k).smooth.1).monotone h
    rw [(power k).point_dim] at hu
    exact hd.not_ge hu
  rintro ⟨i,x,hx,y,hy,hn⟩
  have hh : ZilberPink.point (select f e x) < C := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr (ht hx)) fun he => ?_
    have hh := ht hy
    rw [←he] at hh
    have hk := congrArg (fun x => values (origin.slot line k) x i) (show select f e y = select f e x from hh)
    simp only [select_values,Function.comp_apply] at hk
    exact hn (coord_injective hk.symm)
  have he := sdim_strictMono (power k).smooth.1 hh
  rwa [(power k).point_dim] at he

theorem Retains.noContraction (h : Retains f Y Z) : NoArithmeticContraction hf Y Z := by
  intro e _ hd hz
  obtain ⟨i,hi⟩ := (image_positive hf e Y).mp (by omega)
  have hh := (image_positive hf e Z).mpr ⟨i,h (e i) hi⟩
  omega

variable [Finite I] {W : WeightedVariation S.M 1} (P : Parameters W (values f))

def drops (W : WeightedVariation S.M 1) (Y : Subvariety S.X) :=
  {Z | Z ≤ Y ∧ sdim Y ≤ sdim Z + 1 ∧ W.V.data.e Z < W.V.data.e Y}

include P in
theorem finite_without_contraction (Y : Subvariety S.X) :
    {Z ∈ drops W Y | NoArithmeticContraction hf Y Z}.Finite :=
  (bound_eligible hf P Y).finite.subset fun _ h => ⟨h.1.1,h.1.2.1,h.2.eligible hf,h.1.2.2⟩

include hf P in
theorem finite_retaining (Y : Subvariety S.X) : {Z ∈ drops W Y | Retains f Y Z}.Finite :=
  (finite_without_contraction hf P Y).subset fun _ h => ⟨h.1,h.2.noContraction hf⟩

include P in
theorem finite_of_nonarithmetic_triples (h : NonarithmeticTriples hf Y) : (drops W Y).Finite :=
  (finite_without_contraction hf P Y).subset fun _ hz => ⟨hz,fun e ha hd _ => h e ha hd⟩

end
end ZilberPink.Legendre.HeckeDivisor

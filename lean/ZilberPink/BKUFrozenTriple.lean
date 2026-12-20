import ZilberPink.HeckeSurfaceGeneric

/-!
# Curves with two unrestricted Legendre parameters

On a projection of full orbit rank, the slots are distinct. A
constant transcendental value in one of them prevents the image
closure from being defined over the algebraic numbers.
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Function Coordinates Factors ModelObj AffineLine TriangleCusp
noncomputable section

variable {I : Type} {S : ModelObj} {f : I → S.X → Space twice}
    {Y : Subvariety S.X} {k : ℕ} {e : Fin k → I}

theorem injective_of_full_selection (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (ha : (joint k).V.data.a ((select_regular hf e).imageClosure Y) = k) : Injective e := by
  let C := (select_regular hf e).imageClosure Y
  obtain ⟨x,hx,h⟩ := free_of_full ha
  intro i j hij
  by_contra hn
  have hh : (C : Set (power k).X) ⊆ {y | origin.slot line k i y = origin.slot line k j y} := by
    apply closure_minimal _ ((origin.slot_regular line k i).isClosed_equalizer (origin.slot_regular line k j))
    rintro _ ⟨y,_,rfl⟩
    apply coord_injective
    change values (origin.slot line k) (select f e y) i = values (origin.slot line k) (select f e y) j
    rw [select_values,comp_apply,comp_apply,hij]
  apply h.2 i j hn
  rw [show values (origin.slot line k) x i = values (origin.slot line k) x j from congrArg coord (hh hx)]
  exact Related.refl _

theorem algebraic_of_constant_selection (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow ((select_regular hf e).imageClosure Y : Set (power k).X))
    {i : Fin k} {c : ℂ} (hc : ∀ x ∈ (Y : Set S.X), coord (f (e i) x) = c) : IsAlgebraic ℚ c := by
  let C := (select_regular hf e).imageClosure Y
  obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
  have hh : (C : Set (power k).X) ⊆ {y | origin.slot line k i y = f (e i) x} := by
    apply closure_minimal _ ((origin.slot_regular line k i).isClosed_equalizer ((power k).M.regular_const line.M (f (e i) x)))
    rintro _ ⟨y,hy,rfl⟩
    apply coord_injective
    exact (congrFun (select_values e y) i).trans ((hc y hy).trans (hc x hx).symm)
  have hv (y) (hy : y ∈ (C : Set (power k).X)) : values (origin.slot line k) y i = c :=
    (congrArg coord (hh hy)).trans (hc x hx)
  apply algebraic_of_countable_orbit
  apply (countable_singleton c).mono
  rintro _ ⟨σ,rfl⟩
  obtain ⟨y,hy⟩ := C.isIrreducible.nonempty
  have hz : (stable k).act σ y ∈ (C : Set (power k).X) := by
    rw [← (stable k).image_eq_of_definedOverAlgebraics (show Chow.DefinedOverAlgebraics _ (C : Set (power k).X) from ha) σ]
    exact mem_image_of_mem _ hy
  have ht := hv _ hz
  rw [(ordinary_parameters k).equivariant,hv y hy] at ht
  exact ht

theorem nonarithmeticTriples_of_two_moving (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (J : Finset I) (hJ : J.card ≤ 2)
    (hc : ∀ i, i ∉ J → ∃ c : ℂ, ¬ IsAlgebraic ℚ c ∧ ∀ x ∈ (Y : Set S.X), coord (f i x) = c) :
    NonarithmeticTriples hf Y := by
  classical
  intro e C ha _ he
  have hi := injective_of_full_selection hf (e:=e) (Y:=Y) ha
  have hn : ∃ i, e i ∉ J := by
    by_contra! ht
    have hs : Finset.univ.image e ⊆ J := Finset.image_subset_iff.mpr (fun i _ => ht i)
    have hd := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at hd
    omega
  obtain ⟨i,hi⟩ := hn
  obtain ⟨c,hn,hv⟩ := hc (e i) hi
  exact hn (algebraic_of_constant_selection hf (e:=e) (Y:=Y) he hv)

/-- Finiteness for all complex competitors on the curve. The values
outside the two unrestricted slots may have arbitrary relations. -/
theorem finite_curve_of_two_moving [Finite I] {W : WeightedVariation S.M 1}
    (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i)) (hd : sdim Y ≤ 1)
    (J : Finset I) (hJ : J.card ≤ 2)
    (hc : ∀ i, i ∉ J → ∃ c : ℂ, ¬ IsAlgebraic ℚ c ∧ ∀ x ∈ (Y : Set S.X), coord (f i x) = c) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite :=
  finite_curve_of_nonarithmetic_triples hf P hd (nonarithmeticTriples_of_two_moving hf J hJ hc)

end
end ZilberPink.Legendre.DisjointCusp

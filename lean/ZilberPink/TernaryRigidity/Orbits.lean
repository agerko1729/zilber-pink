import ZilberPink.ArithmeticCurveAdjoint
import ZilberPink.FilteredLie.Curves
import ZilberPink.TernaryRigidity.Words
import ZilberPink.TraceCorrespondence.Relative

/-!
# Finite trace orbits on punctured lines and arithmetic covering curves

The monodromy Lie algebra can have any number of rational simple
ideals of dimension three. Monodromy can permute them. The dyadic
trace function has finite orbit on the entire completed group.
-/

/-!
## Full trace orbits with permuted rational ternary factors

No individual ideal has to be fixed by every loop. This includes
the direct image of a moving adjoint from a finite covering curve
-/

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Descent PathCover RiemannCover AffineLine Arithmetic Permuted
open private SmallMaps.ternary small_single rank_two from ZilberPink.FilteredLie.Gluing
noncomputable section

theorem Dimension.TernaryIdeals.of_small {A : ModelObj} {r : ℕ} {V : Variation A.M r}
    {x : A.X} (D : V.MonodromySplit A.smooth x) (hr : r ≤ 3 ∨ V.monodromyDimension x ≤ 5) :
    Dimension.TernaryIdeals (A := A) D := by
  have hd : V.monodromyDimension x ≤ 5 := by
    rcases hr with hr|hr
    swap
    · exact hr
    rcases hr.lt_or_eq with hr|rfl
    · exact rank_two (S := A) (by omega)
    by_cases hp : V.data.p (whole A.X) = 0
    · rw [V.monodromyDimension_zero_of_period_zero (A := A) x hp]; decide
    have ht := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hp)
    rw [V.monodromyDimension_three_any_weight A.smooth ht x]; decide
  exact SmallMaps.ternary (small_single (S := A) hd) D

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}

/-- The simple ideals need not be fixed by individual loops. -/
theorem complex_of_ternary (D : V.MonodromySplit (smooth P) z) (ht : TernaryIdeals D) :
    (traceOrbit (complexAction z) (matrixTrace (V.dyadicPi z))).Finite := by
  obtain ⟨b, rfl⟩ : ∃ b : punctured P, mark b = z := ⟨planePoint z, coord_injective rfl⟩
  obtain ⟨n, K, hk⟩ := exists_ternary_blocks D ht
  obtain ⟨F, C, _, _, hd⟩ := D.moving.variation.exists_regular_realization
  let M := Nat.card (Matrix (Fin D.s) (Fin D.s) (ZMod (2^2)))ˣ
  have hm : 0 < M := Nat.card_pos
  have hM : ∀ g, levelFour D.moving.variation b (g^M) = 1 := LocalAction.card_power _
  refine K.finite_of_word_traces hm hM fun k => ?_
  obtain ⟨J, hJ, hB⟩ := hk k
  exact ⟨J, hJ, hB, hB.traces_of_conjugacy hJ M hM (K.wordConjugacy C hd hk k hB hJ M hm hM)⟩

theorem complex_of_small (z : Space P) (V : Variation (model P) r)
    (hr : r ≤ 3 ∨ V.monodromyDimension z ≤ 5) :
    (traceOrbit (complexAction z) (matrixTrace (V.dyadicPi z))).Finite := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) z
  exact complex_of_ternary D (Dimension.TernaryIdeals.of_small (A := LineProduct.base P) D hr)

end
end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
open AffineLine Fuchsian.SpinSquare
noncomputable section
variable {A : ModelObj} {P : Finset ℂ} {G : A.M.CurveProjection P} (hG : G.Arithmetic)
    {x : A.X} (hx : A.M.AlgebraicPoint x) {r : ℕ} {V : Variation A.M r}

/-- The moving adjoint is pushed to the line before applying the orbit test. -/
theorem finiteTrace_ternary (D : V.MonodromySplit A.smooth x)
    (ht : Dimension.TernaryIdeals (A := A) D) : hG.FiniteTrace hx V := by
  obtain ⟨q,⟨C⟩⟩ := G.regular.exists_directImageCharts G.cover ((model P).point (G.f x)) (G.finite (G.f x))
  let W := C.push D.moving.variation
  obtain ⟨E⟩ := W.exists_monodromySplit_smooth (AffineLine.smooth P) (G.f x)
  have ho := complex_of_ternary E (C.ternary_push_moving (A := A) (B := LineProduct.base P) D ht E)
  apply (D.finite_dyadic_moving_iff (hG.continuous_galoisAction_apply hx)).mp
  exact hG.finiteTrace_of_push hx A.smooth C _ (finite_of_complex _ _ ho hG.punctures (hG.planePoint_algebraic hx))

/-- At every algebraic mark, without a bound on the number of sheets. -/
theorem finiteTrace_small {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n : ℕ} {M : ProjectiveModel X n} {F : M.CurveProjection P} (hF : F.Arithmetic)
    {y : X} (hy : M.AlgebraicPoint y) (V : Variation M r)
    (hr : r ≤ 3 ∨ V.monodromyDimension y ≤ 5) : hF.FiniteTrace hy V := by
  let B : ModelObj := ⟨X, n, M, F.smooth.smooth⟩
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth y
  exact finiteTrace_ternary (A := B) hF hy D (Dimension.TernaryIdeals.of_small (A := B) D hr)

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

namespace ZilberPink.Fuchsian.SpinSquare
open Coordinates AffineLine Arithmetic PathCover RiemannCover
noncomputable section
variable {P : Finset ℂ} (x : Space P)

/-- The orbit is that of the entire trace function on the completed group of based loops. -/
theorem complex_orbit_rank_three (V : Variation (model P) 3) :
    (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite :=
  complex_of_small x V (.inl (le_refl 3))

theorem complex_orbit_le_three {r : ℕ} (V : Variation (model P) r) (hr : r ≤ 3) :
    (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite :=
  complex_of_small x V (.inl hr)

theorem complex_orbit_dimension_le_five {r : ℕ} (V : Variation (model P) r)
    (hd : V.monodromyDimension x ≤ 5) :
    (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite :=
  complex_of_small x V (.inr hd)

/-- One finite extension of the puncture and mark field works for every rank up to three. -/
theorem uniform_complex_three :
    ∃ F : IntermediateField (markField (planePoint x)) ℂ, FiniteDimensional (markField (planePoint x)) F ∧
      let H := fixesField (planePoint x) F
      H.FiniteIndex ∧ ∀ r ≤ 3, ∀ V : Variation (model P) r,
        (∀ σ ∈ H, ∀ a, matrixTrace (V.dyadicPi x) (complexAction x σ a) = matrixTrace (V.dyadicPi x) a) ∧
        (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).ncard ≤ H.index := by
  obtain ⟨F, hF, hk, hh⟩ := uniform_complex_field x 3
  exact ⟨F, hF, hk, fun _ hr V => hh _ hr V (complex_orbit_le_three x V hr)⟩

variable {x} {r : ℕ} {V : Variation (model P) r} (D : V.MonodromySplit (smooth P) x)
open FilteredLine Dimension ModelConjugation

theorem markedAdjoint_small (hd : r ≤ 3 ∨ V.monodromyDimension x ≤ 5) : HasMarkedAdjoint D :=
  (hasMarkedAdjoint_iff_complex D).mpr (hd.elim (complex_orbit_le_three x V) (complex_orbit_dimension_le_five x V))

/-- The arithmetic extension and the filtered presentation concern the moving adjoint system. -/
theorem adjoint_and_presentation_small (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (planePoint x).val)
    (hd : r ≤ 3 ∨ V.monodromyDimension x ≤ 5) :
    HasAdjoint hp hx D ∧ ∃ T, Presents D D.moving.variation.label T ∧ Defined P T := by
  have ht := hd.elim (complex_orbit_le_three x V) (complex_orbit_dimension_le_five x V)
  have hg : ArithmeticConnection V := by
    apply (ScottMotion.arithmetic_iff_omissions hp hx).mpr
    rcases hd with h|h
    · exact of_rank_le_three V h (planePoint x)
    exact omits_of_dimension_le_five V (planePoint x) h
  exact ⟨hasAdjoint_of_finiteTrace hp hx D (finite_of_complex x _ ht hp hx), hg.presentation hp D⟩

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## A common trace field at every mark of a fixed punctured line

Change of mark intertwines the two actions up to an inner automorphism.
A rational reference mark is fixed by every complex field automorphism
-/

namespace ZilberPink.RiemannCover
open PathCover Coordinates AffineLine Arithmetic
noncomputable section
variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r)

private theorem fixed_change {x y : Space P}
    (σ : baseAut (planePoint x)) (τ : baseAut (planePoint y)) (he : σ.val = τ.val)
    (h : ∀ a, matrixTrace (V.dyadicPi x) (complexAction x σ a) = matrixTrace (V.dyadicPi x) a)
    (a : (model P).LoopCompletion y) :
    matrixTrace (V.dyadicPi y) (complexAction y τ a) = matrixTrace (V.dyadicPi y) a := by
  letI := pathConnected_punctured P
  let γ := PathConnectedSpace.somePath (planePoint x) (planePoint y)
  obtain ⟨u, hu⟩ := profiniteAction_change γ σ τ he
  obtain ⟨b, rfl⟩ := (planeEquiv y).symm.surjective a
  change character V _ (profiniteAction _ τ (planeEquiv y ((planeEquiv y).symm b))) = character V _ b
  rw [MulEquiv.apply_symm_apply]
  obtain ⟨c, rfl⟩ := changeCompleted_surjective γ b
  rw [hu, character_conj, character_change, character_change]
  have hc := h ((planeEquiv x).symm c)
  change character V _ (profiniteAction _ σ (planeEquiv x ((planeEquiv x).symm c))) = character V _ c at hc
  rwa [MulEquiv.apply_symm_apply] at hc

/-- Finiteness at one complex mark suffices at every other mark. -/
theorem finite_complex_change (x y : Space P)
    (h : (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite) :
    (traceOrbit (complexAction y) (matrixTrace (V.dyadicPi y))).Finite := by
  obtain ⟨s, hs⟩ := uniform_parameters x r
  obtain ⟨F, _, hi, hF⟩ := exists_parameter_field (planePoint y) (insert (planePoint x).val s)
  haveI := hi
  refine (finite_trace_of_fixed _ _ (fixesField (planePoint y) F) ?_).1
  intro τ hτ a
  obtain ⟨ρ, hρ, he⟩ := hF τ hτ
  have he' : complexAction y τ = complexAction y ρ := congrArg (MulAut.congr (planeEquiv y).symm) he
  rw [he']
  let σ : baseAut (planePoint x) := ⟨ρ.val, hρ _ (Finset.mem_insert_self _ _), ρ.property.2⟩
  exact fixed_change V σ ρ rfl (hs σ (fun z hz => hρ _ (Finset.mem_insert_of_mem hz)) r le_rfl V h) a

abbrev punctureField (P : Finset ℂ) := IntermediateField.adjoin ℚ (P : Set ℂ)

/-- Automorphisms preserving the punctures and fixing the mark and all elements of the field. -/
def fixesOver (x : punctured P) {K : IntermediateField ℚ ℂ} (F : IntermediateField K ℂ) :
    Subgroup (baseAut x) where
  carrier := {σ | ∀ t ∈ F, σ.val t = t}
  one_mem' := fun _ _ => rfl
  mul_mem' {σ _} h k := fun t ht => (congrArg σ.val (k t ht)).trans (h t ht)
  inv_mem' {σ} h := fun t ht => σ.val.injective ((σ.val.apply_symm_apply t).trans (h t ht).symm)

private theorem reference_mark (P : Finset ℂ) :
    ∃ y : Space P, markField (planePoint y) = punctureField P ∧
      ∀ x : Space P, baseAut (planePoint x) ≤ baseAut (planePoint y) := by
  obtain ⟨_,⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).exists_notMem_finset P
  refine ⟨of (n : ℂ) hn, ?_, fun _ σ hσ => ⟨map_natCast σ n, hσ.2⟩⟩
  change IntermediateField.adjoin ℚ (insert (n : ℂ) (P : Set ℂ)) = punctureField P
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr (Set.insert_subset ?_ (IntermediateField.subset_adjoin ℚ _))
    exact (punctureField P).natCast_mem n
  exact IntermediateField.adjoin_le_iff.mpr (fun _ ht => IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ht))

/-- One finite extension of the puncture field and one index bound work
at all marks for all characters of bounded rank with finite orbit. -/
theorem uniform_line_field (P : Finset ℂ) (R : ℕ) :
    ∃ F : IntermediateField (punctureField P) ℂ, FiniteDimensional (punctureField P) F ∧
      ∃ N : ℕ, ∀ x : Space P, let H := fixesOver (planePoint x) F
        H.FiniteIndex ∧ H.index ≤ N ∧ ∀ r ≤ R, ∀ V : Variation (model P) r,
          let χ := matrixTrace (V.dyadicPi x)
          (traceOrbit (complexAction x) χ).Finite →
            (∀ σ ∈ H, ∀ a, χ (complexAction x σ a) = χ a) ∧ (traceOrbit (complexAction x) χ).ncard ≤ H.index := by
  obtain ⟨y, hy, hl⟩ := reference_mark P
  rw [←hy]
  obtain ⟨F, hF, hi, h⟩ := uniform_complex_field y R
  let K := fixesField (planePoint y) F
  refine ⟨F, hF, K.index, fun x => ?_⟩
  let H := fixesOver (planePoint x) F
  let f := Subgroup.inclusion (hl x)
  have he : H.index = K.relIndex f.range := K.index_comap f
  have hk : K.relIndex ⊤ ≠ 0 := by rw [Subgroup.relIndex_top_right]; exact hi.index_ne_zero
  haveI : H.FiniteIndex := ⟨he ▸ mt (Subgroup.relIndex_eq_zero_of_le_right le_top) hk⟩
  have hn : H.index ≤ K.index := by
    rw [he,←Subgroup.relIndex_top_right K]
    exact Subgroup.relIndex_le_of_le_right le_top hk
  refine ⟨inferInstance, hn, fun r hr V ht => ?_⟩
  have hh := (h r hr V (finite_complex_change V x y ht)).1
  have hfix (σ) (hσ : σ ∈ H) := fixed_change V (f σ) σ rfl (hh (f σ) hσ)
  exact ⟨hfix,(finite_trace_of_fixed _ _ H hfix).2⟩

/-- In ranks at most three no hypothesis on the orbit is needed. -/
theorem uniform_line_three (P : Finset ℂ) :
    ∃ F : IntermediateField (punctureField P) ℂ, FiniteDimensional (punctureField P) F ∧
      ∃ N : ℕ, ∀ x : Space P, let H := fixesOver (planePoint x) F
        H.FiniteIndex ∧ H.index ≤ N ∧ ∀ r ≤ 3, ∀ V : Variation (model P) r,
          let χ := matrixTrace (V.dyadicPi x)
          (∀ σ ∈ H, ∀ a, χ (complexAction x σ a) = χ a) ∧ (traceOrbit (complexAction x) χ).ncard ≤ H.index := by
  obtain ⟨F, hF, N, h⟩ := uniform_line_field P 3
  refine ⟨F, hF, N, fun x => ⟨(h x).1,(h x).2.1, fun r hr V => ?_⟩⟩
  exact (h x).2.2 r hr V (Fuchsian.SpinSquare.complex_orbit_le_three x V hr)

end
end ZilberPink.RiemannCover

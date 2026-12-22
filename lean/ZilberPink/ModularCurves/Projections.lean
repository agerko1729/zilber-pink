import ZilberPink.ModularCurves.Graph
import ZilberPink.ModularCurves.Ordinary
import ZilberPink.CommonPole.Conclusion

/-!
# Finiteness under asymmetric projection tests

On arithmetic full triples one height comparison suffices,
including when the remaining slot is CM. On disjoint matches
either edge suffices. The criteria are imposed on the original
complex source. Constants and repeated coordinates are allowed.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount DomainQuotient HeightGap
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X}

abbrev tupleJ (x : (target k).X) : Vec k := (AffinePrincipal.back 1 x).val

theorem tupleJ_into (u : Vec k) : tupleJ (into u) = u := by
  simp only [tupleJ,into,AffinePrincipal.back_into]

theorem closed_constant (i : Fin k) (v : ℂ) :
    IsClosed {x : (target k).X | tupleJ x i = v} := by
  have h := AffinePrincipal.closed_zero (1 : PrimeChart.Pol k) one_ne_zero (MvPolynomial.X i - MvPolynomial.C v)
  simpa only [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] using h

open MvPolynomial in
theorem closed_correspondence (i j : Fin k) (N : ℕ) (hn : 0 < N) :
    IsClosed {x : (target k).X | CM.Correspondence N (tupleJ x i) (tupleJ x j)} := by
  obtain ⟨P,hP⟩ := CM.exists_correspondence_equation hn
  let Q := P.eval₂ (Polynomial.eval₂RingHom (C : ℂ →+* PrimeChart.Pol k) (X i)) (X j)
  have he (v : Vec k) : eval v Q = AtInfinity.value P (v j) (v i) := by
    have hh : (eval v).comp (Polynomial.eval₂RingHom (C : ℂ →+* PrimeChart.Pol k) (X i)) =
        Polynomial.evalRingHom (v i) := by
      ext <;> simp
    unfold Q AtInfinity.value
    rw [Polynomial.hom_eval₂,hh,eval_X]
  simpa only [he,←hP] using AffinePrincipal.closed_zero (1 : PrimeChart.Pol k) one_ne_zero Q

theorem active_invariants (hr : (TriangleCusp.joint k).V.data.a Y = k) (hm : AllMoving Y) :
    Active invariant (Y : Set (power k).X) id := by
  obtain ⟨b,hb,hfree⟩ := free_of_full hr
  exact ⟨hm,fun i j hij N hN => ⟨b,hb,fun h => hfree.2 i j hij ((matched_iff b i j).mpr ⟨N,hN,h⟩)⟩⟩

variable {S : ModelObj} {I : Type} {f : I → S.X → Space twice} {D : Subvariety S.X}

abbrev slotJ (f : I → S.X → Space twice) (x : S.X) (i : I) := jInvariant (coord (f i x))

theorem selected_tests (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hd : sdim D ≤ 1) (h : Tests (slotJ f) (D : Set S.X)) (e : Fin k → I) :
    Tests invariant ((select_regular hf e).imageClosure D : Set (power k).X) := by
  let g := select_regular hf e
  have hi {i : Fin k} (v) := closed_js (origin.slot_regular line k) (i:=i) v
  have he : Transfer (slotJ f) (D : Set S.X) invariant (g.imageClosure D : Set (power k).X) e :=
    Transfer.closure (select f e) (fun i => hi (i:=i))
      (fun i j _ hN => closed_pair (origin.slot_regular line k) hN i j)
      (fun x _ i => congrArg jInvariant (congrFun (select_values e x) i)) Subset.rfl
      (g.finite_omitted_of_image_dim D ((g.sdim_imageClosure_le D).trans hd))
  exact he.tests h

theorem finite_curve_of_height_tests [Finite I] {W : WeightedVariation S.M 1}
    (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hd : sdim D ≤ 1) (h : Tests (slotJ f) (D : Set S.X)) :
    (optima W.V.data.e (inside (D : Set S.X))).Finite := by
  apply finite_curve_of_tests P hf hd
  · intro e C hr
    by_cases ha : Chow.DefinedOverAlgebraics (power 3).M.chow (C : Set (power 3).X)
    swap
    · exact cube_finite_nonarithmetic C ha
    have hd' := ((select_regular hf e).sdim_imageClosure_le D).trans hd
    by_cases hm : AllMoving C
    swap
    · exact FixedSlots.finite_three hd' ha hr hm
    obtain ⟨i,j,hij,ht⟩ := (selected_tests hf hd h e).1 id (active_invariants hr hm)
    exact finite_triple_of_one_test hd' ha hr hm hij (.inr ht)
  intro e C hr
  have hd' := ((select_regular hf e).sdim_imageClosure_le D).trans hd
  by_cases ha : Chow.DefinedOverAlgebraics (power 4).M.chow (C : Set (power 4).X)
  swap
  · exact finite_pairs_nonarithmetic hd' hr ha
  by_cases hm : AllMoving C
  · have ht := (selected_tests hf hd h e).2 id (active_invariants hr hm)
    exact finite_pairs_of_test hd' ha hr hm (ht.imp Or.inr Or.inr)
  exact FixedSlots.finite_pairs hd' ha hr hm

theorem finite_curve_of_asymmetric [Finite I] {W : WeightedVariation S.M 1}
    (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hd : sdim D ≤ 1) (h : Covers (slotJ f) (D : Set S.X) (Asymmetric (slotJ f) (D : Set S.X))) :
    (optima W.V.data.e (inside (D : Set S.X))).Finite :=
  finite_curve_of_height_tests P hf hd (Tests.of_asymmetric h)

variable {C : Subvariety (target k).X} {r : ℕ} {V : Variation S.M r}

/-- A condition on the image permits arbitrary-dimensional bases. -/
def HeightCurve (C : Subvariety (target k).X) :=
  sdim C ≤ 1 ∧ Tests tupleJ (C : Set (target k).X)

theorem HeightCurve.of_asymmetric (hd : sdim C ≤ 1)
    (h : Covers tupleJ (C : Set (target k).X) (Asymmetric tupleJ (C : Set (target k).X))) :
    HeightCurve C := ⟨hd,Tests.of_asymmetric h⟩

theorem HeightCurve.image {g : S.X → (target k).X} (hg : S.M.RegularInCharts (target k).M g)
    (hd : sdim (hg.imageClosure D) ≤ 1) (h : Tests (tupleJ ∘ g) (D : Set S.X)) :
    HeightCurve (hg.imageClosure D) := by
  have he : Transfer (tupleJ ∘ g) (D : Set S.X) tupleJ (hg.imageClosure D : Set (target k).X) id :=
    Transfer.closure g closed_constant closed_correspondence (fun _ _ _ => rfl) Subset.rfl (hg.finite_omitted_of_image_dim D hd)
  exact ⟨hd,he.tests h⟩

theorem HeightCurve.finite_over (h : HeightCurve C) {Y : Subvariety (power k).X}
    (hy : (Y : Set (power k).X) ⊆ invariants k ⁻¹' (C : Set (target k).X)) :
    (optima (TriangleCusp.joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  let g := regular_invariants k
  have hY : g.imageClosure Y ≤ C := closure_minimal (image_subset_iff.mpr hy) C.isClosed
  have hh := (sdim_strictMono (target k).smooth.1).monotone hY
  rw [g.dimension_of_finite_fiberIn Y (fun x => (finite_invariants k x).subset inter_subset_right)] at hh
  apply finite_curve_of_height_tests (ordinary_decomposition k) (origin.slot_regular line k) (hh.trans h.1)
  have he : Transfer tupleJ (C : Set (target k).X) invariant (Y : Set (power k).X) id :=
    Transfer.pullback fun x hx => ⟨invariants k x,hy hx,fun i => congrFun (tupleJ_into _).symm i⟩
  exact he.tests h.2

theorem HeightCurve.modular (h : HeightCurve C) (U : Fin k → UpperCharts S.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, jValues U x ∈ (C : Set (target k).X)) : Variation.PullbackZilberPink (A:=S) V :=
  V.pullbackZilberPink_iff.mpr (fun _ hA => finite_modular_input U hr hA (fun x _ => hc x)
    (fun x _ => (V.domain_isGreatest (whole S.X)).2 ⟨x,mem_univ _,rfl⟩) (fun _ hy _ => h.finite_over hy))

theorem HeightCurve.system (h : HeightCurve C) (U : Fin k → UpperCharts S.M)
    (hc : ∀ x, jValues U x ∈ (C : Set (target k).X)) : Variation.PullbackZilberPink (A:=S) (system U).V :=
  h.modular U (system_rank U) hc

theorem HeightCurve.proper (h : HeightCurve C) (D : StalkVariation S.M r)
    (z : S.X) (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hl : D.atlas.ArithmeticLevel S.smooth z Γ) (hp : IsProperMap (D.atlas.hodgePeriodMap hg S.smooth))
    (U : Fin k → UpperCharts S.M)
    (hr : ∀ x, D.atlas.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, jValues U x ∈ (C : Set (target k).X)) :
    (maximalMembers (BKU.atypical D.atlas hg)).Finite ∧ ZilberPink.locus (BKU.atypical D.atlas hg) ≠ Set.univ := by
  obtain ⟨hu,he⟩ := BKU.of_finiteOptima S D z Γ hg hl hp (D.atlas.pullbackZilberPink_iff.mp (h.modular U hr hc))
  exact ⟨hu.1,he⟩

end
end ZilberPink.Legendre.ModularValuation

import ZilberPink.ModularCurves.Families

/-!
# Controlling ordinary algebraic matches on a curve

For a selected pair it suffices to control the height of either
invariant at ordinary algebraic matches, off finitely many pairs.
The criterion passes from a parametrization to the curve it
parametrizes, and from that curve to its finite modular lifts.
-/

namespace ZilberPink.IncidenceCount

open Set ConjugateCount
noncomputable section

def MatchedHeight (R : ℂ → ℂ → Prop) : Prop :=
  ∃ (C : ℝ) (e : ℕ) (E : Set (ℂ × ℂ)), E.Finite ∧
    ∀ x y, R x y → (x,y) ∉ E → IsAlgebraic ℚ x → IsAlgebraic ℚ y → relatedJ x y →
      x ∉ Legendre.Andre.singular → polyHeight C e x ∨ polyHeight C e y

theorem MatchedHeight.finite_extra {R S : ℂ → ℂ → Prop} (h : MatchedHeight R)
    (he : {p : ℂ × ℂ | S p.1 p.2 ∧ ¬R p.1 p.2}.Finite) : MatchedHeight S := by
  obtain ⟨C,e,E,hE,h⟩ := h
  refine ⟨C,e,_,hE.union he,fun x y hs hn => h x y ?_ (fun ht => hn (.inl ht))⟩
  exact by_contra fun hr => hn (.inr ⟨hs,hr⟩)

theorem MatchedHeight.mono {R S : ℂ → ℂ → Prop} (h : MatchedHeight R)
    (he : ∀ x y, S x y → R x y) : MatchedHeight S :=
  h.finite_extra (finite_empty.subset fun _ hp => (hp.2 (he _ _ hp.1)).elim)

theorem HeightGap.On.matched {R : ℂ → ℂ → Prop} (h : HeightGap.On R) : MatchedHeight R := by
  obtain ⟨C,hC,E,hE,h⟩ := h
  obtain ⟨D,hD⟩ := HeightGap.polyHeight C hC
  exact ⟨D,2,E,hE,fun x y hr he hx hy hh _ => hD x y hx hy hh (h x y hx hy hr he)⟩

namespace MatchedHeight

open HeightGap
variable {X I Y J : Type} {u : X → I → ℂ} {A : Set X} {v : Y → J → ℂ} {B : Set Y} {f : J → I}

def Tests (u : X → I → ℂ) (A : Set X) := Covers u A (fun i j => MatchedHeight (Values u A i j))

private theorem transfer (T : Transfer u A v B f) (ht : Tests u A)
    (hh : ∀ i j, MatchedHeight (Values u A (f i) (f j)) → MatchedHeight (Values v B i j)) : Tests v B := by
  have ha {n : ℕ} {e : Fin n → J} (he : Active v B e) : Active u A (f ∘ e) :=
    ⟨fun i => T.move _ (he.1 i),fun i j hij => T.independent _ _ (he.2 i j hij)⟩
  constructor
  · intro e he
    obtain ⟨i,j,hij,h⟩ := ht.1 _ (ha he)
    exact ⟨i,j,hij,hh _ _ h⟩
  exact fun e he => (ht.2 _ (ha he)).imp (hh _ _) (hh _ _)

theorem Tests.pullback (ht : Tests u A) (h : ∀ y ∈ B, ∃ x ∈ A, ∀ i, v y i = u x (f i)) : Tests v B := by
  apply transfer (Transfer.pullback h) ht
  intro i j hg
  apply hg.mono
  rintro _ _ ⟨y,hy,rfl,rfl⟩
  obtain ⟨x,hx,he⟩ := h y hy
  exact ⟨x,hx,(he i).symm,(he j).symm⟩

theorem Tests.closure (ht : Tests u A) [TopologicalSpace Y] (g : X → Y)
    (hc : ∀ i c, IsClosed {y | v y i = c})
    (he : ∀ i j N, 0 < N → IsClosed {y | Legendre.CM.Correspondence N (v y i) (v y j)})
    (hu : ∀ x ∈ A, ∀ i, v (g x) i = u x (f i)) (hd : B ⊆ closure (g '' A))
    (hf : (B \ g '' A).Finite) : Tests v B := by
  apply transfer (Transfer.closure g hc he hu hd hf) ht
  intro i j hg
  apply hg.finite_extra
  apply (hf.image (fun y => (v y i,v y j))).subset
  rintro ⟨a,b⟩ ⟨⟨y,hy,rfl,rfl⟩,hne⟩
  refine ⟨y,⟨hy,?_⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact hne ⟨x,hx,(hu x hx i).symm,(hu x hx j).symm⟩

end MatchedHeight
end
end ZilberPink.IncidenceCount

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount DomainQuotient
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X}

theorem finite_match_of_height (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    (hr : (TriangleCusp.joint k).V.data.a Y = k) (hm : AllMoving Y) {i j : Fin k}
    (hij : i ≠ j) (h : MatchedHeight (pairValues Y i j)) : (matchedLoss Y i j).Finite := by
  obtain ⟨C,e,E,hE,h⟩ := h
  have he := hE.biUnion (fun p _ => finite_invariant_fiber hd (hm i) p.1)
  have hh := (finite_invariant_below hd ha (hm i) C e).union (finite_invariant_below hd ha (hm j) C e)
  apply (he.union ((finite_singular_below hd ha (hm i)).union hh)).subset
  rintro x ⟨hx,hm⟩
  by_cases ht : (invariant x i,invariant x j) ∈ E
  · exact .inl (mem_iUnion₂.mpr ⟨_,ht,hx.1,rfl⟩)
  by_cases hc : invariant x i ∈ Andre.singular
  · exact .inr (.inl ⟨hx,hc⟩)
  have hv := algebraic_of_match hd ha hr hij hx.1 hm
  rcases h _ _ ⟨x,hx.1,rfl,rfl⟩ ht (hv i) (hv j) hm hc with h'|h'
  · exact .inr (.inr (.inl ⟨hx,h'⟩))
  exact .inr (.inr (.inr ⟨hx,h'⟩))

variable {S : ModelObj} {I : Type} {f : I → S.X → Space twice} {D : Subvariety S.X}

theorem selected_match_tests (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hd : sdim D ≤ 1) (h : MatchedHeight.Tests (slotJ f) (D : Set S.X)) (e : Fin k → I) :
    MatchedHeight.Tests invariant ((select_regular hf e).imageClosure D : Set (power k).X) := by
  let g := select_regular hf e
  have hi {i : Fin k} (v) := closed_js (origin.slot_regular line k) (i:=i) v
  exact h.closure (f:=e) (select f e) (fun i => hi (i:=i))
    (fun i j _ hN => closed_pair (origin.slot_regular line k) hN i j)
    (fun x _ i => congrArg jInvariant (congrFun (select_values e x) i)) Subset.rfl
    (g.finite_omitted_of_image_dim D ((g.sdim_imageClosure_le D).trans hd))

theorem finite_curve_of_match_tests [Finite I] {W : WeightedVariation S.M 1}
    (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hd : sdim D ≤ 1) (h : MatchedHeight.Tests (slotJ f) (D : Set S.X)) :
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
    obtain ⟨i,j,hij,ht⟩ := (selected_match_tests hf hd h e).1 id (active_invariants hr hm)
    exact finite_triple_of_one_test hd' ha hr hm hij (.inl (finite_match_of_height hd' ha hr hm hij ht))
  intro e C hr
  have hd' := ((select_regular hf e).sdim_imageClosure_le D).trans hd
  by_cases ha : Chow.DefinedOverAlgebraics (power 4).M.chow (C : Set (power 4).X)
  swap
  · exact finite_pairs_nonarithmetic hd' hr ha
  by_cases hm : AllMoving C
  · have ht := (selected_match_tests hf hd h e).2 id (active_invariants hr hm)
    exact finite_pairs_of_test hd' ha hr hm (ht.imp
      (fun ht => .inl (finite_match_of_height hd' ha hr hm (by decide) ht))
      (fun ht => .inl (finite_match_of_height hd' ha hr hm (by decide) ht)))
  exact FixedSlots.finite_pairs hd' ha hr hm

variable {C : Subvariety (target k).X} {r : ℕ} {V : Variation S.M r}

/-- A condition on the image permits arbitrary-dimensional bases. -/
def MatchCurve (C : Subvariety (target k).X) :=
  sdim C ≤ 1 ∧ MatchedHeight.Tests tupleJ (C : Set (target k).X)

theorem MatchCurve.image {g : S.X → (target k).X} (hg : S.M.RegularInCharts (target k).M g)
    (hd : sdim (hg.imageClosure D) ≤ 1) (h : MatchedHeight.Tests (tupleJ ∘ g) (D : Set S.X)) :
    MatchCurve (hg.imageClosure D) := by
  exact ⟨hd,h.closure (f:=id) g closed_constant closed_correspondence (fun _ _ _ => rfl)
    Subset.rfl (hg.finite_omitted_of_image_dim D hd)⟩

theorem MatchCurve.finite_over (h : MatchCurve C) {Y : Subvariety (power k).X}
    (hy : (Y : Set (power k).X) ⊆ invariants k ⁻¹' (C : Set (target k).X)) :
    (optima (TriangleCusp.joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  let g := regular_invariants k
  have hY : g.imageClosure Y ≤ C := closure_minimal (image_subset_iff.mpr hy) C.isClosed
  have hh := (sdim_strictMono (target k).smooth.1).monotone hY
  rw [g.dimension_of_finite_fiberIn Y (fun x => (finite_invariants k x).subset inter_subset_right)] at hh
  apply finite_curve_of_match_tests (ordinary_decomposition k) (origin.slot_regular line k) (hh.trans h.1)
  exact h.2.pullback (f:=id) fun x hx => ⟨invariants k x,hy hx,fun i => congrFun (tupleJ_into _).symm i⟩

theorem MatchCurve.modular (h : MatchCurve C) (U : Fin k → UpperCharts S.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, jValues U x ∈ (C : Set (target k).X)) : Variation.PullbackZilberPink (A:=S) V :=
  V.pullbackZilberPink_iff.mpr (fun _ hA => finite_modular_input U hr hA (fun x _ => hc x)
    (fun x _ => (V.domain_isGreatest (whole S.X)).2 ⟨x,mem_univ _,rfl⟩) (fun _ hy _ => h.finite_over hy))

theorem MatchCurve.system (h : MatchCurve C) (U : Fin k → UpperCharts S.M)
    (hc : ∀ x, jValues U x ∈ (C : Set (target k).X)) : Variation.PullbackZilberPink (A:=S) (system U).V :=
  h.modular U (system_rank U) hc

theorem MatchCurve.proper (h : MatchCurve C) (D : StalkVariation S.M r)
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

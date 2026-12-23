import ZilberPink.Slicing.Sections
import ZilberPink.RationalCurves.Unirational

/-!
# Cut curves and finiteness of divisors on principal opens

## Parametrizing curve components of coordinate fibers

In a principal open of affine space, clearing the chart denominator
gives affine linear equations. Join two points satisfying these
equations, choosing one away from the other components of the fiber.
-/

namespace ZilberPink.Coordinates.CutCurve

open AffinePrincipal Set
noncomputable section
variable {d m : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}

private theorem chart_eq_iff (x : part p) {j : Fin (d+1)} (hj : (model p).rep x j ≠ 0)
    (i : Fin (d+1)) (a : ℂ) :
    (model p).chart j x i = a ↔ (model p).chart 0 x i = a * (model p).chart 0 x j := by
  simp only [ProjectiveModel.chart, ← mul_div_assoc, div_left_inj' (nonzero p x), div_eq_iff hj]

open PathCover.QuadraticSlice in
private theorem join_fiber {j : Fin (d+1)} {q : Fin m → Fin (d+1)} {a : Vec m}
    {x y : (obj p hp).X} (hx : x ∈ fiber (obj p hp) j q a) (hy : y ∈ fiber (obj p hp) j q a)
    (hxj : (model p).rep x j ≠ 0) (hyj : (model p).rep y j ≠ 0) :
    ∃ (P : Finset ℂ) (f : AffineLine.Space P → (obj p hp).X),
      (AffineLine.model P).RegularInCharts (obj p hp).M f ∧ x ∈ range f ∧ y ∈ range f ∧
        range f ⊆ fiber (obj p hp) j q a := by
  let u := back p x
  let v := back p y
  let b := v.val - u.val
  let c := endTerm u b v
  have hc : c = 0 := by simp [c, endTerm, b]
  refine ⟨poles u b c, mapPlane u b c, regular u b c,
    ⟨_, (mapPlane_zero u b c).trans (into_back p x)⟩,
    ⟨_, (mapPlane_one u b v).trans (into_back p y)⟩, ?_⟩
  rintro _ ⟨t, rfl⟩ ht
  have eq (i : Fin (d+1)) : (model p).chart 0 (mapPlane u b c t) i =
      (model p).chart 0 x i + AffineLine.coord t * ((model p).chart 0 y i - (model p).chart 0 x i) := by
    rw [mapPlane, chart_into]
    cases i using Fin.cases
    · simp only [Fin.cons_zero, ProjectiveModel.chart, div_self (nonzero p x), div_self (nonzero p y),
        sub_self, mul_zero, add_zero]
    rw [Fin.cons_succ]
    change vector u b c (AffineLine.coord t) _ = _
    simp only [vector, hc, smul_zero, add_zero]
    rfl
  funext i
  apply (chart_eq_iff _ ht _ _).mpr
  rw [eq, eq, (chart_eq_iff x hxj _ _).mp (congrFun (hx hxj) i),
    (chart_eq_iff y hyj _ _).mp (congrFun (hy hyj) i)]
  ring

/-- Every curve component meeting the chosen standard open is the
closure of a punctured affine line through any specified point there. -/
theorem exists_line_of_fiber {j : Fin (obj p hp).n} {q : Fin m → Fin (obj p hp).n} {a : Vec m}
    {T : Subvariety (obj p hp).X} {x : (obj p hp).X}
    (hT : T ∈ maximalMembers (inside (fiber (obj p hp) j q a))) (hd : sdim T = 1)
    (hx : x ∈ (T : Set (obj p hp).X)) (hj : (obj p hp).M.rep x j ≠ 0) :
    ∃ (P : Finset ℂ) (f : AffineLine.Space P → (obj p hp).X)
      (hf : (AffineLine.model P).RegularInCharts (obj p hp).M f),
        hf.imageClosure (whole (AffineLine.Space P)) = T ∧ x ∈ range f := by
  let B := obj p hp
  letI := B.M.noetherian
  have inc := sdim_strictMono B.smooth.1
  obtain ⟨D, hD, hn, hs⟩ := exists_component_isolation (closed_fiber B j q a) hT
  have hh : ¬ (T : Set B.X) ⊆ D ∪ {x} := by
    intro ht
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp T.isIrreducible.2 D _ hD isClosed_singleton ht with h | h
    · exact hn h
    have := inc.monotone (show T ≤ point x from h)
    rw [hd, B.point_dim x] at this
    omega
  obtain ⟨y, hy, hyj, hy'⟩ := T.isIrreducible.2 _ _ (B.M.isOpen_chartDomain j)
    (hD.union isClosed_singleton).isOpen_compl ⟨x, hx, hj⟩ (not_subset.mp hh)
  obtain ⟨P, f, hf, hfx, hfy, hsub⟩ := join_fiber (hT.1 hx) (hT.1 hy) hj hyj
  let Z := hf.imageClosure (whole (AffineLine.Space P))
  have he : (Z : Set B.X) = closure (range f) := by
    change closure (f '' univ) = _
    rw [image_univ]
  have hxZ : x ∈ (Z : Set B.X) := he.symm.subset (subset_closure hfx)
  have hyZ : y ∈ (Z : Set B.X) := he.symm.subset (subset_closure hfy)
  have hl : Z ≤ T := by
    have h := he.subset.trans (closure_minimal (hsub.trans hs) (T.isClosed.union hD))
    exact (isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2 T D T.isClosed hD h).resolve_right
      (fun ht => hy' (.inl (ht hyZ)))
  refine ⟨P, f, hf, hl.eq_or_lt.resolve_right fun hlt => ?_, hfx⟩
  have hz : point x < Z := lt_iff_le_not_ge.mpr
    ⟨singleton_subset_iff.mpr hxZ, fun h => hy' (.inr (h hyZ))⟩
  have h₁ := inc hz
  have h₂ := inc hlt
  rw [B.point_dim] at h₁
  omega

end
end ZilberPink.Coordinates.CutCurve

/-!
## From punctured lines to divisors on a principal open

A dominant line in a curve can omit finitely many points. Keeping
those points in the bound avoids a surjectivity assumption.
-/

namespace ZilberPink.Coordinates.Variation

open Set Slicing AffineLine
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r}

theorem FiniteOnLines.pullback (h : FiniteOnLines (S := B) V)
    {A : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) :
    FiniteOnLines (S := A) (V.pullback hf) := by
  intro P g hg
  rw [V.pullback_comp_eq (T := B) (B := A) (A := LineProduct.base P) hf hg (hf.comp hg) rfl]
  exact h P _ (hf.comp hg)

theorem FiniteOnLines.finite_on_curve (h : FiniteOnLines (S := B) V)
    {T : Subvariety B.X} (hd : sdim T ≤ 1)
    {P : Finset ℂ} {f : Space P → B.X} (hf : (model P).RegularInCharts B.M f)
    (ht : hf.imageClosure (whole (Space P)) = T) :
    {x ∈ (T : Set B.X) | V.pointOrbitRank x + 2 ≤ V.data.a T}.Finite := by
  have he := hf.finite_omitted_of_image_dim (whole (Space P)) (ht.symm ▸ hd)
  rw [ht] at he
  have hs := ((V.pullback hf).finiteOptima_iff_loss_two (B := LineProduct.base P)
    (sdim_whole P).le).mp (h P f hf)
  refine ((hs.image f).union he).subset ?_
  rintro x ⟨hx, ha⟩
  by_cases hp : x ∈ f '' (whole (Space P) : Set (Space P))
  · obtain ⟨y, _, rfl⟩ := hp
    refine .inl ⟨y, ?_, rfl⟩
    change (V.pullback hf).pointOrbitRank y + 2 ≤ (V.pullback hf).data.a (whole (Space P))
    rwa [V.pullback_pointOrbitRank, (V.pullback_ranks hf B.smooth _).2, ht]
  exact .inr ⟨hx, hp⟩

/-- Finiteness of the loss-two points of each cut curve suffices.
There is no uniformity requirement across the curves. -/
theorem finite_divisors_of_cuts (V : Variation B.M r)
    (h : ∀ T, Cut B T → V.data.a T = V.data.a (whole B.X) →
      {x ∈ (T : Set B.X) | V.pointOrbitRank x + 2 ≤ V.data.a T}.Finite) :
    (lossTwo (B := B) V).Finite := by
  obtain ⟨F, hf, hF, f, hi, hs⟩ := exists_sections (B := B) V
  have ht := hf.biUnion fun T hT => h T (hF T hT).1 (hF T hT).2
  apply Set.Finite.of_finite_image (f := f) _ (hi.mono (lossTwo_subset V))
  refine ht.subset ?_
  rintro x ⟨Z, hz, rfl⟩
  have hw := lossTwo_subset V hz
  obtain ⟨hx, hv⟩ := hs Z hw
  obtain ⟨T, hT, hx⟩ := mem_iUnion₂.mp hx
  refine mem_iUnion₂.mpr ⟨T, hT, hx, ?_⟩
  rw [hv.rank hw, (hF T hT).2]
  exact hz.2

open AffinePrincipal in
theorem FiniteOnLines.principal_divisors {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {W : Variation (obj p hp).M r} (h : FiniteOnLines (S := obj p hp) W) :
    (lossTwo (B := obj p hp) W).Finite := by
  apply finite_divisors_of_cuts (B := obj p hp) W
  rintro T ⟨hd, m, j, q, a, ht, x, hx, hj⟩ _
  obtain ⟨P, f, hf, he, _⟩ := CutCurve.exists_line_of_fiber ht hd hx hj
  exact h.finite_on_curve hd.le hf he

end
end ZilberPink.Coordinates.Variation

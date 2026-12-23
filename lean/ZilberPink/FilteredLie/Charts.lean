import ZilberPink.Recenter.Descent
import ZilberPink.FilteredLie.Transitions

/-!
# Rational presentations of local charts and their comparisons
-/

/-!
## Arithmetic Lie atlas data in absolute affine coordinates

Pull back the arithmetic patch to the chart obtained by translating
the affine coordinates. Its first projective coordinate is constant,
so the remaining connection coefficients give the complete connection
in the atlas frame.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Matrix Filter PlaneVariation
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}

private theorem shift_chart (x : part p) :
    (model p).chart 0 ∘ shift x =ᶠ[𝓝 0] fun t => Fin.cons 1 ((back p x).val + t) := by
  filter_upwards [back_shift x] with t ht
  rw [← ht, ← chart_into, into_back]
  rfl

private theorem shift_derivative (x : part p) :
    ∀ᶠ t in 𝓝 0, ∀ v, fderiv ℂ ((model p).chart 0 ∘ shift x) t v = Fin.cons 0 v := by
  let f : Vec d → Vec d := fun t => (back p x).val + t
  let w : Vec d → Vec (d+1) := fun t => Fin.cons 1 (f t)
  filter_upwards [(shift_chart x).eventually_nhds] with t ht v
  have he : (model p).chart 0 ∘ shift x =ᶠ[𝓝 t] w := ht
  have hf : AnalyticAt ℂ f t := analyticAt_const.add analyticAt_id
  have hw : AnalyticAt ℂ w t := analyticAt_pi_iff.mpr fun i =>
    Fin.cases analyticAt_const (fun j => analyticAt_pi_iff.mp hf j) i
  rw [he.fderiv_eq]
  funext i
  have h (k) := (DFunLike.congr_fun (fderiv_apply hw.differentiableAt k) v).symm
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [w, Fin.cons_zero, fderiv_const_apply, ContinuousLinearMap.zero_apply] using h 0
  have hd := (h j.succ).trans (DFunLike.congr_fun (fderiv_apply hf.differentiableAt j) v)
  change fderiv ℂ w t v j.succ = fderiv ℂ f t v j at hd
  rw [show fderiv ℂ f t = ContinuousLinearMap.id ℂ _ by unfold f; rw [fderiv_const_add, fderiv_fun_id]] at hd
  exact hd

private def shiftPlot (x : (obj p hp).X) : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x d where
  j := (0 : Fin (d+1))
  g := shift x
  q := fun w => Fin.tail w - (back p x).val
  plot := plot_shift x
  center := shift_zero x
  lands := .of_forall fun _ => Set.mem_univ _
  analytic := by
    change AnalyticAt ℂ (fun w : Vec (d+1) => Fin.tail w - (back p x).val) ((model p).chart 0 x)
    exact (analyticAt_pi_iff.mpr fun i : Fin d =>
      analyticAt_pi_iff.mp analyticAt_id i.succ).sub analyticAt_const
  origin := sub_self _
  recovers := by
    apply (near_iff_shift x _).mpr
    filter_upwards [back_shift x] with t ht _
    refine ⟨nonzero p _, ?_⟩
    change shift x ((back p (shift x t)).val - (back p x).val) = _
    rw [ht, add_sub_cancel_left]
  chart := .of_forall fun _ => nonzero p _
  immersed := by
    intro u v h
    change fderiv ℂ ((model p).chart 0 ∘ shift x) 0 u =
      fderiv ℂ ((model p).chart 0 ∘ shift x) 0 v at h
    simp only [(shift_derivative x).self_of_nhds] at h
    exact congrArg Fin.tail h

private theorem shift_regular {x : part p} {f : Vec d → ℂ}
    (hf : RegularOverAlgebraics ((model p).chart 0 ∘ shift x) f) :
    RegularOverAlgebraics (fun t => (back p x).val + t) f := by
  let g := fun t => (back p x).val + t
  apply hf.pullback (p := id) (continuousAt_const.add continuousAt_id) tendsto_id
  intro i
  have hi : RegularOverAlgebraics g (fun t => (Fin.cons 1 (g t) : Vec (d+1)) i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using RegularOverAlgebraics.integerConstant (g := g) 1
    exact ⟨MvPolynomial.X j, 1, .of_forall fun _ => by simp⟩
  exact hi.congr ((shift_chart x).symm.mono fun _ ht => congrFun ht i)

private theorem shift_connection {V : Variation (obj p hp).M r} {x : (obj p hp).X}
    (D : V.ArithmeticPatch (shiftPlot x)) {F : Vec d → Mat r}
    (ha : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (he : ∀ᶠ t in 𝓝 0, D.c t * F t = 1) (k : Fin d) :
    ∀ᶠ t in 𝓝 0, D.c t * derivativeAt F t (Pi.single k 1) = D.deRham.Γ t k.succ := by
  have hdiff (G : Vec d → Mat r) (h : ∀ i j, AnalyticAt ℂ (fun t => G t i j) 0) :
      ∀ᶠ t in 𝓝 0, ∀ i j, DifferentiableAt ℂ (fun s => G s i j) t :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (h i j).eventually_analyticAt.mono fun _ h => h.differentiableAt
  filter_upwards [he.eventually_nhds, D.deRham.horizontal, shift_derivative x,
    hdiff _ D.analytic, hdiff _ ha] with t ht hh hw hc hf
  let v : Vec d := Pi.single k 1
  have hv : derivativeAt D.c t v = -(D.deRham.Γ t k.succ * D.c t) := by
    specialize hh v
    change derivativeAt D.c t v =
      -((∑ i : Fin (d+1), fderiv ℂ ((model p).chart 0 ∘ shift x) t v i • D.deRham.Γ t i) * D.c t) at hh
    rw [hw, Fin.sum_univ_succ] at hh
    simpa [v, Pi.single_apply, ite_smul] using hh
  have hz : derivativeAt (fun _ : Vec d => (1 : Mat r)) t v = 0 := by
    ext i j
    change fderiv ℂ (fun _ : Vec d => (1 : Mat r) i j) t v = 0
    simp
  rw [← derivativeAt_congr ht, derivativeAt_mul hc hf, hv, neg_mul, mul_assoc,
    ht.self_of_nhds, mul_one, ← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

/-- The de Rham flag, bracket and connection are regular over the
algebraic numbers in the original affine coordinates, even when the
center is transcendental. -/
theorem ArithmeticLieAtlas.affine_data {V : Variation (obj p hp).M r} {J : Operation r}
    (T : ArithmeticLieAtlas (hp := hp) V J) (x : (obj p hp).X) :
    let a := (back p x).val
    let A := fun t => T.A x (t - a)
    ∃ B : Vec d → Mat r, (B a).det ≠ 0 ∧
      (∀ᶠ t in 𝓝 a, ∀ q, step V.label (A t * B t) q = step V.label (V.H x (shift x (t - a))) q) ∧
      (∀ i j, RegularOverAlgebraics (fun u => a + u) (fun u => B (a + u) i j)) ∧
      (∀ i j k, RegularOverAlgebraics (fun u => a + u)
        (fun u => ((A (a + u))⁻¹ * J ((A (a + u)).col i) * A (a + u)) j k)) ∧
      (∀ i j k, RegularOverAlgebraics (fun u => a + u)
        (fun u => ((A (a + u))⁻¹ * derivativeAt A (a + u) (Pi.single i 1)) j k)) := by
  intro a A
  obtain ⟨D, hi, hb, hc⟩ := T.patch x d (shiftPlot x)
  have hA : (fun u => A (a + u)) = T.A x := by simp only [A, add_sub_cancel_left]
  have hF := (T.frame x x (T.center x)).2
  simp only [difference, sub_self] at hF
  have hn := (analytic_det_frame hF.2).continuousAt.eventually_ne hF.1
  have he : ∀ᶠ u in 𝓝 0, D.c u = (T.A x u)⁻¹ := by
    filter_upwards [back_shift x] with u hu
    rw [hc]
    change (T.A x ((back p (shift x u)).val - (back p x).val))⁻¹ = _
    rw [hu, add_sub_cancel_left]
  have he' : ∀ᶠ u in 𝓝 0, D.c u * T.A x u = 1 := by
    filter_upwards [he, hn] with u hu hu'
    rw [hu, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu')]
  let B := fun t => D.c (t - a) * D.S (t - a)
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [B, sub_self, det_mul]
    exact mul_ne_zero D.invertible D.frame.flags.self_of_nhds.1
  · have ht : Tendsto (fun t : Vec d => t - a) (𝓝 a) (𝓝 0) := by
      simpa only [sub_self] using (continuous_sub_right a).tendsto a
    filter_upwards [ht.eventually he', ht.eventually D.frame.flags] with t heq hs q
    change step V.label (T.A x (t - a) * (D.c (t - a) * D.S (t - a))) q = _
    rw [← mul_assoc, mul_eq_one_comm.mp heq, one_mul]
    have hh := hs.2 q
    rw [hi] at hh
    exact hh
  · intro i j
    simp only [B, add_sub_cancel_left]
    exact shift_regular (D.deRham.flagRegular i j)
  · intro i j k
    apply (shift_regular (hb i j k)).congr
    filter_upwards [he, hn] with u hu hu'
    rw [hu, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu'), congrFun hA u]
  intro i j k
  apply (shift_regular (D.deRham.connectionRegular i.succ j k)).congr
  filter_upwards [he, shift_connection D hF.2 he' i] with u hu hK
  rw [← hK, hu, congrFun hA u, ← derivativeAt_shift, hA]

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Local rational presentations of a filtered Lie atlas

A common denominator gives one chart for the flag, connection and
bracket. The product of this denominator and the determinant of the
flag numerator cuts out the complement of the domain.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal Filter Matrix FlagJets FlagJets.Recenter PlaneVariation
open scoped Topology
noncomputable section
variable {d r : ℕ}

/-- Every chart domain is a principal open over the algebraic numbers. -/
theorem Chart.domain_principal (B : Chart d r) :
    ∃ q : Poly d, ∀ z, z ∈ B.domain ↔ ev z q ≠ 0 := by
  let N : Matrix (Fin r) (Fin r) (Poly d) := fun i j => B.num (.inl (), i, j)
  refine ⟨B.den * N.det, fun z => ?_⟩
  change ev z B.den ≠ 0 ∧ (B.S z).det ≠ 0 ↔ _
  rw [map_mul, mul_ne_zero_iff]
  refine and_congr_right fun h => ?_
  have he : (ev z).mapMatrix N = ev z B.den • B.S z := by
    ext i j
    change ev z (N i j) = ev z B.den * (ev z (N i j) / ev z B.den)
    exact (mul_div_cancel₀ _ h).symm
  rw [RingHom.map_det, he, det_smul, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ h)]

variable {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r} {J : Operation r}

/-- In a classical neighborhood of any center, one arithmetic
chart presents the variation in the given atlas frame. -/
theorem exists_presented (T : ArithmeticLieAtlas (hp := hp) V J) (x : (obj p hp).X) :
    ∃ B : Chart d r, ∀ᶠ z in 𝓝 (back p x).val, PresentedAt V.label J
      (fun z => V.H x (shift x (z - (back p x).val))) (fun z => T.A x (z - (back p x).val)) B z := by
  let a := (back p x).val
  let A := fun z => T.A x (z - a)
  obtain ⟨S, hs, hflag, hS, hJ, hK⟩ := T.affine_data x
  let f : Vec d → Slots d r → ℂ := fun z ⟨l, i, j⟩ =>
    match l with
    | .inl _ => S z i j
    | .inr (.inl m) => ((A z)⁻¹ * derivativeAt A z (Pi.single m 1)) i j
    | .inr (.inr k) => ((A z)⁻¹ * J ((A z).col k) * A z) i j
  have hf : ∀ l, RegularOverAlgebraics (fun t => a + t) (fun t => f (a + t) l) := by
    rintro ⟨_ | (m | k), i, j⟩
    · exact hS i j
    · exact hK m i j
    · exact hJ k i j
  obtain ⟨F, hn, he⟩ := Fractions.of_germ hf
  let B : Chart d r := ⟨F⟩
  have hBS : B.S =ᶠ[𝓝 a] S :=
    he.mono fun _ h => funext fun i => funext fun j => (congrFun h (.inl (), i, j)).symm
  have hmem : a ∈ B.domain := ⟨hn, by rw [hBS.self_of_nhds]; exact hs⟩
  obtain ⟨q, hq⟩ := B.domain_principal
  have hdom := (analytic_eval q a).continuousAt.eventually_ne ((hq a).mp hmem)
  have ha := (T.frame x x (T.center x)).2
  simp only [difference, sub_self] at ha
  have hA (i j) : AnalyticAt ℂ (fun z => A z i j) a :=
    (ha.2 i j).comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self a)
  have hdet : (A a).det ≠ 0 := by simpa only [A, sub_self] using ha.1
  have had : AnalyticAt ℂ (fun z => (A z).det) a :=
    (analytic_det_frame ha.2).comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self a)
  refine ⟨B, ?_⟩
  filter_upwards [hdom, eventually_all.mpr fun i => eventually_all.mpr fun j => (hA i j).eventually_analyticAt,
    had.continuousAt.eventually_ne hdet, hflag, hBS, he]
    with z hz ha' hn' hflag' hS' he'
  refine ⟨(hq z).mpr hz, ha', hn', by rwa [hS'], ?_, ?_⟩
  · apply (bracket_columns _ _ _ _).mpr
    intro k
    have hk : B.Jcol z k = (A z)⁻¹ * J ((A z).col k) * A z :=
      funext fun i => funext fun j => (congrFun he' (.inr (.inr k), i, j)).symm
    change J ((A z).col k) * A z = A z * B.Jcol z k
    rw [hk, mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn')]
  intro m
  have hm : B.K z m = (A z)⁻¹ * derivativeAt A z (Pi.single m 1) :=
    funext fun i => funext fun j => (congrFun he' (.inr (.inl m), i, j)).symm
  change derivativeAt A z (Pi.single m 1) = A z * B.K z m
  rw [hm, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn')]

end
end ZilberPink.Coordinates.Descent

/-!
## Analytic neighborhoods in absolute affine coordinates
-/

namespace ZilberPink.Coordinates.Descent
open Filter Matrix AffinePrincipal PlaneVariation FlagJets FlagJets.Recenter
open scoped Topology
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {J : Operation r}

abbrev coord (x : part p) := (back p x).val
abbrev pointAt (x : part p) (z : Vec d) := shift x (z - coord x)

theorem pointAt_coord (x y : part p) : pointAt x (coord y) = y := by
  have h : MvPolynomial.eval (coord y) p ≠ 0 := (back p y).property
  simp only [pointAt, shift, coord, add_sub_cancel, dif_pos h]
  exact into_back p y

theorem near_affine (x : part p) (P : part p → Prop) :
    (model p).Near x P ↔ ∀ᶠ z in 𝓝 (coord x), P (pointAt x z) := by
  rw [near_iff_shift]
  constructor
  · intro h
    have ht : Tendsto (fun z : Vec d => z - coord x) (𝓝 (coord x)) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const : Continuous (fun z : Vec d => z-coord x)).tendsto (coord x)
    exact ht.eventually h
  intro h
  have ht : Tendsto (fun t : Vec d => coord x + t) (𝓝 0) (𝓝 (coord x)) := by
    simpa using (continuous_const_add (coord x)).tendsto 0
  filter_upwards [ht.eventually h] with t he
  simpa only [pointAt, add_sub_cancel_left] using he

theorem coord_near (x y : part p) : ∀ᶠ z in 𝓝 (coord y), coord (pointAt x z) = z := by
  have hy : MvPolynomial.eval (coord y) p ≠ 0 := (back p y).property
  filter_upwards [p.continuous_eval.continuousAt.eventually_ne hy] with z hz
  simp only [coord, pointAt, shift, add_sub_cancel, dif_pos hz, back_into]

theorem pointAt_near (x y : part p) : pointAt x =ᶠ[𝓝 (coord y)] pointAt y := by
  filter_upwards [coord_near y y] with z hz
  exact (congrArg (pointAt x) hz.symm).trans (pointAt_coord x _)

abbrev localFrame (T : ArithmeticLieAtlas (hp := hp) V J) (x : part p) (z : Vec d) :=
  T.A x (z-coord x)

structure LocalCharts (T : ArithmeticLieAtlas (hp := hp) V J) where
  B : part p → Chart d r
  near : ∀ x, ∀ᶠ z in 𝓝 (coord x),
    PresentedAt V.label J (fun z => V.H x (pointAt x z)) (localFrame T x) (B x) z

namespace LocalCharts
variable {T : ArithmeticLieAtlas (hp := hp) V J} (C : LocalCharts T)

def overlap (x y : part p) : Prop :=
  y ∈ T.U x ∧ y ∈ V.connectedPatch x ∧
    ∀ᶠ z in 𝓝 (coord y),
      PresentedAt V.label J (fun z => V.H x (pointAt x z)) (localFrame T x) (C.B x) z

theorem overlap_near (x : part p) : (model p).Near x (C.overlap x) := by
  refine ((T.isOpen x x (T.center x)).and ((V.open_connectedPatch (obj p hp).smooth x x
    (V.mem_connectedPatch x)).and ?_))
  apply (near_affine x _).mpr
  filter_upwards [(C.near x).eventually_nhds, coord_near x x] with z he ht
  rwa [ht]

theorem overlap_germ {x y : part p} (h : C.overlap x y) :
    ∃ F : Fractions d (Fin r × Fin r), ev (coord y) F.den ≠ 0 ∧
      ∀ᶠ z in 𝓝 (coord y), ∀ i j, F.eval z (i, j) =
        ((localFrame T x z)⁻¹ * (mark V x y y * localFrame T y z)) i j := by
  let f := fun z (i : Fin r × Fin r) => frameChange V T.A x y (pointAt y z) i.1 i.2
  have hf (i) : RegularOverAlgebraics (fun u => coord y+u) (fun u => f (coord y+u) i) := by
    simpa only [f, pointAt, add_sub_cancel_left] using T.change x y y h.1 (T.center y) i.1 i.2
  obtain ⟨F, hn, he⟩ := Fractions.of_germ hf
  have hz := (near_affine y _).mp (V.locallyConstant x y y (V.connectedPatch_subset x h.2.1) (V.covers y))
  refine ⟨F, hn, ?_⟩
  filter_upwards [he, coord_near y y, hz] with z he hu hz i j
  rw [← he]
  unfold f frameChange localFrame mark difference
  rw [hz, show (back p (pointAt y z)).val = z from hu, mul_assoc]

theorem overlap_mark {x y : part p} (h : C.overlap x y) (hJ : J.Flat V) :
    MapsBracket J J (mark V x y y) ∧
      ∀ᶠ z in 𝓝 (coord y), ∀ q,
        step V.label (mark V x y y * V.H y (pointAt y z)) q = step V.label (V.H x (pointAt x z)) q := by
  have hx := V.connectedPatch_subset x h.2.1
  have hy := V.covers y
  obtain ⟨γ, he⟩ := V.exists_transition_path h.2.1 (V.mem_connectedPatch y)
  have hb := hJ γ
  rw [he] at hb
  refine ⟨hb, ?_⟩
  filter_upwards [(near_affine y _).mp (V.locallyConstant x y y hx hy),
    (near_affine y _).mp (V.openPatch x y hx), (near_affine y _).mp (V.openPatch y y hy), pointAt_near x y]
    with z h₁ h₂ h₃ he q
  have ht : mark V x y y = (V.transition h₂ h₃).l :=
    congrArg (fun A => A.map (Int.castRingHom ℂ)) h₁.symm
  rw [ht, he, step_mul]
  exact V.transition_step h₂ h₃ q

end LocalCharts

end
end ZilberPink.Coordinates.Descent

/-!
## Finite covers and propagation on a principal affine open

The chart domains pull back to Zariski opens. Noetherianity gives a
finite subcover, while classical connectedness propagates an
equivalence relation from analytic neighborhoods.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal Set
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d}

/-- Pull back an arithmetic chart domain to the Zariski topology of
the principal open. -/
theorem Chart.isOpen_domain_back (B : Chart d r) :
    IsOpen {x : part p | (back p x).val ∈ B.domain} := by
  obtain ⟨q, hq⟩ := B.domain_principal
  let Q := MvPolynomial.map (algebraMap _ ℂ) q
  have he (x : part p) : MvPolynomial.eval (back p x).val Q = ev (back p x).val q :=
    MvPolynomial.eval_map _ _ _
  have h := (model p).isClosed_chart_equation 0 (MvPolynomial.rename Fin.succ Q)
  simp only [MvPolynomial.eval_rename] at h
  change IsClosed {x : part p | (model p).rep x 0 ≠ 0 → MvPolynomial.eval (back p x).val Q = 0} at h
  simp only [nonzero p, ne_eq, not_false_eq_true, true_implies, he] at h
  simp only [hq]
  exact h.isOpen_compl

theorem finite_cover {C : part p → Chart d r} (h : ∀ x, (back p x).val ∈ (C x).domain) :
    ∃ I : Finset (part p), ∀ y : part p, ∃ x ∈ I, (back p y).val ∈ (C x).domain := by
  letI := (model p).noetherian
  let U := fun x => {y : part p | (back p y).val ∈ (C x).domain}
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover U
    (fun x => (C x).isOpen_domain_back) (fun x _ => mem_iUnion.mpr ⟨x, h x⟩)
  refine ⟨I, fun y => ?_⟩
  obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp (hI (mem_univ y))
  exact ⟨i, hi, hy⟩

theorem relation_of_near (hp : p ≠ 0) {R : part p → part p → Prop} (hre : Equivalence R)
    (hn : ∀ x, (model p).Near x (R x)) : ∀ x y, R x y := by
  letI := (E d).irreducible_openPart (open_part p) (nonempty_part p hp)
  intro x y
  have h := (model p).classicallyConnected.paths R
    (fun z => (hn z).mono fun _ h => ⟨h, hre.symm h⟩) x y
  induction h with
  | refl => exact hre.refl x
  | tail _ h ih => exact hre.trans ih h

end
end ZilberPink.Coordinates.Descent

/-!
## Comparing arbitrary rational charts

The changes of the analytic atlas are germs of rational matrices.
Being joined by a horizontal filtered Lie gauge over the function
field is an equivalence relation. It holds locally everywhere
and hence throughout the connected base.
-/

namespace ZilberPink.Coordinates.Descent
open Filter Matrix AffinePrincipal PlaneVariation FlagJets.Recenter
open scoped Topology
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {J : Operation r}
    {T : ArithmeticLieAtlas (hp := hp) V J}

theorem exists_charts (T : ArithmeticLieAtlas (hp := hp) V J) : Nonempty (LocalCharts T) := by
  choose B hB using exists_presented T
  exact ⟨⟨B, hB⟩⟩

namespace LocalCharts
variable (C : LocalCharts T)

theorem center (x : part p) : coord x ∈ (C.B x).domain := (C.near x).self_of_nhds.mem

/-- A prescribed local transition gives a horizontal gauge on the
function field with the given value at the second center. -/
theorem adjacent (hJ : J.Flat V) {x y : part p} (h : C.overlap x y) :
    ∃ F : MatrixFractions d r, Gauge V.label (C.B x) (C.B y) F.matrix ∧
      ev (coord y) F.den ≠ 0 ∧
      localFrame T x (coord y) * F.matrix (coord y) =
        mark V x y y * localFrame T y (coord y) := by
  obtain ⟨F, hn, he⟩ := C.overlap_germ h
  let e := V.transition (V.connectedPatch_subset x h.2.1) (V.covers y)
  obtain ⟨hb, hstep⟩ := C.overlap_mark h hJ
  let X := fun z => (localFrame T x z)⁻¹ * (e.l * localFrame T y z)
  have he' : X =ᶠ[𝓝 (coord y)] F.matrix := he.mono fun _ he => Matrix.ext fun i j => (he i j).symm
  have hloc : ∀ᶠ z in 𝓝 (coord y), GaugeAt V.label (C.B x) (C.B y) F.matrix z := by
    filter_upwards [h.2.2, C.near y, hstep, he'.eventually_nhds] with z hx hy hs he
    exact (GaugeAt.of_presented hx (hy.remark e hb hs)).congr he
  have hx := h.2.2.self_of_nhds
  refine ⟨F, Gauge.of_germ F.matrix_rational (F.matrix_analyticAt hn) hx.mem (C.center y) hloc, hn, ?_⟩
  rw [← he'.self_of_nhds]
  exact mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hx.det)

/-- The two analytic neighborhoods need not intersect. -/
theorem transitions (hJ : J.Flat V) (x y : part p) : Nonempty (Transition V.label (C.B x) (C.B y)) := by
  let R := fun x y => ∃ F, Gauge V.label (C.B x) (C.B y) F
  have he : Equivalence R :=
    ⟨fun x => ⟨_, Gauge.one _ (C.B x)⟩, fun ⟨_, h⟩ => ⟨_, h.inv⟩,
      fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩⟩
  have hnear (x : part p) : (model p).Near x (R x) := by
    refine (C.overlap_near x).mono ?_
    intro y hy
    obtain ⟨F, hF, _⟩ := C.adjacent hJ hy
    exact ⟨F.matrix, hF⟩
  obtain ⟨F, hF⟩ := relation_of_near hp he hnear x y
  obtain ⟨E, _⟩ := hF.extend
  exact ⟨E⟩

end LocalCharts

end
end ZilberPink.Coordinates.Descent

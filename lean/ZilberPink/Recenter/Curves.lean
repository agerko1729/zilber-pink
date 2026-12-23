import ZilberPink.Recenter.Transfer
import ZilberPink.FrameConjugateInverse
import ZilberPink.Recenter.Split

/-!
# An arithmetic connection on one curve and comparison on the base
-/

/-!
## Returning from conjugate jets to an arithmetic Lie connection

Comparing normalized Taylor coefficients makes a horizontal
comparison germ. To continue it as a single-valued comparison
we require the moving adjoint to have no invisible simple factor.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Matrix Filter PlaneVariation Fuchsian FilteredLine
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {n : ℕ} {V : Variation (AffineLine.model P) n} {z : AffineLine.Space P}
    (D : V.MonodromySplit (AffineLine.smooth P) z)
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ

/-- Arbitrary conjugate adapted bases are allowed at the center.
Only the operation and directional jets need to match. -/
theorem connection_of_charts (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hz : IsAlgebraic ℚ (AffineLine.coord z)) (hr : D.flatIdeal = ⊥)
    (h : ∀ σ : ArithmeticAut, ∃ (C B : Mat D.s) (F G : ℂ → Mat D.s),
      Chart U z (fun t => line P (AffineLine.coord z+t)) C F ∧
      Chart U z (fun t => line P (AffineLine.coord z+t)) B G ∧
      Intertwines σ J J (B * (C.map σ)⁻¹) ∧
      ∀ i j k, σ (iteratedDeriv k (fun t => F t i j) 0) = iteratedDeriv k (fun t => G t i j) 0) :
    ArithmeticConnection U := by
  obtain ⟨H, ha⟩ := (U).exists_adapted_global (line_curve P)
  have ht := presents_operationData D H ha
  have hx := AffineLine.coord_notMem z
  refine (arithmetic_iff_connection D hp).mp ((ht.local_arithmetic_iff hp hx (ht.rigidAt hr)).mpr ?_)
  intro σ
  obtain ⟨C, B, F, G, hf, hg, hi, hj⟩ := h σ
  have hh := (chart_germ H H ha ha rfl D.flat_bracket D.flat_bracket hx hx hz
    (by rwa [line_coord]) (by rwa [line_coord]) hi).mp hj
  obtain ⟨L, T, _, hh⟩ := hh
  exact ⟨T (AffineLine.coord z), T, L, rfl, hh.mono fun _ hu => hu.symm⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Arithmetic parameters on a regular curve

Two local coordinate fractions are compared by cross multiplication
on infinitely many algebraic parameters. This proves coefficientwise
conjugacy at any pair of conjugate centers without treating a field
automorphism of ℂ as a continuous map.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal PlaneVariation FrameConjugate Filter Set
open AffineLine (Space coord)
open scoped Topology
noncomputable section

variable {d : ℕ} {p : PrimeChart.Pol d} {P : Finset ℂ}
    {f : Space P → part p} (hf : (AffineLine.model P).RegularInCharts (model p) f)

private theorem coordinate_fraction (hf : (AffineLine.model P).RegularInCharts (model p) f)
    (c : Space P) (i : Fin d) :
    ∃ (E : Set ℂ) (A B : Polynomial ℂ), E.Finite ∧ coord c ∉ E ∧ ∀ t ∉ E,
      t ∉ P ∧ B.eval t ≠ 0 ∧ (back p (f (line P t))).val i = A.eval t / B.eval t := by
  let h : PrimeChart.Pol 2 →+* Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]
  have hh t : (Polynomial.evalRingHom t).comp h = MvPolynomial.eval ![1, t] := by
    ext a <;> simp [h]
    fin_cases a <;> simp
  have he t q : (h q).eval t = MvPolynomial.eval ![1, t] q := DFunLike.congr_fun (hh t) q
  obtain ⟨U, j, F, D, ho, hc, hr⟩ := hf.source_chart (i := 0) (x := c) (by simp)
  have hu : Uᶜ.Finite := (CofiniteTopology.isClosed_iff.mp ho.isClosed_compl).resolve_left
    (fun e => (show c ∈ Uᶜ from e.symm ▸ mem_univ c) hc)
  let E := (P : Set ℂ) ∪ coord '' Uᶜ
  have hc' : coord c ∉ E := by
    rintro (h₁ | ⟨y, hy, he⟩)
    · exact AffineLine.coord_notMem c h₁
    exact hy (AffineLine.coord_injective he ▸ hc)
  refine ⟨E, h (F i.succ * D 0), h (D i.succ * F 0), P.finite_toSet.union (hu.image _), hc',
    fun t ht => ?_⟩
  have ht' : t ∉ P := fun h => ht (.inl h)
  let x := line P t
  have hx : x ∈ U := by_contra fun e => ht (.inr ⟨x, e, coord_line ht'⟩)
  obtain ⟨_, hj, hr⟩ := hr x hx
  obtain ⟨h₀, he₀⟩ := hr 0
  obtain ⟨hi, hei⟩ := hr i.succ
  have hn : (model p).chart j (f x) 0 ≠ 0 := div_ne_zero (nonzero p _) hj
  have hn' : MvPolynomial.eval ((AffineLine.model P).chart 0 x) (F 0) ≠ 0 :=
    fun e => hn (by rw [he₀, e, zero_div])
  have hval : (back p (f x)).val i = (model p).chart j (f x) i.succ / (model p).chart j (f x) 0 :=
    (div_div_div_cancel_right₀ hj _ _).symm
  have hc₀ : (AffineLine.model P).chart 0 x = ![1, t] := by rw [AffineLine.chart_zero, coord_line ht']
  rw [he, he, ← hc₀, map_mul, map_mul, hval, he₀, hei]
  exact ⟨ht', mul_ne_zero hi hn', by field_simp⟩

/-- Algebraicity is tested at algebraic parameters only. -/
def AlgebraicValues (f : Space P → part p) : Prop :=
  ∀ c, IsAlgebraic ℚ (coord c) → ∀ i, IsAlgebraic ℚ ((back p (f c)).val i)

private theorem related_eval (σ : ArithmeticAut) (x : ℂ) (n : ℕ) (q : Polynomial ℂ) :
    Related σ.toRingEquiv n (fun t => q.eval (x+t)) (fun t => (q.map σ.toRingHom).eval (σ x+t)) := by
  have h : Related σ.toRingEquiv n (fun t => x+t) (fun t => σ x+t) :=
    (Related.const x).add Related.id
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simpa using ha.add hb
  | monomial k a => simpa using (Related.const (σ := σ.toRingEquiv) (n := n) a).mul (h.pow k)

include hf in
private theorem parameter_related (ha : AlgebraicValues f) (σ : ArithmeticAut) (c z : Space P)
    (hz : coord z = σ (coord c)) (i : Fin d) (n : ℕ) :
    Related σ.toRingEquiv n (fun t => (back p (f (line P (coord c+t)))).val i)
      (fun t => (back p (f (line P (coord z+t)))).val i) := by
  obtain ⟨E, A, B, hE, hc, he⟩ := coordinate_fraction hf c i
  obtain ⟨G, C, D, hG, hz', hg⟩ := coordinate_fraction hf z i
  let A' := A.map σ.toRingHom
  let B' := B.map σ.toRingHom
  have ev (q : Polynomial ℂ) (t : ℂ) : (q.map σ.toRingHom).eval (σ t) = σ (q.eval t) :=
    Polynomial.eval_map_apply (p := q) σ.toRingHom t
  have hid : A' * D = C * B' := by
    have hi : {t : ℂ | IsAlgebraic ℚ t}.Infinite :=
      (infinite_range_of_injective (show Function.Injective (fun k : ℕ => (k:ℂ)) from Nat.cast_injective)).mono
        (by rintro _ ⟨k, rfl⟩; exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).natCast_mem k))
    apply Polynomial.eq_of_infinite_eval_eq
    intro hfin
    apply hi
    refine ((hE.union hG).union hfin).subset fun t ht => ?_
    by_cases hu : t ∈ E ∪ G
    · exact Or.inl hu
    right
    obtain ⟨htP, hb, hx⟩ := he t (fun h => hu (.inl h))
    obtain ⟨_, hd, hy⟩ := hg t (fun h => hu (.inr h))
    have hv := σ.fix (ha (line P t) (by rwa [coord_line htP]) i)
    have hv' : σ (A.eval t / B.eval t) = C.eval t / D.eval t := by rwa [← hx, ← hy]
    rw [map_div₀] at hv'
    have ht' (q : Polynomial ℂ) : (q.map σ.toRingHom).eval t = σ (q.eval t) :=
      (congrArg (fun y => (q.map σ.toRingHom).eval y) (σ.fix ht).symm).trans (ev q t)
    simp only [mem_setOf_eq, Polynomial.eval_mul, A', B', ht']
    exact (div_eq_div_iff ((map_ne_zero σ).mpr hb) hd).mp hv'
  have hb : B.eval (coord c + 0) ≠ 0 := by simpa using (he _ hc).2.1
  have hden : B'.eval (coord z) ≠ 0 := by
    rw [hz, show B'.eval (σ (coord c)) = _ from ev B _]
    exact (map_ne_zero σ).mpr (he _ hc).2.1
  have ht (x : ℂ) : Tendsto (fun t : ℂ => x+t) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const_add x).tendsto 0
  have hr := (related_eval σ (coord c) n A).mul
    (FrameConjugate.inverse (fun k => related_eval σ (coord c) k B) hb n)
  rw [← hz] at hr
  refine hr.congr ?_ ?_
  · filter_upwards [(ht _).eventually (hE.isClosed.isOpen_compl.eventually_mem hc)] with t hv
    exact (div_eq_mul_inv _ _).symm.trans (he _ hv).2.2.symm
  filter_upwards [(ht _).eventually (hG.isClosed.isOpen_compl.eventually_mem hz'),
    (ht _).eventually (B'.continuous.continuousAt.eventually_ne hden)] with t hv hw
  rw [← div_eq_mul_inv, (hg _ hv).2.2, div_eq_div_iff hw (hg _ hv).2.1]
  simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval (coord z+t)) hid

private theorem algebraic_of_invariant {a : ℂ} (h : ∀ σ : ArithmeticAut, σ a = a) :
    IsAlgebraic ℚ a := by
  apply algebraic_of_finite_orbit
  apply (finite_singleton a).subset
  rintro _ ⟨σ, rfl⟩
  exact h σ

include hf in
/-- Equivariance for regular maps of arithmetic models can be tested
on the algebraic parameters. -/
theorem algebraicValues_iff_equivariant (hL : (AffineLine.model P).StableOverAlgebraics)
    (hB : (model p).StableOverAlgebraics) :
    AlgebraicValues f ↔ ∀ σ c, f (hL.act σ c) = hB.act σ (f c) := by
  have hc (σ : ArithmeticAut) (c : Space P) : coord (hL.act σ c) = σ (coord c) := by
    simpa only [AffineLine.chart_zero, Matrix.cons_val_one, Matrix.cons_val_zero, Function.comp_apply]
      using congrFun (hL.chart_act σ (x := c) (j := 0) (by simp)).2 1
  have hx (σ : ArithmeticAut) (x : part p) (i : Fin d) :
      (back p (hB.act σ x)).val i = σ ((back p x).val i) :=
    congrFun (hB.chart_act σ (nonzero p x)).2 i.succ
  constructor
  · intro ha σ c
    apply Function.LeftInverse.injective (into_back p)
    apply Subtype.ext
    funext i
    rw [hx]
    have he := (parameter_related hf ha σ c _ (hc σ c) i 1).eq 0 (by decide)
    simpa using he
  intro h c hy i
  apply algebraic_of_invariant
  intro σ
  have he : hL.act σ c = c := AffineLine.coord_injective ((hc σ c).trans (σ.fix hy))
  rw [← hx, ← h, he]

include hf in
/-- The shifted path has algebraic Taylor coefficients in the
ordinary affine coordinates. No assumption on the deleted points
or on the coefficients of the principal open is needed here. -/
theorem arithmetic_parameter (ha : AlgebraicValues f) (c : Space P) (hc : IsAlgebraic ℚ (coord c)) :
    ∃ a : ℂ → Vec d, AnalyticAt ℂ a 0 ∧ a 0 = 0 ∧
      (∀ i k, IsAlgebraic ℚ (iteratedDeriv k (fun t => a t i) 0)) ∧
      ∀ᶠ t in 𝓝 0, f (line P (coord c + t)) = shift (f c) (a t) := by
  let a := fun t => difference (f c) (f (line P (coord c + t)))
  have hr (σ : ArithmeticAut) (i : Fin d) (n : ℕ) :
      Related σ.toRingEquiv n (fun t => a t i) (fun t => a t i) := by
    have ht := parameter_related hf ha σ c c (σ.fix hc).symm i n
    have hb := Related.const (σ := σ.toRingEquiv) (n := n) ((back p (f c)).val i)
    change Related _ _ _ (fun _ => σ ((back p (f c)).val i)) at hb
    rw [σ.fix (ha c hc i)] at hb
    exact ht.sub hb
  refine ⟨a, analyticAt_pi_iff.mpr (fun i => (hr 1 i 0).first), by simp [a, difference], ?_, ?_⟩
  · intro i k
    apply algebraic_of_invariant
    intro σ
    have ht := ((hr σ i (k+1)).coeff (Nat.lt_succ_self k)).symm
    simp only [OrbitDescent.Jet.coeff, map_div₀, map_natCast] at ht
    exact (div_left_inj' (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).mp ht
  apply Eventually.of_forall
  intro t
  let y := f (line P (coord c + t))
  change y = shift (f c) ((back p y).val - (back p (f c)).val)
  have hy : MvPolynomial.eval (back p y).val p ≠ 0 := (back p y).property
  rw [shift, add_sub_cancel, dif_pos hy]
  exact (into_back p y).symm

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Restricting a moving adjoint with arithmetic jet comparisons

On a punctured line which retains both the generic group and
monodromy Lie algebra of the based system, a compatible splitting
has the same coordinates at the mark. If every factor is visible,
the local comparison there gives a global arithmetic model.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Matrix Filter PlaneVariation Fuchsian
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {z : (obj p hp).X}
    (D : V.MonodromySplit (obj p hp).smooth z)
    {P : Finset ℂ} {f : AffineLine.Space P → (obj p hp).X}
    (hf : (AffineLine.model P).RegularInCharts (obj p hp).M f) (c : AffineLine.Space P)
local notation "A₀" => LineProduct.base P
local notation "B₀" => obj p hp
variable (hg : ((V.based (obj p hp).smooth z).pullback hf).genericGroup c = (V.based (obj p hp).smooth z).genericGroup (f c))
    (hm : lieSpace (((V.based (obj p hp).smooth z).pullback hf).rational_algebraicMonodromy c) =
      lieSpace ((V.based (obj p hp).smooth z).rational_algebraicMonodromy (f c)))
local notation "T" => pullSplit (A := A₀) (B := B₀) hf D c hg hm
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ

include hg hm in
/-- A change of path parameters is tested by Taylor coefficients.
Algebraicity of these coefficients is required only at the mark. -/
private theorem connection_on_curve (h : ComparesWith U J) (hi : D.flatIdeal = ⊥)
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hc : IsAlgebraic ℚ (AffineLine.coord c))
    (hx : ∀ i, IsAlgebraic ℚ ((back p (f c)).val i))
    {a : ℂ → Vec d} (ha : AnalyticAt ℂ a 0) (ha₀ : a 0 = 0)
    (hjet : ∀ i k, IsAlgebraic ℚ (iteratedDeriv k (fun t => a t i) 0))
    (he : ∀ᶠ t in 𝓝 0, f (line P (AffineLine.coord c + t)) = shift (f c) (a t)) :
    ArithmeticConnection ((U).pullback hf) := by
  apply (pullSplit_connection (B := B₀) hf D c hg hm).mp
  apply connection_of_charts T hP hc (pullSplit_visible (A := A₀) (B := B₀) hf D c hg hm hi)
  intro σ
  have hσ : (back p (f c)).val = σ ∘ (back p (f c)).val := funext fun i => (σ.fix (hx i)).symm
  obtain ⟨E, _, hE, hmatch⟩ := h σ (f c) (f c) hσ
  let C := (U).H (f c) (f c)
  obtain ⟨F, hF⟩ := exists_normalized U (f c) (C := C) ((U).polarized _ _ ((U).covers _)).basis (fun _ => rfl)
  obtain ⟨G, hG, hj⟩ := hmatch C F hF
  have hchart (L : Mat D.s) (H : Vec d → Mat D.s) (hl : Normalized U (f c) L H) :
      Chart (T).moving.variation c (fun t => line P (AffineLine.coord c+t)) L (H ∘ a) := by
    have hh : Chart U (f c) (shift (f c)) L H := ⟨hl.basis, hl.analytic, hl.zero, hl.flags⟩
    have ht := hh.comp ha ha₀
    refine ⟨ht.basis, ht.analytic, ht.zero, ?_⟩
    filter_upwards [ht.flags, he] with t ht he
    rw [split_H (A := A₀) (B := B₀) hf D c hg hm, he]
    exact ht
  refine ⟨C, E * C.map σ, F ∘ a, G ∘ a, hchart _ _ hF, hchart _ _ hG, ?_, ?_⟩
  · change Intertwines σ J J ((E * C.map σ) * (C.map σ)⁻¹)
    rw [mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (map_det hF.basis)), mul_one]
    exact hE
  intro i j k
  have hrel (l) : FrameConjugate.Related σ.toRingEquiv (k+1) (fun t => a t l) (fun t => a t l) := by
    have hh := analyticAt_pi_iff.mp ha l
    refine ⟨hh, hh, fun m _ => ?_⟩
    unfold FrameTaylor.scaled OrbitDescent.Jet.coeff
    simp only [one_pow, one_mul, map_div₀, map_natCast]
    exact congrArg (· / (m.factorial : ℂ)) (σ.fix (hjet l m)).symm
  exact analytic_path (σ := σ.toRingEquiv) (hF.analytic i j) (hG.analytic i j)
    (fun v l _ => hj v i j l) hrel ha₀ ha₀

include hg hm in
/-- The only arithmetic hypothesis on the regular map is that
algebraic parameters have algebraic images. -/
theorem connection_of_comparison (h : ComparesWith U J) (hi : D.flatIdeal = ⊥)
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hc : IsAlgebraic ℚ (AffineLine.coord c))
    (hv : AlgebraicValues f) : ArithmeticConnection ((U).pullback hf) := by
  obtain ⟨a, ha, h₀, hjet, he⟩ := arithmetic_parameter hf hv c hc
  exact connection_on_curve D hf c hg hm h hi hP hc (hv c hc) ha h₀ hjet he

private theorem algebraicValues_arc (x : part p) (N : ℕ)
    (hx : ∀ i, IsAlgebraic ℚ ((back p x).val i)) : AlgebraicValues (arcMap x N) := by
  intro t ht i
  change IsAlgebraic ℚ ((model p).chart 0 (arcMap x N t) i.succ)
  rw [chart_arcMap, Fin.cons_succ]
  exact (hx i).add (ht.pow _)

end
noncomputable section

/-- One order works for every dimension. An arithmetic connection
on the moving adjoint restricted to the encoding arc gives simultaneous
comparison of all flag jets and the bracket. If the flat ideal vanishes,
this condition is also necessary. -/
theorem moving_arc_criterion (R b : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), p.totalDegree ≤ b →
      ∀ (r : ℕ), r ≤ R → ∀ (V : Variation (obj p hp).M r) (z : (obj p hp).X)
      (D : V.MonodromySplit (obj p hp).smooth z) (x : (obj p hp).X),
      (∀ i, IsAlgebraic ℚ ((back p x).val i)) →
      (∀ t ∈ punctures x N, IsAlgebraic ℚ t) →
      let A := ArithmeticConnection (D.moving.variation.pullback (regular_arcMap x N))
      let H := ComparesWith D.moving.variation (D.E.adjointMap ℂ)
      (A → H) ∧ (D.flatIdeal = ⊥ → (A ↔ H)) := by
  obtain ⟨N, hN, hu⟩ := uniform_order ((R+R)*(R+R)) b
  refine ⟨N, hN, fun d p hp hb r hr V z D x hx hP => ?_⟩
  intro A H
  let W := V.based (obj p hp).smooth z
  let o := AffineLine.of 0 (zero_notMem_punctures x N)
  have hr' : r ≤ R + R := by omega
  have ht := hu _ (Nat.mul_le_mul hr' hr') W.endomorphisms.label _ hb
  have hk := hu _ (Nat.mul_le_mul (Nat.add_le_add hr hr) (Nat.add_le_add hr hr))
    (W.frozenPair x).endomorphisms.label _ hb
  have he : arcMap x N o = x := arcMap_zero x N _
  have hg := genericGroup_arc W x ht
  have hm := W.monodromy_eq_of_frozenPair (A := LineProduct.base (punctures x N))
    (B := obj p hp) (regular_arcMap x N) o
  rw [he] at hm
  have hmon := hm (genericGroup_arc (W.frozenPair x) x hk)
  have hs : D.s ≤ r*r := (obj p hp).moving_rank_le V.asWeighted D
  have ha : A → H := by
    intro h
    obtain ⟨C, F, hF, hj, hi⟩ := moving_arc_of_retained D x hg hmon
      (hu _ (hs.trans (Nat.mul_le_mul hr' hr')) _ _ hb) hP h
    exact comparesWith_of_jets hF hx hj D.flat_bracket hi
  refine ⟨ha, fun hi => ⟨ha, fun h => ?_⟩⟩
  refine connection_of_comparison D (regular_arcMap x N) o ?_ ?_ h hi hP ?_ (algebraicValues_arc x N hx)
  · rw [he]
    exact hg
  · rw [he]
    exact hmon
  exact mem_algebraicClosure_iff.mp (zero_mem (algebraicClosure ℚ ℂ))

end
end ZilberPink.Coordinates.FlagJets.Recenter

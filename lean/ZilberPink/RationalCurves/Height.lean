import ZilberPink.RationalCurves.Archimedean
import ZilberPink.RationalCurves.Fields
import ZilberPink.RationalCurves.Clearing

/-!
# Absolute height of a matched pair on a rational curve

The scalar clearing the denominator can lie in a further extension.
Bound its conjugates and those of the first shifted value separately.
The resulting inequality uses the degree of the common parameter
field, a bounded multiple of the degree of the original field.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

open Set IncidenceCount
noncomputable section
variable {f : RationalChart}

private theorem cost_le {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    {D N j k : ℕ} (hd : Module.finrank ℚ L ≤ D*Module.finrank ℚ K)
    (hN : 0 < N) (hj : j ≤ k) :
    (Pole.cost L N)^j ≤ (D:ℝ)^k*(Pole.cost K N)^k := by
  rw [←mul_pow]
  refine (pow_le_pow_right₀ (Pole.cost_one L hN) hj).trans
    (pow_le_pow_left₀ (zero_le_one.trans (Pole.cost_one L hN)) ?_ k)
  unfold Pole.cost
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd)
    (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN)))

theorem subpower (h : f.Valid) (hf : f.Free) : SubpowerMatch f.Represents := by
  obtain ⟨A,p,hA,ha⟩ := arch_orbit h hf
  obtain ⟨D,hD⟩ := extension h.1 h.2.2.2.2.2
  intro ε hε
  obtain ⟨B,q,hB,hb⟩ := small_denominator h hf hε
  let k := max p q
  let C := (A+B)*(D:ℝ)^k+B
  have hC : 0 ≤ C := by unfold C;positivity
  refine ⟨C,k,hC,?_⟩
  rintro K _ x y N ⟨s,hs,hx,hy⟩ hn hr ho
  have he : f.X s = (↑(x-768):ℂ) := eq_sub_of_add_eq hx
  have hm : f.X s ∈ K := he.symm ▸ (x-768).property
  obtain ⟨L,hL,hi,hd,ht,hv,hw⟩ := hD K hs hm
  letI := hL
  rw [←hx] at ho hr
  rw [←hy] at hr
  obtain ⟨c,hc,hu,hu',hu''⟩ := hb L ⟨s,ht⟩ hn hs hr ho
  let M := (Pole.cost K N)^k
  let T := (N:ℝ)^ε
  have hM : 0 ≤ M := pow_nonneg (zero_le_one.trans (Pole.cost_one K hn)) _
  have hT : 0 ≤ T := by unfold T;positivity
  refine DiscPart.height_scaled K (x-768) c hc hu (by rw [←he];exact hu') (show 0 ≤ C*M+C*T by positivity) ?_
  intro σ
  rw [←he]
  refine (mul_le_mul (hu'' σ) (ha hs hn hr ho L (hi hm) hv hw σ) (by positivity) (by positivity)).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_left (cost_le hd hn (le_max_left p q)) (zero_le_one.trans hA)
  have h₂ := mul_le_mul_of_nonneg_left (cost_le hd hn (le_max_right p q)) hB
  change B*(Pole.cost L N)^q+B*T+A*(Pole.cost L N)^p ≤ C*M+C*T
  change A*_ ≤ A*((D:ℝ)^k*M) at h₁
  change B*_ ≤ B*((D:ℝ)^k*M) at h₂
  unfold C
  linarith only [h₁,h₂,mul_nonneg hB hM,mul_nonneg (show 0 ≤ (A+B)*(D:ℝ)^k by positivity) hT]

/-- Only the first value is required to be algebraic. The exponent
is independent of the level of the correspondence. -/
theorem first_height (h : f.Valid) (hf : f.Free) :
    ∃ (C : ℝ) (e : ℕ), ∀ x y, f.Represents x y → IsAlgebraic ℚ x →
      relatedJ x y → x ∉ Andre.singular → ConjugateCount.polyHeight C e x :=
  (subpower h hf).first (field_pair h.1 h.2.2.2.2.2)

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

namespace ZilberPink.IncidenceCount

open Precision.LineApprox ConjugateCount Set
noncomputable section

open Legendre.CM.Node.HeckeTarget

private theorem from_gap {f : RationalChart} (hp : IsCoprime f.P f.R)
    (hd : 0 < max f.P.natDegree f.R.natDegree) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ x y, f.Represents x y → IsAlgebraic ℚ x → IsAlgebraic ℚ y → HeightGap C x y) :
    ∃ A : ℝ, ∀ x y, f.Represents x y → IsAlgebraic ℚ x → relatedJ x y → polyHeight A 1 x := by
  obtain ⟨A,hA,ha⟩ := HeightGap.field C hC
  obtain ⟨D,hD⟩ := RationalChart.field_pair hp hd
  refine ⟨A*D,fun x y h hx hr => ?_⟩
  obtain ⟨K,hK,he,hs,ht⟩ := hD hx h
  letI := hK
  let s : K := ⟨x,hs⟩
  let t : K := ⟨y,ht⟩
  have hy : IsAlgebraic ℚ y := ((IsIntegral.of_finite ℚ t).map K.val).isAlgebraic
  have hb : 0 ≤ absoluteHeight t := by unfold absoluteHeight;positivity
  have hc := (le_add_of_nonneg_right hb).trans (ha K s t hr (hg x y h hx hy))
  refine ⟨hx,height_of_field K s rfl (hc.trans ?_)⟩
  rw [pow_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast he) hA

theorem InvariantRatio.height_chart (r v : InvariantRatio) (hr : 0 < r.degree) (hv : 0 < v.degree) :
    ∃ f : RationalChart, IsCoprime f.P f.R ∧ 0 < max f.P.natDegree f.R.natDegree ∧
      (f.Free → ∃ (C : ℝ) (e : ℕ), ∀ x y, f.Represents x y → IsAlgebraic ℚ x →
        relatedJ x y → x ∉ Legendre.Andre.singular → polyHeight C e x) ∧
      ∀ x y, f.Represents x y ↔ ∃ t, r.value t x ∧ v.value t y := by
  obtain ⟨f,hp,hd,hf,h⟩ := RationalChart.chart r v hr hv
  refine ⟨f,hp,hd,fun hs => ?_,h⟩
  by_cases he : r.degree = v.degree
  · exact RationalChart.first_height (hf he) hs
  obtain ⟨C,hC,hg⟩ := InvariantRatio.gap he
  obtain ⟨A,ha⟩ := from_gap hp hd hC (by
    intro x y hh hx hy
    obtain ⟨t,ht,ht'⟩ := (h _ _).mp hh
    exact hg t x y ht ht' hx hy)
  exact ⟨A,1,fun x y hh hx hy _ => ha x y hh hx hy⟩

end
end ZilberPink.IncidenceCount

/-!
# Specializing a pair of rational functions

Specialization need not preserve Hecke independence. If a single
correspondence contains the specialized curve, the same
correspondence catches all simultaneous algebraic pair values of
the original parametrization outside at most one exceptional pair.
Independence on the original curve then makes these values finite.
-/

namespace ZilberPink.IncidenceCount.ComplexRatio

open Set Legendre Legendre.ModularValuation Legendre.CM.Node.HeckeTarget
noncomputable section

def pair (r v : ComplexRatio) (x y : ℂ) := ∃ t, r.value t x ∧ v.value t y

def separate (r v : ComplexRatio) :=
  ∀ N : ℕ, 0 < N → ∃ x y, r.pair v x y ∧ ¬CM.Correspondence N x y

theorem finite_level {r v : ComplexRatio} (h : r.separate v) {N : ℕ} (hN : 0 < N) :
    {p : ℂ × ℂ | r.pair v p.1 p.2 ∧ CM.Correspondence N p.1 p.2}.Finite := by
  obtain ⟨x,y,⟨s,hs,ht⟩,hn⟩ := h N hN
  let f := ![r,v]
  let v₀ := RationalImage.fraction (fun i => (f i).num) (fun i => (f i).den)
  have hd : ∀ i, (f i).den ≠ 0 := by
    intro i
    refine Fin.cases (fun ha => hs.1 ?_) (fun j => ?_) i
    · change r.den = 0 at ha
      rw [ha,Polynomial.eval_zero]
    fin_cases j
    intro ha
    change v.den = 0 at ha
    exact ht.1 (by rw [ha,Polynomial.eval_zero])
  have hm {x y t : ℂ} (hr : r.value t x) (hv : v.value t y) :
      t ∉ RationalImage.holes f ∧ v₀ t 0 = x ∧ v₀ t 1 = y := by
    refine ⟨(RationalImage.valid f hd t).mpr ?_,hr.2.symm,hv.2.symm⟩
    intro i
    fin_cases i
    · exact hr.1
    exact hv.1
  obtain ⟨hm',he,hv⟩ := hm hs ht
  have hh := RationalImage.finite_level (v:=v₀) (i:=0) (j:=1) (RationalImage.regular f hd) hN
    ⟨s,hm',by rwa [he,hv]⟩
  apply (hh.image (fun t => (v₀ t 0,v₀ t 1))).subset
  rintro ⟨a,b⟩ ⟨⟨t,hu,hw⟩,hc⟩
  obtain ⟨hh,he,hf⟩ := hm hu hw
  exact ⟨t,⟨hh,by rwa [he,hf]⟩,Prod.ext he hf⟩

open RatioDescent in
theorem specialize_pair {r v : ComplexRatio} (hr : 0 < r.degree) (hv : 0 < v.degree) :
    ∃ (f : RationalChart) (p : ℂ × ℂ), IsCoprime f.P f.R ∧ 0 < max f.P.natDegree f.R.natDegree ∧
      (f.Free → ∃ (C : ℝ) (e : ℕ), ∀ x y, f.Represents x y → IsAlgebraic ℚ x →
        relatedJ x y → x ∉ Andre.singular → ConjugateCount.polyHeight C e x) ∧
      ∀ x y, IsAlgebraic ℚ x → IsAlgebraic ℚ y →
      r.pair v x y → (x,y) ≠ p → f.Represents x y := by
  obtain ⟨n,u,w,h,hf⟩ := realizations ![r,v]
  let R : Realization u w r := Classical.choice (hf 0)
  let V : Realization u w v := Classical.choice (hf 1)
  obtain ⟨f,hp,hd,hu,hg⟩ := InvariantRatio.height_chart R.alg V.alg (R.deg.symm ▸ hr) (V.deg.symm ▸ hv)
  refine ⟨f,(limitValue R.alg,limitValue V.alg),hp,hd,hu,?_⟩
  rintro x y hx hy ⟨t,ht,hh⟩ hp
  apply (hg x y).mpr
  by_cases hn : x = limitValue R.alg
  · have hk : y ≠ limitValue V.alg := fun he => hp (Prod.ext hn he)
    obtain ⟨s,hs,hs'⟩ := V.transfer R h hv hy hx hk hh ht
    exact ⟨s,hs',hs⟩
  exact R.transfer V h hr hx hy hn ht hh

open ConjugateCount

private theorem larger {z : ℂ} {C D : ℝ} {k : ℕ} (h : polyHeight C k z) (he : C ≤ D) :
    polyHeight D k z :=
  ⟨h.1,h.2.mono (mul_le_mul_of_nonneg_right he (by positivity))⟩

private theorem exists_polyHeight (k : ℕ) (z : ℂ) :
    ∃ B : ℝ, IsAlgebraic ℚ z → polyHeight B k z := by
  by_cases hz : IsAlgebraic ℚ z
  swap
  · exact ⟨0,fun h => (hz h).elim⟩
  let J := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ J := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  have : NumberField J := NumberField.of_module_finite ℚ J
  let w : J := ⟨z,IntermediateField.mem_adjoin_simple_self ℚ z⟩
  let B := Precision.LineApprox.absoluteHeight w
  have hb : 0 ≤ B := by unfold B Precision.LineApprox.absoluteHeight;positivity
  exact ⟨B,fun _ => ⟨hz,height_of_field J w rfl (le_mul_of_one_le_right hb
    (one_le_pow₀ (Nat.one_le_cast.mpr (minpoly.natDegree_pos hz.isIntegral))))⟩⟩

private theorem ordinary_height {r v : ComplexRatio} (hr : 0 < r.degree) (hv : 0 < v.degree)
    (hi : r.separate v) :
    ∃ (C : ℝ) (e : ℕ), ∀ x y, r.pair v x y → IsAlgebraic ℚ x →
      relatedJ x y → x ∉ Andre.singular → polyHeight C e x := by
  have partner {x y : ℂ} (hx : IsAlgebraic ℚ x) (h : relatedJ x y) : IsAlgebraic ℚ y := by
    obtain ⟨n,hn,h⟩ := h
    exact IsogenyHeight.algebraic_of_correspondence hx hn h
  obtain ⟨f,p,_,_,hf,h⟩ := specialize_pair hr hv
  by_cases ha : f.Free
  · obtain ⟨C,e,hc⟩ := hf ha
    obtain ⟨B,hb⟩ := exists_polyHeight e p.1
    refine ⟨max B C,e,fun x y hp hx hy ho => ?_⟩
    by_cases hh : (x,y) = p
    · subst p
      exact larger (hb hx) (le_max_left ..)
    exact larger (hc x y (h x y hx (partner hx hy) hp hh) hx hy ho) (le_max_right ..)
  unfold RationalChart.Free at ha
  push Not at ha
  obtain ⟨N,hN,hn⟩ := ha
  choose B hB using exists_polyHeight 0
  have hE := (finite_level hi hN).insert p
  obtain ⟨C,hC⟩ := (hE.image (fun q => B q.1)).bddAbove
  refine ⟨C,0,fun x y hp hx hy _ => larger (hB x hx) (hC ⟨(x,y),?_,rfl⟩)⟩
  by_cases hh : (x,y) = p
  · exact .inl hh
  obtain ⟨t,ht,he,hv⟩ := h x y hx (partner hx hy) hp hh
  exact .inr ⟨hp,he ▸ hv ▸ hn t ht⟩

/-- The height of the first algebraic coordinate of a Hecke match
grows at most polynomially in its degree, with constants depending
on the pair of rational functions. -/
theorem first_height {r v : ComplexRatio} (hr : 0 < r.degree) (hv : 0 < v.degree)
    (hi : r.separate v) :
    ∃ (C : ℝ) (e : ℕ), ∀ x y, r.pair v x y → IsAlgebraic ℚ x →
      relatedJ x y → polyHeight C e x := by
  obtain ⟨B,e,h⟩ := ordinary_height hr hv hi
  obtain ⟨D,hD,h'⟩ := CM.singular_height_subpower 1 zero_lt_one
  refine ⟨max B D,max e 1,fun x y hp hx hy => ?_⟩
  have hd : 1 ≤ ((minpoly ℚ x).natDegree:ℝ) := Nat.one_le_cast.mpr (minpoly.natDegree_pos hx.isIntegral)
  have up {C : ℝ} {k : ℕ} (hc : C ≤ max B D) (hk : k ≤ max e 1)
      (h : polyHeight C k x) : polyHeight (max B D) (max e 1) x :=
    ⟨hx,h.2.mono (mul_le_mul hc (pow_le_pow_right₀ hd hk) (by positivity) (hD.trans (le_max_right ..)))⟩
  by_cases ho : x ∈ Andre.singular
  · apply up (le_max_right ..) (le_max_right ..)
    simpa only [polyHeight,Real.rpow_one,pow_one] using h' x ho
  exact up (le_max_left ..) (le_max_left ..) (h x y hp hx hy ho)

open Precision.LineApprox

private theorem change_field {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    {s : K} {t : L} (h : (s:ℂ) = t) : absoluteHeight s = absoluteHeight t := by
  let F := K ⊔ L
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField F := NumberField.of_module_finite ℚ F
  let i : K →+* F := (IntermediateField.inclusion le_sup_left).toRingHom
  let j : L →+* F := (IntermediateField.inclusion le_sup_right).toRingHom
  have he : i s = j t := Subtype.ext h
  rw [← absoluteHeight_map i s, ← absoluteHeight_map j t, he]

/-- If the second height dominates, the two heights satisfy a gap.
Otherwise the first height controls both. -/
private theorem related_height_sum :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K),
      relatedJ x y → absoluteHeight x + absoluteHeight y ≤ 4*absoluteHeight x + B*Module.finrank ℚ K := by
  obtain ⟨B,hB,hb⟩ := HeightGap.field 2 (by norm_num)
  refine ⟨B,hB,fun K _ x y he => ?_⟩
  have hx : 0 ≤ absoluteHeight x := by unfold absoluteHeight; positivity
  by_cases hh : absoluteHeight y ≤ 3*absoluteHeight x
  · linarith only [hh,mul_nonneg hB (Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ K))]
  refine (hb K x y he ?_).trans (le_add_of_nonneg_left (by positivity))
  intro L _ s t hs ht
  rw [change_field hs,change_field ht]
  linarith only [hh,le_abs_self (absoluteHeight y - absoluteHeight x)]

/-- One can realize a match with determinant polynomially bounded
in the absolute degree of its first invariant. -/
theorem polynomial_level {r v : ComplexRatio} (hr : 0 < r.degree) (hv : 0 < v.degree) (hi : r.separate v) :
    ∃ C e : ℕ, ∀ x y, r.pair v x y → IsAlgebraic ℚ x → relatedJ x y →
      ∃ N : ℕ, 0 < N ∧ CM.Correspondence N x y ∧ N ≤ C*(minpoly ℚ x).natDegree^e := by
  obtain ⟨H,e,hH⟩ := first_height hr hv hi
  obtain ⟨f,p,hp,hd,_,hf⟩ := specialize_pair hr hv
  obtain ⟨D,hD⟩ := RationalChart.field_pair hp hd
  obtain ⟨B,hB,hb⟩ := related_height_sum
  obtain ⟨A,k,hA,ha⟩ := IsogenyHeight.correspondence_cost
  let U := 2+4*|H|+B*D
  obtain ⟨c,hc⟩ := exists_nat_ge ((A*D*U)^k)
  let m := sInf {n : ℕ | 0 < n ∧ CM.Correspondence n p.1 p.2}
  refine ⟨max m c,(e+2)*k,fun x y h hx hy => ?_⟩
  have hn := minpoly.natDegree_pos hx.isIntegral
  by_cases he : (x,y) = p
  · subst p
    obtain ⟨hm,hw⟩ : 0 < m ∧ CM.Correspondence m x y := Nat.sInf_mem hy
    exact ⟨m,hm,hw,(le_max_left ..).trans (Nat.le_mul_of_pos_right _ (pow_pos hn _))⟩
  obtain ⟨n,hn',h'⟩ := hy
  have hh : relatedJ x y := ⟨n,hn',h'⟩
  obtain ⟨K,hK,hd,hs,ht⟩ := hD hx (hf x y hx (IsogenyHeight.algebraic_of_correspondence hx hn' h') h he)
  letI := hK
  let s : K := ⟨x,hs⟩
  let t : K := ⟨y,ht⟩
  let d : ℝ := (minpoly ℚ x).natDegree
  have hd' : 1 ≤ d := Nat.one_le_cast.mpr hn
  have hK' : (Module.finrank ℚ K:ℝ) ≤ D*d := by unfold d;exact_mod_cast hd

  have hs' : absoluteHeight s ≤ H*d^e := by
    apply (hH x y h hx hh).2.root (minpoly.irreducible hx.isIntegral)
    rw [Polynomial.IsRoot,Polynomial.eval_map,←Polynomial.aeval_def]
    exact K.val.injective ((Polynomial.aeval_algHom_apply K.val s _).symm.trans
      ((minpoly.aeval ℚ x).trans (map_zero _).symm))
  have hv : 2+absoluteHeight s+absoluteHeight t ≤ U*d^(e+1) := by
    have hv := hb K s t hh
    have h₁ := mul_le_mul (le_abs_self H) (pow_le_pow_right₀ hd' (show e ≤ e+1 by omega))
      (pow_nonneg (zero_le_one.trans hd') e) (abs_nonneg H)
    have h₂ := mul_le_mul_of_nonneg_left hK' hB
    have h₃ := mul_le_mul_of_nonneg_left (le_self_pow₀ hd' (show e+1 ≠ 0 by omega))
      (show 0 ≤ B*(D:ℝ) by positivity)
    unfold U
    linarith only [hv,hs',h₁,h₂,h₃,one_le_pow₀ hd' (n:=e+1)]
  obtain ⟨N,hN,hw,hn⟩ := ha K s t hh
  refine ⟨N,hN,hw,?_⟩
  have hp : 0 ≤ 2+absoluteHeight s+absoluteHeight t := by unfold absoluteHeight;positivity
  have hd'' : 0 ≤ d := zero_le_one.trans hd'
  have hu : (N:ℝ) ≤ c*d^((e+2)*k) := calc
    _ ≤ (A*(D*d)*(U*d^(e+1)))^k := hn.trans (by gcongr)
    _ = (A*D*U)^k*d^((e+2)*k) := by rw [pow_mul,←mul_pow];congr 1;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  have hu' : N ≤ c*(minpoly ℚ x).natDegree^((e+2)*k) := by unfold d at hu;exact_mod_cast hu
  exact hu'.trans (Nat.mul_le_mul_right _ (le_max_right ..))

theorem finite_degree {r v : ComplexRatio} (hr : 0 < r.degree) (hv : 0 < v.degree)
    (hi : r.separate v) (d : ℕ) :
    {p : ℂ × ℂ | r.pair v p.1 p.2 ∧ IsAlgebraic ℚ p.1 ∧ relatedJ p.1 p.2 ∧
      (minpoly ℚ p.1).natDegree ≤ d}.Finite := by
  obtain ⟨C,e,h⟩ := polynomial_level hr hv hi
  apply ((finite_Ioc 0 (C*d^e)).biUnion (fun N hN => finite_level hi hN.1)).subset
  rintro p ⟨hp,hx,hy,hd⟩
  obtain ⟨N,hN,he,hn⟩ := h _ _ hp hx hy
  exact mem_iUnion₂.mpr ⟨N,⟨hN,hn.trans (by gcongr)⟩,hp,he⟩

theorem matched {r v : ComplexRatio} (hr : 0 < r.degree) (hv : 0 < v.degree)
    (hi : r.separate v) : MatchedHeight (r.pair v) := by
  obtain ⟨C,e,h⟩ := first_height hr hv hi
  exact ⟨C,e,∅,finite_empty,fun x y hp _ hx _ hy _ => .inl (h x y hp hx hy)⟩

end
end ZilberPink.IncidenceCount.ComplexRatio

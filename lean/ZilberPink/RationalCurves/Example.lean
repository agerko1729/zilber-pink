import ZilberPink.EllipticFactorPeriod
import ZilberPink.RationalCurves.Adjoint
import ZilberPink.PointBounds.Pairs

/-!
# A principal open realizing prescribed coincidences

Interpolate in the coordinate s with Legendre parameter
λ(s) = 4s²/(1+s²)². Both λ and 1−λ have global square roots,
so the elliptic monodromies lie in principal level four.
-/

namespace ZilberPink.Legendre.ModularDescent

open Coordinates AffineLine Factors DisjointCusp ModelObj Function Set
open NeatMarker Filter
open scoped Topology
noncomputable section

private theorem recover {x : ℂ} (hx : lam x ≠ 0) (hx' : lam x ≠ 1) :
    ∀ᶠ y in 𝓝 x, lam y = lam x → y = x := by
  have h₀ : x ≠ 0 := by intro h; simp [h,lam] at hx
  have h₁ : 1 - x^2 ≠ 0 := by
    intro h
    apply hx'
    rw [lam,←sub_eq_zero.mp h]
    norm_num
  have he : extra x x ≠ 0 := by
    rw [show extra x x = (2*x)*(1-x^2)*(1+x^2) by unfold extra; ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h₀) h₁) (denominator_ne hx)
  have hc : Continuous (extra x) := by unfold extra; fun_prop
  filter_upwards [hc.continuousAt.eventually_ne he] with y hy h
  have hd := difference hx (h.symm ▸ hx)
  rw [h,sub_self] at hd
  have hh := (div_eq_zero_iff.mp hd.symm).resolve_right (mul_ne_zero
    (pow_ne_zero 2 (denominator_ne hx)) (pow_ne_zero 2 (denominator_ne (h.symm ▸ hx))))
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hy)).resolve_left (by norm_num))

private theorem positive_of_lift {S : ModelObj} (A : Parameter S.M) {s : S.X → ℂ}
    (hi : Injective s) (hc : Continuous (s ∘ S.M.value)) (hl : ∀ x, A.f x = lam (s x))
    (hd : 0 < sdim (whole S.X)) : 0 < (elliptic A.charts).V.data.p (whole S.X) := by
  let f := fun x (_ : Unit) => s x
  have hf : Separates (elliptic A.charts) f := by
    intro x
    have h := recover ((hl x) ▸ A.nonzero x) ((hl x) ▸ A.ne_one x)
    have hn : S.M.Near x (fun y => lam (s y) = lam (s x) → s y = s x) :=
      (S.M.eventually_point_iff x _).mp ((hc.tendsto (S.M.point x)).eventually h)
    refine ((parameter_near A x).and hn).mono (fun y hy h' => funext (fun _ => hy.2 ?_))
    rw [←hl,←hl,hy.1 h']
  let z : origin.X := Classical.arbitrary origin.X
  have he := hf.period_bound (S:=S) (D:=origin) (S.M.regular_const origin.M z)
    (fun _ _ h => hi (congrFun (Prod.mk.inj h).2 ())) (whole S.X)
  rw [origin_dimension,zero_add] at he
  exact hd.trans_le he

private theorem interpolate {k : ℕ} (v' u' : Fin k → ℂ) (hn : ∀ i, v' i ≠ u' i)
    (hv : ∀ i, v' i ∉ twice) (hu : ∀ i, u' i ∉ twice) :
    ∃ (p : PrimeChart.Pol 1) (hp : p ≠ 0), let S := AffinePrincipal.obj p hp
      ∃ (x y : S.X) (A : Fin k → Parameter S.M),
        ∀ i, (0 < (elliptic (A i).charts).V.data.p (whole S.X) ∧
          NeatLevel ((A i).variation.monodromyGroup x)) ∧
          (A i).f x = u' i ∧ (A i).f y = v' i := by
  classical
  choose v ev using fun i => NeatMarker.attainable (w:=v' i) (fun h => hv i (by simp [h,twice]))
  choose u eu using fun i => NeatMarker.attainable (w:=u' i) (fun h => hu i (by simp [h,twice]))
  let F (i : Fin k) (t : ℂ) := (v i - u i)*t + u i
  let q (i : Fin k) : PrimeChart.Pol 1 :=
    MvPolynomial.C (v i - u i)*MvPolynomial.X 0 + MvPolynomial.C (u i)
  let p := ∏ i, num (q i) * NeatMarker.den (q i) * (num (q i) - NeatMarker.den (q i))
  have he (t : Vec 1) : MvPolynomial.eval t p ≠ 0 ↔ ∀ i, lam (F i (t 0)) ∉ twice := by
    have h (a b : ℂ) : a*b*(a-b) ≠ 0 ↔ a/b ∉ twice := by
      by_cases hb : b = 0
      · simp [hb,twice]
      simp [twice,hb,sub_ne_zero,div_eq_one_iff_eq hb]
    simp only [p,q,num,NeatMarker.den,F,lam,map_prod,map_mul,map_pow,map_ofNat,map_add,map_one,
      map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X,Finset.prod_ne_zero_iff,Finset.mem_univ,
      forall_const,h]
  have h₀ : MvPolynomial.eval (fun _ => 0) p ≠ 0 := (he _).mpr (by simpa [F,eu] using hu)
  have h₁ : MvPolynomial.eval (fun _ => 1) p ≠ 0 := (he _).mpr (by simpa [F,ev] using hv)
  have hp : p ≠ 0 := fun h => h₀ (by rw [h,map_zero])
  let S := AffinePrincipal.obj p hp
  let l := AffinePrincipal.value p
  let g (i : Fin k) (x : S.X) : Space twice :=
    of (lam (F i (l x))) ((he _).mp (AffinePrincipal.back p x).property i)
  have hg (i) : S.M.RegularInCharts (model twice) (g i) := by
    let r : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C (v i-u i) * MvPolynomial.X 1 + MvPolynomial.C (u i)
    change (AffinePrincipal.model p).RegularInCharts (model twice) (g i)
    refine fun x => ⟨univ,0,0,![1,num r],![1,NeatMarker.den r],isOpen_univ,mem_univ _,
      fun t _ => ⟨AffinePrincipal.nonzero p t,one_ne_zero,?_⟩⟩
    change ∀ j : Fin 2, _
    intro j
    rw [chart_zero]
    fin_cases j
    · simp
    change MvPolynomial.eval _ (NeatMarker.den r) ≠ 0 ∧
      lam (F i (l t)) = MvPolynomial.eval _ (num r) / MvPolynomial.eval _ (NeatMarker.den r)
    have hr : MvPolynomial.eval ((AffinePrincipal.model p).chart 0 t) r = F i (l t) := by
      simp [r,F,l,AffinePrincipal.value]
      exact Or.inl rfl
    have hne : lam (F i (l t)) ≠ 0 := fun h =>
      (he _).mp (AffinePrincipal.back p t).property i (by change lam (F i (l t)) ∈ twice; simp [h,twice])
    simp only [num,NeatMarker.den,map_pow,map_add,map_one,map_mul,map_ofNat,hr]
    exact ⟨pow_ne_zero 2 (denominator_ne hne),rfl⟩
  let A := fun i => PeriodSquare.parameter (hg i)
  refine ⟨p,hp,AffinePrincipal.into p ⟨_,h₀⟩,AffinePrincipal.into p ⟨_,h₁⟩,A,fun i => ?_⟩
  let s : S.X → ℂ := fun t => F i (l t)
  have hi : Injective s := by
    intro a b hab
    apply AffinePrincipal.value_injective p
    have hne : v i ≠ u i := fun h => hn i (by rw [←ev,←eu,h])
    exact mul_left_cancel₀ (sub_ne_zero.mpr hne) (add_right_cancel hab)
  have hc : Continuous (s ∘ S.M.value) := by
    have h : Continuous (l ∘ S.M.value) :=
      (continuous_apply 0).comp (continuous_subtype_val.comp (AffinePrincipal.points p).symm.continuous)
    exact (continuous_const.mul h).add continuous_const
  have hl (x : S.X) : (A i).f x = lam (s x) := rfl
  have hd : 0 < sdim (whole S.X) := by rw [AffinePrincipal.dimension]; decide
  refine ⟨⟨positive_of_lift (S:=S) (A i) hi hc hl hd,
    neatLevel_of_principal (.inr rfl) ((A i).principal_four hc hl _)⟩,?_,?_⟩
  · change lam (F i (l _)) = _
    simp [F,l,AffinePrincipal.value,AffinePrincipal.back_into,eu]
  change lam (F i (l _)) = _
  simp [F,l,AffinePrincipal.value,AffinePrincipal.back_into,ev]

private theorem count_range {n k : ℕ} (u : Fin k → ℂ) (e : Fin n → Fin k) :
    (parameterClasses (u ∘ e)).ncard ≤ (range e).ncard ∧
      (Free u → (parameterClasses (u ∘ e)).ncard = (range e).ncard) := by
  let f := fun i => {j | PeriodMatch (u i) (u (e j))}
  have hl : parameterClasses (u ∘ e) ⊆ f '' range e := by
    rintro _ ⟨i,_,rfl⟩
    exact ⟨e i,mem_range_self _,rfl⟩
  refine ⟨(ncard_le_ncard hl).trans (ncard_image_le (finite_range e)),fun h => ?_⟩
  have hs : f '' range e ⊆ parameterClasses (u ∘ e) := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,h.1 _,rfl⟩
  have hi : InjOn f (range e) := by
    rintro a _ _ ⟨j,rfl⟩ he
    by_contra hn
    apply h.2 a _ hn
    change j ∈ f a
    rw [he]
    exact Related.refl _
  rw [Subset.antisymm hl hs,hi.ncard_image]

/-- Every equivalence pattern can occur at one point, with no
relations at the generic point and with all parameters moving. -/
theorem realize_classes {k : ℕ} (b : Fin k → Fin k) :
    ∃ (p : PrimeChart.Pol 1) (hp : p ≠ 0), let S := AffinePrincipal.obj p hp
      ∃ (x : S.X) (U : Fin k → UpperCharts S.M),
        (∀ i, 0 < (elliptic (U i)).V.data.p (whole S.X) ∧
          NeatLevel ((elliptic (U i)).V.monodromyGroup x)) ∧
        ∀ (n : ℕ) (e : Fin n → Fin k),
          (system (U ∘ e)).V.data.a (whole S.X) = (range e).ncard ∧
            (system (U ∘ e)).V.pointOrbitRank x = (range (b ∘ e)).ncard := by
  obtain ⟨E⟩ := ModularValuation.exists_array (Fin k ⊕ Fin k)
  choose a h₀ h₁ ha using fun i => exists_jInvariant (E.shift i)
  have ht (i) : a i ∉ twice := by simp [twice,h₀ i,h₁ i]
  have hf : Free a := E.pattern.free_infinity fun i => ⟨ht i,ha i⟩
  let u : Fin k → ℂ := a ∘ Sum.inl
  let v : Fin k → ℂ := a ∘ Sum.inr
  have hn (i) : v i ≠ u (b i) := by
    intro h
    have he := hf.2 (.inr i) (.inl (b i)) (by simp)
    apply he
    change PeriodMatch (v i) (u (b i))
    rw [h]
    exact Related.refl _
  obtain ⟨p,hp,x,y,A,hA⟩ := interpolate v (u ∘ b) hn (fun i => ht _) (fun i => ht _)
  let S := AffinePrincipal.obj p hp
  let U := fun i => (A i).charts
  refine ⟨p,hp,x,U,fun i => (hA i).1,?_⟩
  intro n e
  let W := system (U ∘ e)
  have hr (t : S.X) : W.V.pointOrbitRank t = (parameterClasses ((fun i => (A i).f t) ∘ e)).ncard :=
    (ofParameters (A ∘ e)).rank t
  have hY := W.V.domain_isGreatest (whole S.X)
  constructor
  · apply le_antisymm
    · obtain ⟨t,_,he⟩ := hY.1
      rw [←he,hr]
      exact Nat.cast_le.mpr (count_range _ e).1
    have he := hY.2 ⟨y,mem_univ _,rfl⟩
    rw [hr,show (fun i => (A i).f y) = v from funext (fun i => (hA i).2.2),
      (count_range v e).2 (hf.restrict Sum.inr_injective)] at he
    exact he
  rw [hr,show (fun i => (A i).f x) = u ∘ b from funext (fun i => (hA i).2.1),comp_assoc,
    (count_range u (b ∘ e)).2 (hf.restrict Sum.inl_injective)]

end
end ZilberPink.Legendre.ModularDescent

/-!
# Prescribed coincidences for irreducible weight-zero factors

Pass to the moving adjoint separately for each Legendre variation,
keeping the generic and pointwise orbit dimensions of all joint systems.
-/

namespace ZilberPink.Coordinates.PairProjector

open Function Set WeightedVariation IrreducibleFactors SpinSweep Fuchsian.SpinSquare
open Legendre.Factors
noncomputable section

private theorem preserve_list {S : ModelObj} {I : Type} {w v : ℤ}
    {U : I → WeightedVariation S.M w} {W : I → WeightedVariation S.M v}
    (h : ∀ i, Preserves (B:=S) (U i) (W i)) (L : List I) :
    Preserves (B:=S) (sum (L.map U)) (sum (L.map W)) := by
  induction L with
  | nil => exact Preserves.of_both (representation_empty _ _) (representation_empty _ _)
  | cons i _ ih => exact (h i).plus ih

theorem realize_split_factors {k : ℕ} (b : Fin k → Fin k) :
    ∃ (p : PrimeChart.Pol 1) (hp : p ≠ 0), let S := AffinePrincipal.obj p hp
      ∃ (x : S.X) (W : Fin k → WeightedVariation S.M 0),
        (∀ i, Factor (B:=S) x (W i) ∧ SplitTernary (S:=S) (W i) ∧
          NeatLevel ((W i).V.monodromyGroup x)) ∧
        ∀ (n : ℕ) (e : Fin n → Fin k),
          (sum (List.ofFn (W ∘ e))).V.data.a (whole S.X) = (range e).ncard ∧
            (sum (List.ofFn (W ∘ e))).V.pointOrbitRank x = (range (b ∘ e)).ncard := by
  obtain ⟨p,hp,x,U,hU,hu⟩ := Legendre.ModularDescent.realize_classes b
  let S := AffinePrincipal.obj p hp
  let E := fun i => elliptic (U i)
  let D := fun i => Classical.choice ((E i).V.exists_monodromySplit_smooth S.smooth x)
  let W := fun i => (D i).moving.weighted
  refine ⟨p,hp,x,W,fun i => ?_,fun n e => ?_⟩
  · exact ⟨factor_of_two (B:=S) (D i) (hU i).1,elliptic_split (S:=S) (D i) (hU i).1,
      (hU i).2.moving (D i)⟩
  have he (i) : Preserves (B:=S) (E i) (W i) := by
    apply Preserves.moving (B:=S) (D i)
    have hpos : 0 < (E i).V.data.p (whole S.X) := (hU i).1
    have hl := (E i).V.domain_le_one_low_rank (show (E i).r ≤ 3 from Nat.le_succ 2) (whole S.X)
    omega
  have hv := preserve_list he (List.ofFn e)
  rw [List.map_ofFn,List.map_ofFn] at hv
  have hd := hv.orbit (whole S.X)
  have hx := hv.point_eq x
  exact ⟨hd.symm.trans (hu n e).1, hx.symm.trans (hu n e).2⟩

end
end ZilberPink.Coordinates.PairProjector

/-!
# Four independent slots becoming two pairs

Removing any one slot retains both pointwise classes. Consequently
the selected matching with loss two uses all four slots.
-/

namespace ZilberPink.Coordinates.PairProjector

open Set WeightedVariation IrreducibleFactors

def patternFour : Fin 4 → Fin 4 := ![0,0,2,2]

private theorem range_size {n : ℕ} (e : Fin n → Fin 4) :
    (range e).ncard = (Finset.univ.image e).card := by
  rw [←ncard_coe_finset,Finset.coe_image,Finset.coe_univ,image_univ]

private theorem pattern_size : (range patternFour).ncard = 2 := by
  rw [range_size]
  decide

private theorem retained_size (i : Fin 4) : (range (patternFour ∘ i.succAbove)).ncard = 2 := by
  rw [range_size]
  fin_cases i <;> decide

open Classical PairLoss Fuchsian.SpinSquare
noncomputable section
variable {B : ModelObj} {x z : B.X}

private theorem realized_matching (hd : sdim (whole B.X) = 1) (W : Fin 4 → WeightedVariation B.M 0)
    (h : ∀ i, Factor (B:=B) z (W i))
    (hall : ∀ (n : ℕ) (e : Fin n → Fin 4),
      (sum (List.ofFn (W ∘ e))).V.data.a (whole B.X) = (range e).ncard ∧
      (sum (List.ofFn (W ∘ e))).V.pointOrbitRank x = (range (patternFour ∘ e)).ncard) :
    (List.ofFn W).Nodup ∧ sizeTest (B:=B) z 1 (List.ofFn W).toFinset ∧ (sum (List.ofFn W)).V.data.a (whole B.X) = 4 ∧
      (sum (List.ofFn W)).V.pointOrbitRank x = 2 ∧ x ∈ matchingDrops (B:=B) 1 (List.ofFn W) := by
  classical
  let L := List.ofFn W
  obtain ⟨ha,hb⟩ : (sum L).V.data.a (whole B.X) = 4 ∧ (sum L).V.pointOrbitRank x = 2 := by
    simpa only [Function.comp_id,range_id,ncard_univ,Nat.card_fin,pattern_size,Nat.cast_ofNat] using hall 4 id
  have hx : x ∈ PointExcess.drops False (sum L).V (whole B.X) 1 := by
    refine ⟨mem_univ _,False.elim,?_⟩
    rw [Variation.source_defect_sdim,hd,ha,hb]
    norm_num
  have hh : ∀ U ∈ L, U.V.FullMonodromyLie B.smooth z := by
    intro U hU
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hU
    exact (h i).full
  obtain ⟨H,hH,hsize,hm⟩ := select_matching (d:=1) (by decide) hd L hh hx
  let f := score (w:=0) (point x) (whole B.X)
  have hlow : 2 ≤ f H := by
    have := hm.1.2.2
    rw [Variation.source_defect_sdim,hd] at this
    unfold f score loss
    rw [Variation.domain_point]
    omega
  have necessary (i : Fin 4) : W i ∈ H ∧ ∀ j, W j = W i → j = i := by
    let K := List.ofFn (W ∘ i.succAbove)
    have hsmall : f K.toFinset = 1 := by
      obtain ⟨ha,hb⟩ := hall 3 i.succAbove
      unfold f K
      rw [score_list (le_whole (point x)),loss,Variation.domain_point,ha,hb,retained_size,
        ncard_range_of_injective Fin.succAbove_right_injective,Nat.card_fin]
      norm_num
    have hn : ¬ H ⊆ K.toFinset := fun he => by
      have : f H ≤ f K.toFinset := score_mono (le_whole (point x)) he
      omega
    obtain ⟨U,hu,hv⟩ := Finset.not_subset.mp hn
    have he (j : Fin 4) (hj : W j = U) : j = i := by
      by_contra hn
      obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hn
      exact hv (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨l,(congrArg W hl).trans hj⟩))
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp (hH hu))
    have h' : W i = U := by rw [←he j hj,hj]
    exact ⟨h'.symm ▸ hu,fun k hk => he k (hk.trans h')⟩
  have hn : L.Nodup := List.nodup_ofFn.mpr fun i j he => (necessary j).2 i he
  have he : H = L.toFinset := Finset.Subset.antisymm hH fun U hU => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hU)
    exact (necessary i).1
  refine ⟨hn,he ▸ hsize,ha,hb,hx,fun hl => ?_⟩
  have hc : H.toList.length = 2*(1+1) := by
    rw [Finset.length_toList,he,List.toFinset_card_of_nodup hn]
    exact hl
  simpa only [Finset.toList_toFinset,he] using hm.2 hc

/-- The sharp matching test occurs in the proved split case.
The four distinct factors have neat monodromy. Their sum
has generic Hodge orbit dimension four.
At the indicated point the dimension drops by precisely two.
The same denominator bound covers all points of positive excess. -/
theorem exists_split_matching :
    ∃ (p : PrimeChart.Pol 1) (hp : p ≠ 0), let S := AffinePrincipal.obj p hp
      ∃ (x : S.X) (L : List (WeightedVariation S.M 0)),
        L.length = 4 ∧ L.Nodup ∧
        (∀ T ∈ L, Factor (B:=S) x T ∧ SplitTernary (S:=S) T ∧ NeatLevel (T.V.monodromyGroup x)) ∧
        sizeTest (B:=S) x 1 L.toFinset ∧
        (sum L).V.data.a (whole S.X) = 4 ∧ (sum L).V.pointOrbitRank x = 2 ∧
        x ∈ matchingDrops (B:=S) 1 L ∧
        Bound (B:=S) L (whole S.X) (PointExcess.drops False (sum L).V (whole S.X) 1) := by
  obtain ⟨p,hp,x,W,h,hr⟩ := realize_split_factors patternFour
  let S := AffinePrincipal.obj p hp
  let L := List.ofFn W
  have hL : ∀ T ∈ L, Factor (B:=S) x T ∧ SplitTernary (S:=S) T ∧
      NeatLevel (T.V.monodromyGroup x) := by
    intro T hT
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hT
    exact h i
  obtain ⟨hn,hs,ha,hb,hx⟩ := realized_matching (B:=S) (AffinePrincipal.dimension p hp) W
    (fun i => (h i).1) hr
  exact ⟨p,hp,x,L,List.length_ofFn,hn,hL,hs,ha,hb,hx,
    split_ternary_principal p hp L (fun T hT _ => (hL T hT).2.1) _⟩

end
end ZilberPink.Coordinates.PairProjector

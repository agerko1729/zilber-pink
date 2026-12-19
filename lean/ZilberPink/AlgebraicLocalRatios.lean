import ZilberPink.AlgebraicLocalGerm

/-!
# The local ring is independent of the projective chart

In every chart through the point the image in the ring of germs
is exactly the set of local polynomial fractions with denominator
nonvanishing at the point. Changing charts preserves this image.
-/

namespace ZilberPink.Coordinates.ProjectiveModel
open Set Filter ComplexGerms
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    (Y : Subvariety X) {x : X} (hx : x ∈ (Y : Set X)) {j : Fin n} (hj : M.rep x j ≠ 0)
open MvPolynomial

theorem mem_localGerm_range (a : Germ (𝓝[(Y : Set X)] x) ℂ) :
    a ∈ (M.localGerm Y hx hj).range ↔ ∃ p q : PrimeChart.Pol n, eval (M.chart j x) q ≠ 0 ∧
      a = M.ratioGerm Y x j p q := by
  let P := M.chartPoint Y hx hj
  let I := M.chartPointIdeal Y hx hj
  let f := algebraMap (PrimeChart.Coord P) (M.localRing Y hx hj)
  have hm (p : PrimeChart.Pol n) :
      M.localGerm Y hx hj (f (PrimeChart.coordMap P p)) = M.polynomialGerm Y x j p :=
    (M.localGerm_map Y hx hj _).trans (M.coordGerm_mk Y hx hj p)
  have hi (q : PrimeChart.Pol n) : PrimeChart.coordMap P q ∈ I.primeCompl ↔ eval (M.chart j x) q ≠ 0 := by
    change PrimeChart.character P (M.mem_chartPoint Y hx hj) (PrimeChart.coordMap P q) ≠ 0 ↔ _
    rw [PrimeChart.character_coordMap]
  have he (v : M.localRing Y hx hj) (p q : PrimeChart.Pol n) (hq : eval (M.chart j x) q ≠ 0)
      (hv : v * f (PrimeChart.coordMap P q) = f (PrimeChart.coordMap P p)) :
      M.localGerm Y hx hj v = M.ratioGerm Y x j p q := by
    have hunit : IsUnit (M.polynomialGerm Y x j q) := M.coordGerm_units Y hx hj ⟨_,(hi q).mpr hq⟩
    apply hunit.mul_right_cancel
    rw [M.ratioGerm_mul Y hj hq,← hm,← map_mul,hv,hm]
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨⟨b,c⟩,hv⟩ := IsLocalization.surj I.primeCompl v
    let p := PrimeChart.liftCoord P b
    let q := PrimeChart.liftCoord P c.val
    have hq : eval (M.chart j x) q ≠ 0 := (hi q).mp (by
      rw [show PrimeChart.coordMap P q = c.val from PrimeChart.coordMap_liftCoord P _]
      exact c.property)
    refine ⟨p,q,hq,he v p q hq ?_⟩
    simp only [p,q,PrimeChart.coordMap_liftCoord]
    exact hv
  rintro ⟨p,q,hq,rfl⟩
  let c : I.primeCompl := ⟨_,(hi q).mpr hq⟩
  let v := IsLocalization.mk' (M.localRing Y hx hj) (PrimeChart.coordMap P p) c
  exact ⟨v,he v p q hq (IsLocalization.mk'_spec _ _ c)⟩

variable {i : Fin n} (hi : M.rep x i ≠ 0)

private theorem range_le : (M.localGerm Y hx hj).range ≤ (M.localGerm Y hx hi).range := by
  intro a ha
  obtain ⟨p,q,hq,rfl⟩ := (M.mem_localGerm_range Y hx hj a).mp ha
  let U := {y | M.rep y i ≠ 0} ∩ {y | M.rep y j ≠ 0 → eval (M.chart j y) q = 0}ᶜ
  have hU : U ∈ 𝓝 x := ((M.isOpen_chartDomain i).inter (M.isClosed_chart_equation j q).isOpen_compl).mem_nhds
    ⟨hi,fun h => hq (h hj)⟩
  have hr (u : PrimeChart.Pol n) : ∃ P D : PrimeChart.Pol n, ∀ y ∈ U,
      eval (M.chart i y) D ≠ 0 ∧ eval (M.chart j y) u = eval (M.chart i y) P / eval (M.chart i y) D := by
    apply ratio_of_polynomial
    intro k
    refine ⟨MvPolynomial.X k,MvPolynomial.X j,fun y hy => ?_⟩
    have hj' : M.rep y j ≠ 0 := fun h => hy.2 fun hn => (hn h).elim
    rw [eval_X,eval_X]
    exact ⟨div_ne_zero hj' hy.1,(div_div_div_cancel_right₀ hy.1 _ _).symm⟩
  obtain ⟨P,D,hp⟩ := hr p
  obtain ⟨Q,E,hq'⟩ := hr q
  have he (y : X) (hy : y ∈ U) :
      eval (M.chart i y) (D * Q) ≠ 0 ∧
      eval (M.chart j y) p / eval (M.chart j y) q =
        eval (M.chart i y) (P * E) / eval (M.chart i y) (D * Q) := by
    obtain ⟨hD,hP⟩ := hp y hy
    obtain ⟨hE,hQ⟩ := hq' y hy
    have hn : eval (M.chart i y) Q ≠ 0 := fun he => hy.2 fun _ => by rw [hQ,he,zero_div]
    rw [map_mul,map_mul,hP,hQ]
    exact ⟨mul_ne_zero hD hn,by field_simp⟩
  apply (M.mem_localGerm_range Y hx hi _).mpr
  refine ⟨P*E,D*Q,(he x (mem_of_mem_nhds hU)).1,Germ.coe_eq.mpr ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with y hy
  exact (he y hy).2

theorem localGerm_range_eq : (M.localGerm Y hx hj).range = (M.localGerm Y hx hi).range :=
  le_antisymm (M.range_le Y hx hj hi) (M.range_le Y hx hi hj)

def localGermEquiv : M.localRing Y hx hj ≃+* (M.localGerm Y hx hj).range :=
  RingEquiv.ofBijective (M.localGerm Y hx hj).rangeRestrict
    ⟨fun _ _ he => M.localGerm_injective Y hx hj (congrArg Subtype.val he),
      (M.localGerm Y hx hj).rangeRestrict_surjective⟩

def localRingEquiv : M.localRing Y hx hj ≃+* M.localRing Y hx hi :=
  (M.localGermEquiv Y hx hj).trans
    ((RingEquiv.subringCongr (M.localGerm_range_eq Y hx hj hi)).trans (M.localGermEquiv Y hx hi).symm)

theorem localGerm_equiv (v : M.localRing Y hx hj) :
    M.localGerm Y hx hi (M.localRingEquiv Y hx hj hi v) = M.localGerm Y hx hj v := by
  let b := RingEquiv.subringCongr (M.localGerm_range_eq Y hx hj hi) (M.localGermEquiv Y hx hj v)
  exact congrArg Subtype.val ((M.localGermEquiv Y hx hi).apply_symm_apply b)

end
end ZilberPink.Coordinates.ProjectiveModel

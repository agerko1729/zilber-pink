import ZilberPink.BKUSupportRank
import ZilberPink.OrbitLoss.Filtration

/-!
# Horizontal incidence at an isolated fiber

If `(FPQ, u)` has an isolated fiber at zero, it has injective
derivative arbitrarily nearby. After translation to the identity
the matrix component lies in the ambient Lie algebra and is
horizontal modulo the subgroup Lie algebra.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set Filter Module Matrix
open scoped Topology Matrix.Norms.Frobenius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {r k : ℕ} {G H : Set (Mat r)} {a : Fin r → ℤ} {B : Mat r}

private theorem injective_near [FiniteDimensional ℂ E]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    {A : E → Y} (ha : AnalyticAt ℂ A 0) (hi : ∀ᶠ t in 𝓝 0, A t = A 0 → t = 0) :
    ∃ᶠ t in 𝓝 0, Function.Injective (fderiv ℂ A t) := by
  let i := (finBasis ℂ E).equivFun.symm.toContinuousLinearEquiv
  let o := (finBasis ℂ Y).equivFun.toContinuousLinearEquiv
  let R := o ∘ A ∘ i
  have hr : AnalyticAt ℂ R 0 := (o.analyticAt _).comp (ha.comp_of_eq (i.analyticAt _) (map_zero i))
  have ht : Tendsto i (𝓝 0) (𝓝 0) := by simpa only [map_zero] using i.continuous.tendsto 0
  have hz : ∀ᶠ t in 𝓝 0, R t = R 0 → t = 0 := by
    filter_upwards [ht.eventually hi] with t h he
    apply i.injective
    rw [map_zero]
    apply h
    simpa only [Function.comp_apply, map_zero] using o.injective he
  intro hn
  obtain ⟨t, h, ha', hn'⟩ := ((injective_near_isolated_fiber hr hz).and_eventually
    (ht.eventually (ha.eventually_analyticAt.and hn))).exists
  have hd := (o.hasFDerivAt.comp t (ha'.differentiableAt.hasFDerivAt.comp t i.hasFDerivAt)).fderiv
  change fderiv ℂ R t = _ at hd
  rw [hd] at h
  apply hn'
  intro x y he
  obtain ⟨u, rfl⟩ := i.surjective x
  obtain ⟨v, rfl⟩ := i.surjective y
  exact congrArg i (h (congrArg o he))

private theorem translated_derivative (g : RationalGroup G) {F : E → Mat r} {t : E}
    (hf : AnalyticAt ℂ F t) (hm : ∀ᶠ x in 𝓝 t, F x ∈ G) {L R : Mat r}
    (hl : L ∈ G) (hr : R ∈ G) (he : L * F t * R = 1) (v : E) :
    L * fderiv ℂ F t v * R ∈ lieSpace g := by
  let q := fun s : ℂ => t + s • v
  have hq : AnalyticAt ℂ q 0 := analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
  have h₀ : q 0 = t := by simp [q]
  have hd : HasDerivAt q v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t
  let A := fun s => L * F (q s) * R
  have ha : AnalyticAt ℂ A 0 :=
    (analyticAt_const.fun_mul (hf.comp_of_eq hq h₀)).fun_mul analyticAt_const
  have hv : HasDerivAt A (L * fderiv ℂ F t v * R) 0 :=
    ((hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm).const_mul L).mul_const R
  refine ⟨A, by simpa only [A, h₀] using he, ?_, fun i j => ?_⟩
  · have ht : Tendsto q (𝓝 0) (𝓝 t) := by simpa only [h₀] using hq.continuousAt.tendsto
    exact (ht.eventually hm).mono fun _ h => g.mul_mem _ (g.mul_mem _ hl _ h) _ hr
  let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  exact ⟨(p.analyticAt _).comp ha, (p.hasFDerivAt.comp_hasDerivAt 0 hv).deriv⟩

private theorem parabolic_derivative (hb : B.det ≠ 0) {P : E → Mat r} {t : E}
    (hp : AnalyticAt ℂ P t) (hm : ∀ᶠ x in 𝓝 t, P x ∈ parabolicSpace a B) (v : E) :
    fderiv ℂ P t v ∈ parabolicSpace a B := by
  let L := (lowerCoordinates a B).toContinuousLinearMap
  have h := lowerCoordinates_eq_zero_iff a B
  have he : L ∘ P =ᶠ[𝓝 t] fun _ => 0 :=
    hm.mono fun x hx => (h (P x) (isUnit_iff_ne_zero.mpr hb)).mpr hx
  have hz := (L.hasFDerivAt.comp t hp.differentiableAt.hasFDerivAt).fderiv
  rw [he.fderiv_eq, fderiv_const_apply] at hz
  exact (h _ (isUnit_iff_ne_zero.mpr hb)).mp (DFunLike.congr_fun hz.symm v)

theorem incidence [FiniteDimensional ℂ E] (g : RationalGroup G) (h : RationalGroup H)
    (hsub : H ⊆ G) (hb : B.det ≠ 0) {F P Q : E → Mat r} {u : E → Vec k}
    (hf : AnalyticAt ℂ F 0) (hp : AnalyticAt ℂ P 0) (hq : AnalyticAt ℂ Q 0)
    (hu : AnalyticAt ℂ u 0)
    (hm : ∀ᶠ t in 𝓝 0, F t ∈ G ∧ P t ∈ G ∧ Q t ∈ H ∧ P t ∈ parabolicSpace a B ∧
      ∀ v, (F t)⁻¹ * fderiv ℂ F t v ∈ horizontalSpace a B)
    (hi : ∀ᶠ t in 𝓝 0, F t * P t * Q t = F 0 * P 0 * Q 0 → u t = u 0 → t = 0) :
    finrank ℂ E ≤ finrank ℂ ↥(lieSpace g ⊓ (lieSpace h ⊔ horizontalSpace a B)) + k := by
  let f := fun t => F t * P t * Q t
  let A := fun t => (f t, u t)
  have ha : AnalyticAt ℂ A 0 := ((hf.fun_mul hp).fun_mul hq).prod hu
  have h₀ : ∀ᶠ t in 𝓝 0, A t = A 0 → t = 0 :=
    hi.mono fun _ ht he => ht (congrArg Prod.fst he) (congrArg Prod.snd he)
  obtain ⟨t, hinj, hF, hP, hQ, hU, hn⟩ := ((injective_near ha h₀).and_eventually
    (hf.eventually_analyticAt.and (hp.eventually_analyticAt.and
      (hq.eventually_analyticAt.and (hu.eventually_analyticAt.and (eventually_eventually_nhds.mpr hm)))))).exists
  obtain ⟨hft, hpt, hqt, hpar, hhor⟩ := hn.self_of_nhds
  have hf' := isUnit_iff_ne_zero.mpr (g.det_ne hft)
  have hp' := isUnit_iff_ne_zero.mpr (g.det_ne hpt)
  have hq' := isUnit_iff_ne_zero.mpr (h.det_ne hqt)
  let L := (P t)⁻¹ * (F t)⁻¹
  let R := (Q t)⁻¹
  have hL : L ∈ G := g.mul_mem _ (g.inv_mem hpt) _ (g.inv_mem hft)
  have hR : R ∈ H := h.inv_mem hqt
  have hbase : L * f t * R = 1 := by
    simp only [f, L, R, mul_assoc, mul_nonsing_inv _ hq', mul_one,
      nonsing_inv_mul_cancel_left _ _ hf', nonsing_inv_mul _ hp']
  let D := (sandwich L R).comp (fderiv ℂ f t).toLinearMap
  have hft' : AnalyticAt ℂ f t := (hF.fun_mul hP).fun_mul hQ
  have hfg : ∀ᶠ s in 𝓝 t, f s ∈ G :=
    hn.mono fun _ ht => g.mul_mem _ (g.mul_mem _ ht.1 _ ht.2.1) _ (hsub ht.2.2.1)
  let W := lieSpace g ⊓ (lieSpace h ⊔ horizontalSpace a B)
  have hD (v) : D v ∈ W := by
    refine ⟨translated_derivative g hft' hfg hL (hsub hR) hbase v, ?_⟩
    have heq : D v = fderiv ℂ Q t v * R +
        ((P t)⁻¹ * fderiv ℂ P t v + (P t)⁻¹ * ((F t)⁻¹ * fderiv ℂ F t v) * P t) := by
      have hder := ((hF.differentiableAt.hasFDerivAt.fun_mul' hP.differentiableAt.hasFDerivAt).fun_mul'
        hQ.differentiableAt.hasFDerivAt).fderiv
      change L * fderiv ℂ f t v * R = _
      change fderiv ℂ f t = _ at hder
      rw [hder]
      change L * (F t * P t * fderiv ℂ Q t v +
        (F t * fderiv ℂ P t v + fderiv ℂ F t v * P t) * Q t) * R = _
      simp only [L, R, mul_add, add_mul, mul_assoc, mul_nonsing_inv _ hq', mul_one,
        nonsing_inv_mul_cancel_left _ _ hf', nonsing_inv_mul_cancel_left _ _ hp']
    rw [heq]
    apply Submodule.add_mem_sup
    · have hqg := translated_derivative h hQ (hn.mono fun _ hh => hh.2.2.1)
        h.one_mem hR (by rw [one_mul]; exact mul_nonsing_inv _ hq') v
      simpa only [one_mul] using hqg
    apply (horizontalSpace a B).add_mem
    · exact parabolic_le_horizontal a hb (Fuchsian.CurveSymmetry.parabolic_mul
        (parabolic_inv hp'.ne_zero hpar) (parabolic_derivative hb hP (hn.mono fun _ hh => hh.2.2.2.1) v))
    exact horizontalSpace_conjugate hb hp'.ne_zero hpar (hhor v)
  let T := (D.codRestrict W hD).prod (fderiv ℂ u t).toLinearMap
  have hTi : Function.Injective T := by
    intro v w he
    have h₁ := congrArg (fun p => p.1.val) he
    change L * fderiv ℂ f t v * R = L * fderiv ℂ f t w * R at h₁
    have h₂ : fderiv ℂ f t v = fderiv ℂ f t w := by
      have hh := congrArg (fun X => L⁻¹ * X * R⁻¹) h₁
      simpa only [mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.det_ne hR)),
        mul_one, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (g.det_ne hL))] using hh
    apply hinj
    have hA := (hft'.differentiableAt.hasFDerivAt.prodMk hU.differentiableAt.hasFDerivAt).fderiv
    rw [hA]
    have h₃ : fderiv ℂ u t v = fderiv ℂ u t w := congrArg Prod.snd he
    exact Prod.ext h₂ h₃
  simpa only [finrank_prod, finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hTi

end ZilberPink.Coordinates.OrbitLoss

/-!
## A codimension bound for horizontal intersections

Use local coordinates along the proposed intersection to isolate
a point. Add the ambient parabolic and the subgroup flag directions
as independent variables, exponentiate them and apply the rank
bound to the resulting group-valued incidence map.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Matrix Set Filter Module NormedSpace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {d k r : ℕ}

private theorem directions (P J : Submodule ℂ (Mat r)) :
    ∃ N ≤ J, Disjoint N P ∧ (finrank ℂ N : ℤ) = Filtered.rank P J := by
  obtain ⟨K, hK⟩ := (J ⊓ P).exists_isCompl
  let N := J ⊓ K
  have hi : Disjoint N P := Submodule.disjoint_def.mpr fun x hx hp =>
    Submodule.disjoint_def.mp hK.disjoint x ⟨hx.1, hp⟩ hx.2
  have he : J ⊓ P ⊔ N = J := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx => ?_
    have ht : x ∈ J ⊓ P ⊔ K := by rw [hK.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨v, hv, u, hu, e⟩ := Submodule.mem_sup.mp ht
    have hu' : u ∈ J := by rw [←add_sub_cancel_left v u, e]; exact J.sub_mem hx hv.1
    exact Submodule.mem_sup.mpr ⟨v, hv, u, ⟨hu', hu⟩, e⟩
  refine ⟨N, inf_le_left, hi, ?_⟩
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (J ⊓ P) N
  rw [he, (hi.symm.mono_left inf_le_right).eq_bot, finrank_bot] at hr
  unfold Filtered.rank
  omega

/-- Near zero, inverse exponentials have opposite logarithms. -/
private theorem isolated_exp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S T : E →L[ℂ] Mat r) :
    ∀ᶠ t in 𝓝 0, exp (S t) * exp (T t) = 1 → S t = -T t := by
  let I := ContinuousLinearEquiv.refl ℂ (Mat r)
  have hd : HasStrictFDerivAt exp I.toContinuousLinearMap 0 := by
    have he : fderiv ℂ exp 0 = I.toContinuousLinearMap := hasFDerivAt_exp_zero.fderiv
    rw [←he]
    exact (exp_analytic _).hasStrictFDerivAt
  have hl (U : E →L[ℂ] Mat r) : Tendsto U (𝓝 0) (𝓝 0) := by
    simpa using U.continuous.tendsto 0
  filter_upwards [(hl S).eventually hd.eventually_left_inverse,
    (hl (-T)).eventually hd.eventually_left_inverse] with t hs ht h
  have e : exp (S t) = exp (- T t) := by
    have he : exp (T t) * exp (-T t) = 1 := by
      rw [←Matrix.exp_add_of_commute _ _ (Commute.refl (T t)).neg_right, add_neg_cancel, exp_zero]
    rw [←mul_one (exp (S t)), ←he, ←mul_assoc, h, one_mul]
  exact hs.symm.trans ((congrArg (hd.localInverse exp I 0) e).trans ht)

/-- Dimension of the induced filtration quotient `F⁻¹ / F⁰`. -/
def horizontalRank (a : Fin r → ℤ) (B : Mat r) (J : Submodule ℂ (Mat r)) : ℤ :=
  Filtered.rank (parabolicSpace a B) (J ⊓ horizontalSpace a B)

/-- Orbit rank loss splits into horizontal rank loss and codimension
modulo the subgroup and the horizontal directions. -/
theorem horizontalRank_sub {G H : Submodule ℂ (Mat r)} (hl : H ≤ G)
    (a : Fin r → ℤ) {B : Mat r} (hb : B.det ≠ 0) :
    horizontalRank a B G - horizontalRank a B H =
      Filtered.rank (parabolicSpace a B) G - Filtered.rank (parabolicSpace a B) H -
        Filtered.rank (H ⊔ horizontalSpace a B) G := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq G (horizontalSpace a B)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq H (horizontalSpace a B)
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq G (H ⊔ horizontalSpace a B)
  rw [← sup_assoc, sup_eq_left.mpr hl] at h₃
  unfold horizontalRank Filtered.rank
  rw [inf_assoc G, inf_assoc H, inf_eq_right.mpr (parabolic_le_horizontal a hb)]
  omega

theorem codimension_of_isolated {G H : Set (Mat r)} (g : RationalGroup G) (h : RationalGroup H)
    (hsub : H ⊆ G) {B : Mat r} (hb : B.det ≠ 0) (a : Fin r → ℤ)
    {F : Vec d → Mat r} {u : Vec d → Vec k}
    (ha : AnalyticAt ℂ F 0) (h₀ : F 0 = 1) (hu : AnalyticAt ℂ u 0)
    (hm : ∀ᶠ t in 𝓝 0, F t ∈ G ∧ ∀ v, (F t)⁻¹ * fderiv ℂ F t v ∈ horizontalSpace a B)
    (hi : ∀ᶠ t in 𝓝 0, u t = u 0 →
      (∃ Q ∈ H, ∀ p, step a (F t * B) p = step a (Q * B) p) → t = 0) :
    (d : ℤ) - k ≤ horizontalRank a B (lieSpace g) - horizontalRank a B (lieSpace h) := by
  let P := parabolicSpace a B
  let L := lieSpace g ⊓ P
  obtain ⟨N, hn, hp, hr⟩ := directions P (lieSpace h)
  let E := Vec d × L × N
  let q : E →L[ℂ] Vec d := ContinuousLinearMap.fst ℂ (Vec d) (L × N)
  let R := ContinuousLinearMap.snd ℂ (Vec d) (L × N)
  let S : E →L[ℂ] Mat r := L.subtypeL.comp ((ContinuousLinearMap.fst ℂ L N).comp R)
  let T : E →L[ℂ] Mat r := N.subtypeL.comp ((ContinuousLinearMap.snd ℂ L N).comp R)
  have hs (t : E) : S t ∈ L := t.2.1.property
  have ht (t : E) : T t ∈ N := t.2.2.property
  have hq : Tendsto q (𝓝 0) (𝓝 0) := by simpa using q.continuous.tendsto 0
  suffices he : finrank ℂ E ≤ finrank ℂ ↥(lieSpace g ⊓ (lieSpace h ⊔ horizontalSpace a B)) + k by
    rw [horizontalRank_sub (lieSpace_mono h g hsub) a hb, ← hr]
    unfold Filtered.rank
    simp only [E, L, P, finrank_prod, finrank_pi, Fintype.card_fin] at he
    omega
  refine incidence (E := E) (F := F ∘ q) (P := exp ∘ S) (Q := exp ∘ T) (u := u ∘ q) g h hsub hb
    (ha.comp_of_eq (q.analyticAt _) (map_zero q)) ((exp_analytic _).comp (S.analyticAt _))
    ((exp_analytic _).comp (T.analyticAt _)) (hu.comp_of_eq (q.analyticAt _) (map_zero q)) ?_ ?_
  · filter_upwards [hq.eventually hm, hq.eventually ha.eventually_analyticAt] with t hh hh'
    refine ⟨hh.1, g.exp_mem (hs t).1, h.exp_mem (hn (ht t)), exp_mem_parabolic (hs t).2, fun v => ?_⟩
    have eq := DFunLike.congr_fun (hh'.differentiableAt.hasFDerivAt.comp t q.hasFDerivAt).fderiv v
    exact (iff_of_eq (congrArg (fun Z : Mat r => (F (q t))⁻¹ * Z ∈ horizontalSpace a B) eq)).mpr
      (hh.2 (q v))
  filter_upwards [hq.eventually hi, isolated_exp S T] with t h₁ h₂ hx hy
  simp only [Function.comp_apply, map_zero, exp_zero, mul_one, h₀] at hx hy
  have hmem := h.exp_mem (hn (ht t))
  have hq' : q t = 0 := by
    refine h₁ hy ⟨_, h.inv_mem hmem, fun p => ?_⟩
    have e := Matrix.inv_eq_left_inv hx
    rw [e, mul_assoc]
    exact step_mul_congr (F (q t)) (step_exp_mul (hs t).2 p).symm
  rw [hq', h₀, one_mul] at hx
  have e := h₂ hx
  have hT : T t = 0 := Submodule.disjoint_def.mp hp (T t) (ht t)
    (P.neg_mem_iff.mp ((iff_of_eq (congrArg (fun Z : Mat r => Z ∈ P) e)).mp (hs t).2))
  have hS : S t = 0 := e.trans ((congrArg Neg.neg hT).trans neg_zero)
  exact Prod.ext hq' (Prod.ext (Subtype.ext hS) (Subtype.ext hT))

end
end ZilberPink.Coordinates.OrbitLoss

import ZilberPink.GlobalCounts.Interpolation
import ZilberPink.GlobalCounts.Strips

/-!
# Counting on compact sets with several logarithms

We count distinct observed values with the parameter fixed, imposing
a height bound on the rational witness coordinates. Use induction on
the number of logarithms and on the algebraic dimension allowed by
the current polynomial cut. On a sheet, stationarity bounds the
number of values, an integral relation reduces to strips, or
interpolation lowers the dimension of the cut.

The exponent in `MultiLog.compact` is independent of the exponent in
the height bound. The threshold and the multiplicative constant may
depend on that exponent and the fixed analytic data.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Filter Set ComplexGerms Weierstrass
open scoped Topology
noncomputable section
namespace Cuts
open Module
variable {n s k : ℕ} {W : Set (Vec n)} {w : Vec n → Vec s} {p : Vec n → Vec k}

/-- Include the coefficients of the polynomial cut as auxiliary analytic parameters. -/
theorem family_sheets (hW : ZerosAt W 0) (hw : AnalyticAt ℂ w 0) (hp : AnalyticAt ℂ p 0)
    {I : Type} (L : Ultrafilter I) {b : ℕ} {a : I → Vec (size s b)} {x : I → Vec n}
    {c : Vec (size s b)} (ha : Tendsto a L (𝓝 c)) (hx : Tendsto x L (𝓝 0))
    (hs : ∀ᶠ i in (L : Filter I), x i ∈ W ∧ w (x i) ∈ roots (a i)) :
    ∃ (u : ℕ) (y : I → Vec u) (V : Set (Vec u × Vec n)), Nonempty (Sheets L y x V) ∧
      (∀ i z, (y i,z) ∈ V → (z ∈ W ∧ w z ∈ roots (a i)) ∧ p z = p (x i)) ∧
      (∀ i j, y i = y j ↔ a i = a j ∧ p (x i) = p (x j)) := by
  classical
  let E := Vec (size s b) × Vec k
  let e := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let A := Vec (finrank ℂ E)
  let t := fun i => e (a i - c, p (x i) - p 0)
  let f : A × Vec n → Vec (size s b) × Vec n := fun z => ((e.symm z.1).1, z.2)
  let g : A × Vec n → Vec k := fun z => p z.2 - (p 0 + (e.symm z.1).2)
  let R := f ⁻¹' fiber W w c ∩ {z | g z = 0}
  have ht : Tendsto t L (𝓝 0) := by
    have h₁ := ha.sub_const c
    have h₂ := (hp.continuousAt.tendsto.comp hx).sub_const (p 0)
    have hu : Tendsto (fun i => (a i-c, p (x i) - p 0)) L (𝓝 (0 : E)) := by
      simpa only [sub_self,Function.comp_apply,Prod.mk_zero_zero] using h₁.prodMk_nhds h₂
    simpa only [map_zero] using (e.continuous.tendsto 0).comp hu
  have hR : ZerosAt R 0 := by
    have hz : AnalyticAt ℂ (fun z : A × Vec n => e.symm z.1) 0 :=
      (e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst
    have hf : AnalyticAt ℂ f 0 := (analyticAt_fst.comp hz).prod analyticAt_snd
    have hg : AnalyticAt ℂ g 0 := (hp.comp_of_eq analyticAt_snd rfl).sub
      (analyticAt_const.add (analyticAt_snd.comp hz))
    apply ((show ZerosAt (fiber W w c) 0 from
      (hW.preimage analyticAt_snd rfl).inter (roots_equations hw c)).preimage hf (by simp [f])).inter
    refine ⟨Finset.univ.image (fun i z => g z i), ?_, ?_⟩
    · rintro _ h'
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h'
      exact analyticAt_pi_iff.mp hg j
    exact .of_forall fun y => by
      simp only [Finset.forall_mem_image,Finset.mem_univ,true_implies]
      change g y = 0 ↔ ∀ i, g y i = 0
      exact funext_iff
  have he i y : (t i,y) ∈ R ↔ (y ∈ W ∧ w y ∈ roots (a i)) ∧ p y = p (x i) := by
    change ((y ∈ W ∧ w y ∈ roots (c + (e.symm (t i)).1)) ∧ p y - (p 0 + (e.symm (t i)).2) = 0) ↔ _
    rw [show e.symm (t i) = (a i - c, p (x i) - p 0) from e.symm_apply_apply _]
    simp only [add_sub_cancel, sub_eq_zero]
  refine ⟨_, t, R,hasSheets n L t x ht hx hR (hs.mono fun i hi => (he i _).mpr ⟨hi,rfl⟩),
    fun i z => (he i z).mp, ?_⟩
  intro i j
  refine ⟨fun h => ⟨sub_left_inj.mp (congrArg Prod.fst (e.injective h)),
    sub_left_inj.mp (congrArg Prod.snd (e.injective h))⟩,fun h => ?_⟩
  unfold t
  rw [h.1,h.2]

end Cuts
end
end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Coordinates.HorizontalDimension.MultiLog
open Cuts Weierstrass Filter Set ComplexGerms Module
open scoped Topology
noncomputable section

/-- The extra unit bounds the loss from a logarithmic number of strips. -/
def price (e : ℕ) : ℕ → ℕ
  | 0 => e + 1
  | q+1 => 4*(q+1)+4 + price e q

private theorem price_le (e q : ℕ) : e + 1 ≤ price e q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [price]; omega

variable {k s j l m e q b n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {K S W : Set E} {v : E → Vec j} {w : E → Vec s} {p : E → Vec l} {t u : E → Vec k}
  {I : Type} {L : Ultrafilter I} {r : I → ℝ}

private theorem Stationary.sheet {d : ℕ} {A : Vec n → E} (hA : ∀ z, AnalyticAt ℂ A z)
    (hi : ∀ z, Function.Injective (fderiv ℂ A z)) {g : Vec d → Vec n} {y : Vec d}
    (hg : AnalyticAt ℂ g y) (hs : Stationary W v w p t u (A (g y)))
    (F : Vec n →L[ℂ] Vec d) {a : Vec (size s b)} (ha : Good q a)
    (hr : ∀ᶠ z in 𝓝 y, F (g z) = z ∧ (A (g z) ∈ W ∧ w (A (g z)) ∈ roots a) ∧
      p (A (g z)) = p (A (g y))) (hd : q+k ≤ d) : ∀ᶠ z in 𝓝 y, v (A (g z)) = v (A (g y)) := by
  let f := fun z => g (y + z)
  have hf : AnalyticAt ℂ f 0 := hg.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have h₀ : f 0 = g y := by simp [f]
  have ht : Tendsto (fun z : Vec d => y+z) (𝓝 0) (𝓝 y) := by simpa using (continuous_const_add y).tendsto 0
  have he := ht.eventually hr
  have hF := (F.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt).unique
    (((hasFDerivAt_id _).const_add y).congr_of_eventuallyEq (he.mono fun _ h => h.1))
  have hinj : Function.Injective (fderiv ℂ (A ∘ f) 0) := by
    rw [fderiv_comp 0 (hA _).differentiableAt hf.differentiableAt]
    exact (hi _).comp (Function.LeftInverse.injective
      (show Function.LeftInverse F (fderiv ℂ f 0) from fun x => DFunLike.congr_fun hF x))
  have hp : ∀ᶠ z in 𝓝 0, p (A (f z)) = p (A (f 0)) := by rw [h₀]; exact he.mono fun _ h => h.2.2
  have hv := hs ((hA _).comp hf) (congrArg A h₀) (he.mono fun _ h => h.2.1.1) hinj hp
    (ha.dim (he.mono fun _ h => h.2.1.2)) (0 : Fin 0 → Fin k → ℤ)
    linearIndependent_empty_type (.of_forall fun _ i => Fin.elim0 i) hd
  have hsub : Tendsto (fun z : Vec d => z-y) (𝓝 y) (𝓝 0) := by
    simpa only [sub_self] using (show Tendsto (fun z : Vec d => z) (𝓝 y) (𝓝 y) from tendsto_id).sub_const y
  simpa [f] using hsub.eventually hv

private def Strips (S : Set E) (v : E → Vec j) (w : E → Vec s) (p : E → Vec l)
    (t : E → Vec k) (m e : ℕ) : Prop :=
  ∀ c : Fin k → ℤ, c ≠ 0 → ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ {I : Type} (x : I → E) (F : Finset I),
    (∀ i∈F, x i ∈ S) → Single (p ∘ x) F → (∀ i∈F, BoundedRatios (w (x i)) (H^m)) →
    InjOn (v ∘ x) F →
    (∀ i∈F, ∀ j∈F, |∑ l, (c l : ℝ)*(Real.log ‖t (x i) l‖ - Real.log ‖t (x j) l‖)| ≤ 1) →
    (F.card : ℝ) ≤ B * H^e

private def Uniform (S : Set E) (v : E → Vec j) (w : E → Vec s) (p : E → Vec l)
    (m e q b : ℕ) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ {I : Type} (x : I → E) (F : Finset I),
    (∀ i∈F, x i ∈ S) → Single (p ∘ x) F → Eligible m 2 (v ∘ x) (w ∘ x) H F →
    Relations q b (fun i : F => w (x i.val)) → (F.card : ℝ) ≤ B * H^(price e q)

private def select {J : Type} (a : I → J) (r : I → ℝ) (m : ℕ) (v : I → Vec j)
    (w : I → Vec s) (H : ℝ) (E : Finset I) : Prop :=
  Single a E ∧ (∀ i ∈ E, r i = H) ∧ Eligible m 2 v w H E

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem strips {x : I → E} {J : Type} {a : I → J} {c : J → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hstrip : Strips S v w p t m e) (z : Fin k → ℤ) (hn : z ≠ 0)
    (hs : ∀ᶠ i in (L : Filter I), x i ∈ S)
    (ha : ∀ i j, a i = a j → p (x i) = p (x j))
    (hv : ∀ᶠ i in (L : Filter I), |(∑ l, (z l : ℝ)*Real.log ‖t (x i) l‖) - c (a i)| ≤ D * Real.log (r i)) :
    ∃ U ∈ L, PowerBound (select a r m (v ∘ x) (w ∘ x)) (price e q) U := by
  obtain ⟨B,hB,h⟩ := hstrip z hn
  let C := (2*D+1)*B
  have hC : B ≤ C := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨_, hs.and hv,C,hB.trans hC,fun H hH E hE he => ?_⟩
  have h₁ : 1 ≤ H := hB.trans (hC.trans hH)
  have h₂ : 0 ≤ C := zero_le_one.trans (hB.trans hC)
  rcases E.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp only [Finset.card_empty,Nat.cast_zero]; positivity
  have hb j (hj : j ∈ E) : |(∑ l, (z l : ℝ)*Real.log ‖t (x j) l‖) - c (a i)| ≤ D * Real.log H := by
    rw [← he.1 j hj i hi, ← he.2.1 j hj]
    exact (hE j hj).2
  obtain ⟨F,hsub,hcover,hcount,hpair⟩ := log_interval_cover E _ _ hD h₁ hb
  have hl A (hA : A ∈ F) : (A.card : ℝ) ≤ B*H^e := by
    have hs := hsub A hA
    refine h H (hC.trans hH) x A (fun j hj => (hE j (hs hj)).1)
      (fun i hi j hj => ha i j (he.1 i (hs hi) j (hs hj)))
      (fun i hi => he.2.2.1 (by decide) i (hs hi)) (he.2.2.2.mono hs) ?_
    simpa only [mul_sub, Finset.sum_sub_distrib] using hpair A hA
  calc
    (E.card : ℝ) ≤ F.card*(B*H^e) := card_cover F id hcover hl
    _ ≤ ((2*D+1)*H)*(B*H^e) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = C*H^(e+1) := by unfold C; rw [pow_succ]; ring
    _ ≤ C*H^(price e q) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (price_le e q)) h₂

/-- High-dimensional sheets are vertical. Low-dimensional sheets either
lie in logarithmically many strips or admit a tighter polynomial cut. -/
private theorem sheet_bound (hs : Strips S v w p t m e)
    (ih : ∀ z < q, ∀ b, Uniform S v w p m e z b)
    {A : Vec n → E} (hA : ∀ z, AnalyticAt ℂ A z) (hi : ∀ z, Function.Injective (fderiv ℂ A z))
    (hv : AnalyticAt ℂ (v ∘ A) 0) (hw : AnalyticAt ℂ (w ∘ A) 0) (ht : AnalyticAt ℂ (t ∘ A) 0)
    {f : ℕ} {a : I → Vec f} {c : I → Vec (size s b)} {V : Set (Vec f × Vec n)} {x : I → Vec n}
    (T : Sheets L a x V) (hx : Tendsto x L (𝓝 0)) (hr : Tendsto r L atTop)
    (hS : ∀ᶠ i in (L : Filter I), A (x i) ∈ S ∧ Good q (c i) ∧ Stationary W v w p t u (A (x i)))
    (hV : ∀ i y, (a i,y) ∈ V → (A y ∈ W ∧ w (A y) ∈ roots (c i)) ∧ p (A y) = p (A (x i)))
    (ha : ∀ i j, a i = a j → p (A (x i)) = p (A (x j))) :
    ∃ U ∈ L, PowerBound (select a r m (v ∘ (A ∘ x)) (w ∘ (A ∘ x))) (price e q) U := by
  by_cases hq : q+k ≤ T.d
  · have hc : ∀ᶠ i in (L : Filter I), ∀ᶠ y in 𝓝 (T.free (x i)), v (A (T.path i y)) = v (A (x i)) := by
      filter_upwards [hS,T.lift] with i hs hl
      have hh := Stationary.sheet hA hi hl.1 (hl.2.1.symm ▸ hs.2.2) T.free hs.2.1
        (hl.2.2.mono fun y hy => ⟨hy.1,(hV _ _ hy.2).1,
          (hV _ _ hy.2).2.trans (congrArg (p ∘ A) hl.2.1).symm⟩) hq
      rwa [hl.2.1] at hh
    obtain ⟨U,hU,M,hM⟩ := T.vertical_bound hx hv hc
    refine ⟨U,hU,max 1 M,le_max_left ..,fun H hH E hE he => ?_⟩
    have h₁ : 1 ≤ H := (le_max_left ..).trans hH
    have hn : (E.card : ℝ) ≤ M := Nat.cast_le.mpr (hM E hE he.1 he.2.2.2)
    exact (hn.trans (le_max_right ..)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁))
  rcases depth_or_cover T hx hw ht hr (lt_of_not_ge hq) m with ⟨z,β,D,hn,hD,hd⟩ | ⟨hq,U,hU,d,B,hB⟩
  · exact strips hD hs z hn (hS.mono fun _ h => h.1) ha hd
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨C,hC,hc⟩ := ih z (Nat.lt_succ_self z) d
  refine ⟨_,inter_mem hU hS,max B C,hC.trans (le_max_right ..),?_⟩
  intro H hH F hF he
  have hHC := (le_max_right B C).trans hH
  have hpos := (zero_le_one.trans hC).trans hHC
  obtain ⟨D,hsub,hcover,hn,hdep⟩ := hB H ((le_max_left ..).trans hH) F (fun i hi => (hF i hi).1)
    he.1 he.2.1 (he.2.2.1 (by decide))
  have hbound (Z) (hZ : Z ∈ D) : (Z.card : ℝ) ≤ C*H^(price e z) := by
    have hh := hsub Z hZ
    exact hc H hHC (A ∘ x) Z (fun i hi => (hF i (hh hi)).2.1)
      (fun i hi j hj => ha _ _ (he.1 _ (hh hi) _ (hh hj))) (he.2.2.mono hh) (hdep Z hZ)
  calc
    (F.card : ℝ) ≤ D.card * (C*H^(price e z)) := card_cover D id hcover hbound
    _ ≤ H^(4*(z+1)+4) * (C*H^(price e z)) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = C*H^(price e (z+1)) := by rw [price, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

/-- Compactness of the model and of the normalized cuts gives a uniform
estimate for all samples satisfying a cut of the specified size. -/
private theorem induction_step [FiniteDimensional ℂ E]
    (hK : IsCompact K) (hS : S ⊆ K) (hv : ∀ z ∈ K, AnalyticAt ℂ v z)
    (hw : ∀ z ∈ K, AnalyticAt ℂ w z) (hp : ∀ z ∈ K, AnalyticAt ℂ p z)
    (ht : ∀ z ∈ K, AnalyticAt ℂ t z)
    (hrank : ∀ z ∈ K, ∃ W : Set E, ZerosAt W z ∧ (∀ᶠ y in 𝓝 z, y ∈ S → y ∈ W) ∧
      (∀ᶠ y in 𝓝 z, y ∈ S → Stationary W v w p t u y))
    (hs : Strips S v w p t m e)
    (ih : ∀ z < q, ∀ b, Uniform S v w p m e z b) : Uniform S v w p m e q b := by
  classical
  let Z := ℝ × Vec (size s b) × E
  let r : Z → ℝ := Prod.fst
  let a : Z → Vec (size s b) := Prod.fst ∘ Prod.snd
  let y : Z → E := Prod.snd ∘ Prod.snd
  let D := {z : Z | ‖a z‖ ≤ 1 ∧ Good q (a z) ∧ y z ∈ S ∧ w (y z) ∈ roots (a z)}
  let f := fun z => (a z,p (y z))
  let P := select f r m (v ∘ y) (w ∘ y)
  let l := comap r atTop ⊓ 𝓟 D
  have hm : ∀ H E A, A ⊆ E → P H E → P H A := fun _ _ _ h h' =>
    ⟨h'.1.mono h, fun i hi => h'.2.1 i (h hi), h'.2.2.mono h⟩
  have hf (L : Ultrafilter Z) (hl : (L : Filter Z) ≤ l) :
      ∃ U ∈ L, PowerBound P (price e q) U := by
    have hz : ∀ᶠ z in (L : Filter Z), z ∈ D := le_principal_iff.mp (hl.trans inf_le_right)
    have hr : Tendsto r L atTop := tendsto_iff_comap.mpr (hl.trans inf_le_left)
    obtain ⟨z,hKz,hy⟩ := hK.ultrafilter_le_nhds (L.map y)
      (le_principal_iff.mpr (hz.mono fun _ h => hS h.2.2.1))
    obtain ⟨W,hW,hsub,hstat⟩ := hrank z hKz
    have hy' : Tendsto y L (𝓝 z) := hy
    let n := finrank ℂ E
    let M : Vec n ≃L[ℂ] E := (finBasis ℂ E).equivFun.symm.toContinuousLinearEquiv
    let A (u : Vec n) := z + M u
    let x (i : Z) := M.symm (y i - z)
    have hA (u : Vec n) : AnalyticAt ℂ A u := analyticAt_const.add (M.analyticAt u)
    have hi (u : Vec n) : Function.Injective (fderiv ℂ A u) := by
      rw [show fderiv ℂ A u = M.toContinuousLinearMap from (M.hasFDerivAt.const_add z).fderiv]
      exact M.injective
    have h₀ : A 0 = z := by simp [A]
    have hAx (i : Z) : A (x i) = y i := by simp [A,x]
    have hx : Tendsto x L (𝓝 0) := by
      simpa only [sub_self,map_zero] using (M.symm.continuous.tendsto (z-z)).comp (hy'.sub_const z)
    have hv' := (hv z hKz).comp_of_eq (hA 0) h₀
    have hw' := (hw z hKz).comp_of_eq (hA 0) h₀
    have hp' := (hp z hKz).comp_of_eq (hA 0) h₀
    have ht' := (ht z hKz).comp_of_eq (hA 0) h₀
    have he : (L.map a : Filter (Vec (size s b))) ≤ 𝓟 (Metric.closedBall 0 1) :=
      le_principal_iff.mpr (hz.mono fun _ h => mem_closedBall_zero_iff.mpr h.1)
    obtain ⟨c,_,hc⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds (L.map a) he
    obtain ⟨a',g,V,⟨T⟩,hV,hg⟩ := family_sheets (hW.preimage (hA 0) h₀) hw' hp' L (a := a) hc hx (by
      filter_upwards [hz,hy'.eventually hsub] with i hi hs
      change A (x i) ∈ W ∧ w (A (x i)) ∈ roots (a i)
      rw [hAx]
      exact ⟨hs hi.2.2.1,hi.2.2.2⟩)
    have hf : ∀ᶠ i in (L : Filter Z), A (x i) ∈ S ∧ Good q (a i) ∧ Stationary W v w p t u (A (x i)) := by
      filter_upwards [hz,hy'.eventually hstat] with i hi hs
      rw [hAx]
      exact ⟨hi.2.2.1,hi.2.1,hs hi.2.2.1⟩
    obtain ⟨U,hU,B,hB,hb⟩ := sheet_bound hs ih hA hi hv' hw' ht' T hx hr hf
      hV (fun i j he => ((hg i j).mp he).2)
    rw [show A ∘ x = y from funext hAx] at hb
    refine ⟨U,hU,B,hB,fun H hH E hE he => hb H hH E hE ⟨?_,he.2⟩⟩
    intro i hi j hj
    apply (hg i j).mpr
    simpa only [Function.comp_apply,hAx] using Prod.mk.inj (he.1 i hi j hj)
  obtain ⟨V,hV,B,hB,hb⟩ := PowerBound.of_ultra hm hf
  obtain ⟨A,hA,hu⟩ := mem_comap.mp (eventually_inf_principal.mp hV)
  obtain ⟨C,hC⟩ := eventually_atTop.1 hA
  refine ⟨max B C,hB.trans (le_max_left ..),?_⟩
  intro H hH I x E hE hp he hrel
  have h₁ := (le_max_left B C).trans hH
  have h₂ := hC H ((le_max_right B C).trans hH)
  have hne : 0 ≤ H := (zero_le_one.trans hB).trans h₁
  obtain ⟨α,hα,hg,hw⟩ := hrel.represented
  let g : I → Z := fun i => (H,α,x i)
  have hi : InjOn g E := fun _ hx _ hy h => he.2 hx hy (congrArg (v ∘ y) h)
  rw [← Finset.card_image_of_injOn hi]
  refine (hb H h₁ (E.image g) ?_ ?_).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hne _))
  · intro z hz
    obtain ⟨i,ht,rfl⟩ := Finset.mem_image.mp hz
    exact hu (a := g i) h₂ ⟨hα,hg,hE i ht,hw ⟨i,ht⟩⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro _ hy _ hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    exact congrArg (Prod.mk α) (hp i hi j hj)
  · intro _ hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    rfl
  · intro hk _ hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact he.1 hk i hi
  intro _ hy _ hz h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  exact congrArg g (he.2 hi hj h)

private theorem count_of_strips [FiniteDimensional ℂ E]
    (hK : IsCompact K) (hS : S ⊆ K) (hv : ∀ z ∈ K, AnalyticAt ℂ v z)
    (hw : ∀ z ∈ K, AnalyticAt ℂ w z) (hp : ∀ z ∈ K, AnalyticAt ℂ p z)
    (ht : ∀ z ∈ K, AnalyticAt ℂ t z)
    (hrank : ∀ z ∈ K, ∃ W : Set E, ZerosAt W z ∧ (∀ᶠ y in 𝓝 z, y ∈ S → y ∈ W) ∧
      (∀ᶠ y in 𝓝 z, y ∈ S → Stationary W v w p t u y))
    (hs : Strips S v w p t m e) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ {I : Type} (x : I → E) (F : Finset I),
      (∀ i∈F, x i ∈ S) → Single (p ∘ x) F → (∀ i∈F, BoundedRatios (w (x i)) (H^m)) →
      InjOn (v ∘ x) F → (F.card : ℝ) ≤ B * H^(price e s) := by
  have hu : ∀ q b, Uniform S v w p m e q b := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih => exact fun b => induction_step hK hS hv hw hp ht hrank hs ih
  obtain ⟨B,hB,hb⟩ := hu s 0
  refine ⟨B,hB,?_⟩
  intro H hH I x F hF hp he hi
  apply hb H hH x F hF hp ⟨fun _ => he,hi⟩
  intro J hJ
  exact (hJ.not_ge (by simpa using Finset.card_le_univ J)).elim

def exponent (s : ℕ) : ℕ → ℕ
  | 0 => price 0 s
  | k+1 => price (exponent s k) s

/-- The exponent depends only on the numbers of witness coordinates and logarithms. -/
theorem compact (k : ℕ) : CompactBound k s (exponent s k) := by
  induction k with
  | zero =>
    intro E _ _ _ j l K S v w p t u hK hS hv hw hp ht hu R he hrank m
    exact count_of_strips hK hS hv hw hp ht hrank
      (fun c hn => (hn (Subsingleton.elim _ _)).elim)
  | succ k ih =>
    intro E _ _ _ j l K S v w p t u hK hS hv hw hp ht hu R he hrank m
    exact count_of_strips hK hS hv hw hp ht hrank
      (fun c hn => strip ih hK hS hv hw hp ht hu R he hrank c hn m)

end
end ZilberPink.Coordinates.HorizontalDimension.MultiLog

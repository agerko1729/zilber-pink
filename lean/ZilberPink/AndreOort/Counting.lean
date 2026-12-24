import ZilberPink.AndreOort.Conjugates
import ZilberPink.AndreOort.Incidence
import ZilberPink.TernaryDescent.Fields

/-!
# From a uniform counting exponent to finiteness of optimal CM points

Conjugation preserves the parameter classes and hence the
pointwise and generic Hodge orbit dimensions. A subpower bound for the
logarithmic size of many joint conjugates is used with a fixed
counting exponent, allowing the discriminant exponent to grow.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine ConjugateCount
open private optima_image from ZilberPink.FilteredLie.Actions
noncomputable section

variable {k : ℕ} (Y : Subvariety (power k).X)

/-- The exponent in the count is independent of the exponent
allowed for the absolute discriminants of the CM orders. -/
def CMCount : Prop :=
  ∃ e : ℕ, ∀ m : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ E : Finset (power k).X,
    (∀ x ∈ E, point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      ∀ i, parameters x i ∈ exceptional ∧ Real.log (max 1 ‖jInvariant (parameters x i)‖) ≤ H ∧
        (discIndex (parameters x i):ℝ) ≤ H^m) → (E.card:ℝ) ≤ B*H^e

theorem optimal_parameter_conjugation :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) → ∀ x : (power k).X,
      point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) →
        ∃ y : (power k).X, parameters y = σ ∘ parameters x ∧
          point y ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) := by
  classical
  let A := power k
  obtain ⟨R,hR⟩ := A.parameters_action
  obtain ⟨T,hT⟩ := A.parameters_closed Y.isClosed
  obtain ⟨U,hU⟩ := line.parameters_action
  choose F hF using fun i => A.parameters_map line (origin.slot_regular line k i)
  refine ⟨(R ∪ T) ∪ (U ∪ Finset.univ.biUnion F),fun σ hs x hx => ?_⟩
  obtain ⟨s,hsa⟩ := hR σ (fun c hc => hs c (by simp [hc]))
  obtain ⟨t,hta⟩ := hU σ (fun c hc => hs c (by simp [hc]))
  have hY := hT σ (fun c hc => hs c (by simp [hc])) s hsa
  have he (z : A.X) : parameters (s z) = σ ∘ parameters z := by
    funext i
    have hi := hF i σ (fun c hc => hs c (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hc⟩)))) s t hsa hta z
    change coord (origin.slot line k i (s z)) = σ (coord (origin.slot line k i z))
    rw [hi]
    have hh := congrFun (hta.chart (0 : Fin 2) (origin.slot line k i z)) (1 : Fin 2)
    simpa [ProjectiveModel.chart,line] using hh.symm
  let P := ordinary_decomposition k
  let V := (joint k).V
  have hr (z : A.X) : V.pointOrbitRank (s z) = V.pointOrbitRank z := by
    rw [P.rank,P.rank]
    change ((parameterClasses (parameters (s z))).ncard:ℤ) = (parameterClasses (parameters z)).ncard
    rw [he,parameterClasses_conjugate (parameters z) (P.avoids z) σ]
  let Z := optima V.data.e (inside (Y : Set A.X))
  have hm : subvarietyAction s '' Z = Z := by
    unfold Z
    rw [optima_image s _ (fun W => congrArg₂ (· - ·) (V.domain_action_eq s hr W)
      (sdim_subvarietyAction s W)),hY]
  have hp : subvarietyAction s (point x) = point (s x) :=
    SetLike.coe_injective (show s '' {x} = {s x} from image_singleton)
  have hz : point (s x) ∈ subvarietyAction s '' Z := ⟨point x,hx,hp⟩
  rw [hm] at hz
  exact ⟨s x,he x,hz⟩

private theorem degree_bounded (h : CMCount Y) :
    ∃ N : ℕ, ∀ x : (power k).X, point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) →
      (∀ i, parameters x i ∈ exceptional) → coordinateDegree (parameters x) ≤ N := by
  classical
  obtain ⟨e,he⟩ := h
  let p := e+1
  let ε := 1/(p:ℝ)
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hε : 0 < ε := one_div_pos.mpr hp
  obtain ⟨B,hB,hcount⟩ := he (p*4)
  obtain ⟨S,hS⟩ := optimal_parameter_conjugation Y
  obtain ⟨δ,C,hδ,hC,hpack⟩ := CM.cm_packet k S ε hε
  let A := max B C
  have hA : 1 ≤ A := hB.trans (le_max_left ..)
  obtain ⟨N,hN⟩ := exists_nat_ge ((B * A^e / δ)^p)
  refine ⟨N,fun x hx hcm => ?_⟩
  let v := parameters x
  let d : ℝ := coordinateDegree v
  have hd : 1 ≤ d := Nat.one_le_cast.mpr (CM.cm_degree_pos hcm)
  let t := d^ε
  have ht : 1 ≤ t := Real.one_le_rpow hd hε.le
  have heq : t^p = d := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hd),one_div_mul_cancel hp.ne',Real.rpow_one]
  let H := A*t
  have hH : B ≤ H := (le_max_left B C).trans (le_mul_of_one_le_right (by positivity) ht)
  have hc : C*d^4 ≤ H^(p*4) := by
    rw [show H = A*t from rfl,mul_pow,pow_mul t,heq]
    exact mul_le_mul_of_nonneg_right ((le_max_right B C).trans (le_self_pow₀ hA (by unfold p; omega)))
      (by positivity)
  obtain ⟨F,hF,hf⟩ := hpack v hcm
  have hconj (u : F) : ∃ y : (power k).X, parameters y = u.val ∧
      point y ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) := by
    obtain ⟨σ,hσ,hh⟩ := (hf _ u.property).1
    rw [← hh]
    exact hS σ hσ x hx
  choose g hg ho using hconj
  have hi : Function.Injective g := by
    intro u w hu
    apply Subtype.ext
    rw [← hg u,hu,hg w]
  let E := Finset.univ.image g
  have hb : (E.card:ℝ) ≤ B * H^e := by
    apply hcount H hH E
    intro y hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨ho u,?_⟩
    rw [hg u]
    intro i
    obtain ⟨hc',hlog,hm⟩ := (hf _ u.property).2 i
    exact ⟨hc',hlog.trans (mul_le_mul_of_nonneg_right (le_max_right B C) (by positivity)),hm.trans hc⟩
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe] at hb
  have hh : δ*d ≤ B*H^e := hF.trans hb
  have ht' : t ≤ B*A^e / δ := by
    rw [le_div_iff₀' hδ]
    apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le ht) e)
    rw [mul_assoc,← pow_succ',heq,mul_assoc,← mul_pow]
    exact hh
  exact Nat.cast_le.mp (show d ≤ (N:ℝ) from heq.symm.le.trans
    ((pow_le_pow_left₀ (zero_le_one.trans ht) ht' p).trans hN))

theorem finite_optimal_cm_of_count (h : CMCount Y) :
    {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      ∀ i, parameters x i ∈ exceptional}.Finite := by
  obtain ⟨N,hN⟩ := degree_bounded Y h
  exact ((CM.finite_cm_degree k N).preimage parameters_injective.injOn).subset
    (fun x hx => ⟨hx.2,hN x hx.1 hx.2⟩)

end
end ZilberPink.Legendre.HeckeExcess

/-!
## Counting reduced CM periods in translated boxes

The logarithmic bound on the invariant bounds the imaginary
part of a reduced period. Use its integer part as the shift.
Each shift has at most H² possibilities. Summing the uniform
count for one box costs at most 2k in the exponent.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates HorizontalDimension DisjointCusp TriangleCusp
open scoped ComplexConjugate UpperHalfPlane
noncomputable section

variable {k : ℕ} (Y : Subvariety (power k).X)

/-- One exponent works for all shifts and rational witness exponents. -/
def BoxCount : Prop :=
  ∃ e : ℕ, ∀ m : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ (n : Fin k → ℕ) (E : Finset (power k).X),
    (∀ x ∈ E, point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      (∀ i, parameters x i ∈ exceptional) ∧ ∃ z t : Vec k,
        (∀ i, (1/2:ℝ) ≤ (z i).im ∧ Delta.J (z i)+768 = jInvariant (parameters x i) ∧
          ‖z i - Complex.I * (n i:ℂ)‖ ≤ 3 ∧ ‖t i + Complex.I * (n i:ℂ)‖ ≤ 3) ∧
        BoundedRatios (Fin.append (z+t) (fun i => z i * t i / (n i + 1 : ℂ)^2)) (H^m)) →
      (E.card:ℝ) ≤ B*H^e

private theorem shift_bound (z : ℍ) (h : z ∈ ModularGroup.fd) :
    (1/2:ℝ) ≤ z.im ∧ ‖(z:ℂ) - Complex.I * (⌊z.im⌋₊:ℂ)‖ ≤ 3 ∧
      ‖conj (z:ℂ) + Complex.I * (⌊z.im⌋₊:ℂ)‖ ≤ 3 := by
  have hr : |z.re| ≤ 1/2 := h.2
  have hi : (1/2:ℝ) ≤ z.im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd h,z.im_pos]
  let n := ⌊z.im⌋₊
  have hn : |z.im - (n:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le z.im_pos.le))]
    linarith only [Nat.lt_floor_add_one z.im]
  have hh : ‖(z:ℂ) - Complex.I * (n:ℂ)‖ ≤ 3 := by
    have hh' := Complex.norm_le_abs_re_add_abs_im ((z:ℂ) - Complex.I * (n:ℂ))
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.natCast_re,Complex.natCast_im,
      zero_mul,one_mul,zero_add,sub_zero] at hh'
    exact hh'.trans ((add_le_add hr hn).trans (by norm_num))
  refine ⟨hi,hh,?_⟩
  have he : conj (z:ℂ) + Complex.I * (n:ℂ) = conj ((z:ℂ) - Complex.I * (n:ℂ)) := by simp
  rw [he,Complex.norm_conj]
  exact hh

private def HasWitness (u : Vec k) (n : Fin k → ℕ) (L : ℝ) : Prop :=
  ∃ z t : Vec k, (∀ i, (1/2:ℝ) ≤ (z i).im ∧ Delta.J (z i)+768 = jInvariant (u i) ∧
      ‖z i - Complex.I * (n i:ℂ)‖ ≤ 3 ∧ ‖t i + Complex.I * (n i:ℂ)‖ ≤ 3) ∧
    BoundedRatios (Fin.append (z+t) (fun i => z i * t i / (n i + 1 : ℂ)^2)) L

private theorem cover_cm :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ {k m : ℕ} {H : ℝ}, A ≤ H → ∀ u : Vec k,
      (∀ i, u i ∈ exceptional ∧ Real.log (max 1 ‖jInvariant (u i)‖) ≤ H ∧
        (discIndex (u i):ℝ) ≤ H^m) →
      ∃ n : Fin k → Fin ⌊H^2⌋₊, HasWitness u (fun i => (n i).val) (H^((m+4)*(k+k+1))) := by
  obtain ⟨K,hK,h⟩ := CM.reduced_period
  refine ⟨2*K+1,by linarith only [hK],?_⟩
  intro k m H hH u hu
  have h₂ : 2 ≤ H := by linarith only [hH,hK]
  choose z hfd hj hi hc using fun i => h (u i) (hu i).1
  let w : Vec k := fun i => z i
  let t : Vec k := fun i => conj (w i)
  let b := fun i => ⌊(z i).im⌋₊
  have hb (i) : (b i:ℝ) + 1 ≤ H^2 := by
    have hm : (b i:ℝ) ≤ (z i).im := Nat.floor_le (z i).im_pos.le
    have hh := (hi i).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (hu i).2.1 1) (zero_le_one.trans hK))
    have ht := mul_le_mul_of_nonneg_right hH (by linarith : 0 ≤ H)
    nlinarith only [hm,hh,ht,hK,h₂,mul_nonneg (zero_le_one.trans hK) (show 0 ≤ H-1 by linarith)]
  let n : Fin k → Fin ⌊H^2⌋₊ := fun i => ⟨b i,Nat.lt_of_succ_le (Nat.le_floor (by simpa using hb i))⟩
  refine ⟨n,w,t,fun i => ?_,CM.cm_ratios h₂ (fun _ => rfl) ?_ b hb⟩
  · obtain ⟨h₁,h₃,h₄⟩ := shift_bound _ (hfd i)
    exact ⟨h₁,hj i,h₃,h₄⟩
  intro i
  obtain ⟨a,b,c,he,_,ha,hb',hc'⟩ := hc i
  have ht (d : ℤ) (hd : |d| ≤ (discIndex (u i):ℤ)) : |(d:ℝ)| ≤ H^m := by
    refine le_trans ?_ (hu i).2.2
    exact_mod_cast hd
  exact ⟨discIndex (u i),a,b,c,he,ht a ha,ht b hb',ht c hc'⟩

/-- The total exponent is independent of the discriminant bound. -/
theorem cm_count_of_box_count (h : BoxCount Y) : CMCount Y := by
  classical
  obtain ⟨e,he⟩ := h
  obtain ⟨A,hA,hcover⟩ := cover_cm
  refine ⟨2*k+e,fun m => ?_⟩
  let r := (m+4)*(k+k+1)
  obtain ⟨B,hB,hcount⟩ := he r
  refine ⟨max B A,hB.trans (le_max_left ..),fun H hH E hE => ?_⟩
  have h₁ := (le_max_left B A).trans hH
  have h₂ := (le_max_right B A).trans hH
  have h₀ : 0 ≤ H := (zero_le_one.trans hB).trans h₁
  let N := ⌊H^2⌋₊
  let I := Fin k → Fin N
  let F := fun n : I => E.filter (fun x => HasWitness (parameters x) (fun i => (n i).val) (H^r))
  have hc : E ⊆ Finset.univ.biUnion F := by
    intro x hx
    obtain ⟨n,hn⟩ := hcover h₂ _ (hE _ hx).2
    exact Finset.mem_biUnion.mpr ⟨n,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hn⟩⟩
  have hf (n : I) : ((F n).card:ℝ) ≤ B*H^e := by
    apply hcount H h₁ (fun i => (n i).val) (F n)
    intro x hx
    obtain ⟨hx,hw⟩ := Finset.mem_filter.mp hx
    exact ⟨(hE x hx).1,fun i => ((hE x hx).2 i).1,hw⟩
  have hi : (Fintype.card I:ℝ) ≤ H^(2*k) := by
    rw [show Fintype.card I = N^k by simp [I],Nat.cast_pow,pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (sq_nonneg H)) _
  have hd := (Finset.card_le_card hc).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ n : I, ((F n).card:ℝ) := by exact_mod_cast hd
    _ ≤ ∑ _ : I, B*H^e := Finset.sum_le_sum (fun i _ => hf i)
    _ = (Fintype.card I:ℝ) * (B*H^e) := by simp
    _ ≤ H^(2*k) * (B*H^e) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = B*H^(2*k+e) := by rw [pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)

end
end ZilberPink.Legendre.HeckeExcess

/-!
## A uniform bound across all integer translates

The translated tuples stay bounded, and their nomes stay strictly
inside the disk even at accumulation points. The local estimate
therefore applies to every ultrafilter of such tuples.
-/

namespace ZilberPink.Legendre.HeckeExcess.CuspBox

open Set Filter Coordinates HorizontalDimension TriangleCusp
open scoped Topology
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X}

private structure Tuple (Y : Subvariety (power k).X) where
  x : (power k).X
  n : Fin k → ℕ
  z : Vec k
  t : Vec k
  optimal : point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X))
  bounds : ∀ i, (1/2 : ℝ) ≤ (z i).im ∧ Delta.J (z i) + 768 = js i x ∧
    ‖z i - shift n i‖ ≤ 3 ∧ ‖t i + shift n i‖ ≤ 3

private def put (T : RatioChart (power k) k) (p : Tuple Y) : Model k :=
  box ((power k).M.chart T.j p.x) p.n p.z p.t

private theorem first_put (T : RatioChart (power k) k) (p : Tuple Y) :
    first p.n (put T p) = p.z := sub_add_cancel ..

private theorem norm_controls (n : Fin k → ℕ) : ‖controls n‖ ≤ 1 := by
  refine max_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
  · change ‖(n i + 1 : ℂ)⁻¹‖ ≤ 1
    rw [norm_inv,←Nat.cast_add_one,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (n i)))
  change ‖Delta.nome (shift n i)‖ ≤ 1
  rw [Delta.nome_abs,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (by simp [shift,Complex.mul_im])

private theorem norm_put (T : RatioChart (power k) k) (p : Tuple Y)
    (h : ‖(power k).M.chart T.j p.x‖ ≤ 1) : ‖put T p‖ ≤ 3 := by
  refine max_le (h.trans (by norm_num)) (max_le (max_le ?_ ?_) ((norm_controls p.n).trans (by norm_num)))
  · exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => (p.bounds i).2.2.1
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => (p.bounds i).2.2.2

/-- The exponent is independent of the shift and of the witness height exponent. -/
theorem box_count (Y : Subvariety (power k).X) : BoxCount Y := by
  classical
  refine ⟨Cuts.cost (k+k),fun m => ?_⟩
  let P (H : ℝ) (E : Finset (Tuple Y)) :=
    Cuts.Single Tuple.n E ∧ InjOn (Tuple.x (Y := Y)) E ∧ ∀ p ∈ E,
      BoundedRatios (Fin.append (p.z+p.t) (fun i => p.z i * p.t i / (p.n i + 1 : ℂ)^2)) (H^m)
  have hm : ∀ H E D, D ⊆ E → P H E → P H D := fun _ _ _ hd h =>
    ⟨fun i hi j hj => h.1 i (hd hi) j (hd hj),h.2.1.mono hd,fun i hi => h.2.2 i (hd hi)⟩
  obtain ⟨U,hU,B,hB,hcount⟩ := Cuts.PowerBound.of_ultra (l := 𝓟 univ) (e := Cuts.cost (k+k)) hm (by
    intro L _
    obtain ⟨T,hT⟩ := RatioChart.select js (modular_scalar k) (L.map Tuple.x)
    let F := put (Y := Y) T
    let G := L.map F
    have hvalid : ∀ᶠ p in (L : Filter (Tuple Y)), T.valid js p.x ∧ ‖(power k).M.chart T.j p.x‖ ≤ 1 := hT
    have hb : Metric.closedBall (0 : Model k) 3 ∈ G :=
      hvalid.mono fun p hp => mem_closedBall_zero_iff.mpr (norm_put T p hp.2)
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds G (le_principal_iff.mpr hb)
    have hn (i) : ‖nome z i‖ < 1 := by
      have ha : ContinuousAt (fun s : Model k => ‖nome s i‖) z :=
        (analytic_nome analyticAt_id i).continuousAt.norm
      have ht : ∀ᶠ p in (L : Filter (Tuple Y)), ‖nome (F p) i‖ ≤ Real.exp (-Real.pi * (1/2)) := by
        refine .of_forall fun p => ?_
        rw [nome_eq (n := p.n) rfl,first_put,Delta.nome_abs,Real.exp_le_exp]
        exact mul_le_mul_of_nonpos_left (p.bounds i).1 (neg_nonpos.mpr Real.pi_pos.le)
      exact (le_of_tendsto (ha.tendsto.comp (show Tendsto F L (𝓝 z) from hz)) ht).trans_lt
        (Real.exp_lt_one_iff.mpr (by linarith only [Real.pi_pos]))
    obtain ⟨V,hV,b,hb,h⟩ := count_at T Y hn m
    have he : ∀ᶠ p in (L : Filter (Tuple Y)), T.valid js p.x ∧ F p ∈ sample T Y ∩ V := by
      filter_upwards [hvalid,show ∀ᶠ p in (L : Filter (Tuple Y)), F p ∈ V from hz hV] with p hp hv
      refine ⟨hp.1,⟨p.n,p.x,hp.1,p.optimal,rfl,rfl,fun i => ?_⟩,hv⟩
      rw [first_put]
      exact ⟨lt_of_lt_of_le (by norm_num) (p.bounds i).1,(p.bounds i).2.1⟩
    refine ⟨_,he,b,hb,fun H hH E hE hP => h H hH F E (fun p hp => (hE p hp).2) ?_ ?_ ?_⟩
    · intro p hp q hq
      exact congrArg (fun n => Fin.append (controls n).1 (controls n).2) (hP.1 p hp q hq)
    · intro p hp
      rw [show F p = box _ _ _ _ from rfl,witness_eq]
      exact hP.2.2 p hp
    exact fun p hp q hq h' => hP.2.1 hp hq
      ((power k).M.eq_of_chart_eq (hE p hp).1.1 (hE q hq).1.1 h'))
  refine ⟨B,hB,fun H hH n E hE => ?_⟩
  choose z t ht hr using fun x : E => (hE x.val x.property).2.2
  let f (x : E) : Tuple Y := ⟨x,n,z x,t x,(hE x.val x.property).1,ht x⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Tuple.x h)
  have hh := hcount H hH (Finset.univ.image f) (fun p _ => hU (mem_univ p)) (by
    refine ⟨?_,?_,?_⟩
    · intro p hp q hq
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hq
      rfl
    · intro p hp q hq he
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hq
      exact congrArg f (Subtype.ext he)
    intro p hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    exact hr x)
  simpa only [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe] using hh

end
end ZilberPink.Legendre.HeckeExcess.CuspBox

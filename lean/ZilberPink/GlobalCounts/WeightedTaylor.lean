import ZilberPink.CompactCounts.Sheets
import Mathlib.RingTheory.Filtration

/-!
# Holomorphic germs under diagonal scaling

Split a Taylor series by arbitrary integral multiweights. The local
analytic ring is Noetherian, so finitely many weight components generate
the ideal of all components. Krull intersection and the distinct weights
allow the remaining terms to be absorbed with coefficients vanishing
at zero. The resulting decomposition has unit coefficients.
-/

namespace ZilberPink.Coordinates.Weierstrass.WeightedTaylor
open Filter Set
open scoped Topology
noncomputable section
variable {n h k : ℕ}

abbrev Weight (h : ℕ) := Fin h → ℤ

def character (v : Weight h) (z : Fin h → ℂˣ) : ℂ := ∏ i, (z i : ℂ)^(v i)

private theorem character_add (v w : Weight h) (z : Fin h → ℂˣ) :
    character (v+w) z = character v z * character w z := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (z i).ne_zero _ _

private theorem character_sum {ι : Type} (S : Finset ι) (w : ι → Weight h) (z : Fin h → ℂˣ) :
    character (∑ i ∈ S, w i) z = ∏ i ∈ S, character (w i) z := by
  classical
  induction S using Finset.induction with
  | empty => simp [character]
  | insert i S hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,character_add,ih]

private abbrev Series (n : ℕ) := FormalMultilinearSeries ℂ (Vec n) ℂ

private def coord (i : Fin n) : Vec n →L[ℂ] Vec n :=
  (ContinuousLinearMap.proj i : Vec n →L[ℂ] ℂ).smulRight (Pi.single i 1)

private theorem norm_coord (i : Fin n) : ‖coord i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖x i • (Pi.single i 1 : Vec n)‖ ≤ _
  rw [one_mul,norm_smul,Pi.norm_single,norm_one,mul_one]
  exact norm_le_pi_norm x i

private theorem sum_coord (x : Vec n) : ∑ i, coord i x = x := by
  ext j
  simp [coord,Finset.sum_apply,Pi.single_apply]

private theorem growth_radius {p : Series n} {C r : ℝ} (hr : 0 < r) (h : ∀ k, ‖p k‖ ≤ C * r^k) :
    0 < p.radius := by
  let u : NNReal := ⟨r⁻¹,(inv_pos.mpr hr).le⟩
  refine lt_of_lt_of_le (show 0 < (u : ENNReal) from ENNReal.coe_pos.mpr (inv_pos.mpr hr))
    (p.le_radius_of_bound C fun k => ?_)
  change ‖p k‖ * r⁻¹^k ≤ C
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos hr _)]
  exact h k

variable (w : Fin n → Weight h)

private def wt (b : Fin k → Fin n) : Weight h := ∑ i, w (b i)

private def part (p : Series n) (S : Set (Weight h)) : Series n := by
  classical
  exact fun k => ∑ b ∈ Finset.univ.filter (fun b : Fin k → Fin n => wt w b ∈ S),
    (p k).compContinuousLinearMap (coord ∘ b)

private theorem radius_part {p : Series n} (hp : 0 < p.radius) (S : Set (Weight h)) :
    0 < (part w p S).radius := by
  classical
  obtain ⟨C,r,hC,hr,hp⟩ := p.le_mul_pow_of_radius_pos hp
  apply growth_radius (C := C) (r := (n+1)*r) (by positivity)
  intro k
  let T := Finset.univ.filter (fun b : Fin k → Fin n => wt w b ∈ S)
  calc
    _ ≤ ∑ b ∈ T, ‖(p k).compContinuousLinearMap (coord ∘ b)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ T, ‖p k‖ := by
      refine Finset.sum_le_sum fun b _ => ((p k).norm_compContinuousLinearMap_le _).trans ?_
      exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => norm_coord _))
    _ ≤ (n:ℝ)^k * ‖p k‖ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      gcongr
      exact_mod_cast (show T.card ≤ n^k by simpa using T.card_le_univ)
    _ ≤ (n+1:ℝ)^k * (C*r^k) := by gcongr <;> first | linarith | exact hp k
    _ = _ := by rw [mul_pow]; ring

private theorem part_scale (p : Series n) (v : Weight h) {x y : Vec n} (z : Fin h → ℂˣ)
    (he : ∀ j, y j = character (w j) z * x j) :
    (part w p {v}).sum y = character v z * (part w p {v}).sum x := by
  classical
  have hc (j) : coord j y = character (w j) z • coord j x := by
    change y j • (Pi.single j 1 : Vec n) = character (w j) z • x j • _
    rw [he,mul_smul]
  unfold FormalMultilinearSeries.sum
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  simp only [part,ContinuousMultilinearMap.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hv : wt w b = v := by simpa only [Finset.mem_filter,Finset.mem_univ,true_and,mem_singleton_iff] using hb
  change p l (fun j => coord (b j) y) = character v z * p l (fun j => coord (b j) x)
  simp_rw [hc]
  rw [ContinuousMultilinearMap.map_smul_univ,smul_eq_mul,← character_sum,← hv]
  rfl

private theorem part_decomp (p : Series n) (s : Finset (Weight h)) (k : ℕ) :
    p k = ∑ v ∈ s, part w p {v} k + part w p (↑s)ᶜ k := by
  classical
  let A (b : Fin k → Fin n) := (p k).compContinuousLinearMap (coord ∘ b)
  have he : p k = ∑ b, A b := by
    ext x
    rw [ContinuousMultilinearMap.sum_apply]
    change p k x = ∑ b : Fin k → Fin n, p k (fun j => coord (b j) (x j))
    rw [← (p k).map_sum (fun j i => coord i (x j))]
    simp only [sum_coord]
  rw [he]
  simp only [part,Finset.sum_filter,mem_singleton_iff,mem_compl_iff,Finset.mem_coe]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : wt w b ∈ s <;> simp [hb,A]

private theorem decomp_sum {f : Vec n → ℂ} {p : Series n} (hf : HasFPowerSeriesAt f p 0)
    (s : Finset (Weight h)) :
    ∀ᶠ x in 𝓝 0, f x = ∑ v ∈ s, (part w p {v}).sum x + (part w p (↑s)ᶜ).sum x := by
  classical
  have hp (T : Set (Weight h)) := ((part w p T).hasFPowerSeriesOnBall (radius_part w hf.radius_pos T)).eventually_hasSum
  filter_upwards [hf.eventually_hasSum,(eventually_all_finset s).mpr (fun i _ => hp {i}),hp (↑s)ᶜ] with x hx h₁ h₂
  simp only [zero_add] at hx h₁ h₂
  apply hx.unique
  have ha := (hasSum_sum h₁).add h₂
  refine ha.congr_fun fun k => ?_
  rw [part_decomp w p s k,ContinuousMultilinearMap.add_apply,ContinuousMultilinearMap.sum_apply]

private theorem small_order (p : Series n) (s : Finset (Weight h)) (m : ℕ) :
    ∃ t : Finset (Weight h), s ⊆ t ∧ ∀ k < m, part w p (↑t)ᶜ k = 0 := by
  classical
  let T (k : ℕ) := Finset.univ.image (wt w : (Fin k → Fin n) → _)
  refine ⟨s ∪ (Finset.range m).biUnion T,Finset.subset_union_left,fun k hk => ?_⟩
  unfold part
  refine Finset.sum_eq_zero fun b hb => ?_
  simp only [Finset.mem_filter,mem_compl_iff,Finset.mem_coe] at hb
  exact (hb.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨k,Finset.mem_range.mpr hk,Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩))).elim

/-! ## Closure of ideals of analytic germs -/

private def hol (n : ℕ) : Subring (Vec n → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := fun hf hg => hf.add hg
  neg_mem' := fun hf => hf.neg
  mul_mem' := fun hf hg => hf.mul hg

private def toGerm (n : ℕ) : hol n →+* Germ (𝓝 (0 : Vec n)) ℂ :=
  (Germ.coeRingHom _).comp (hol n).subtype

private abbrev R (n : ℕ) := (toGerm n).range
private abbrev germ (n : ℕ) := (toGerm n).rangeRestrict

private theorem germ_eq {f g : hol n} : germ n f = germ n g ↔ f.val =ᶠ[𝓝 0] g.val := by
  rw [Subtype.ext_iff]
  exact Germ.coe_eq

private theorem sum_val {ι : Type} (s : Finset ι) (f : ι → hol n) (x : Vec n) :
    (∑ j ∈ s, f j).val x = ∑ j ∈ s, (f j).val x := by
  change (hol n).subtype (∑ j ∈ s, f j) x = _
  rw [map_sum,Finset.sum_apply]
  rfl

private theorem comb {ι : Type} (s : Finset ι) (f : hol n) (g b : ι → hol n) :
    germ n f = ∑ j ∈ s, germ n (b j) * germ n (g j) ↔
      ∀ᶠ x in 𝓝 0, f.val x = ∑ j ∈ s, (b j).val x * (g j).val x := by
  simp_rw [← map_mul,← map_sum,germ_eq,EventuallyEq,sum_val]
  rfl

private theorem finitely_generated {ι : Type} (g : ι → hol n) :
    ∃ s : Finset ι, ∀ i, germ n (g i) ∈ Ideal.span ((germ n ∘ g) '' (s : Set ι)) := by
  classical
  obtain ⟨V,hV,v,h⟩ := FinitelySpanned.of_analytic
    (g := fun i (_ : Unit) => (g i).val) (fun i _ => (g i).property)
  letI := hV
  refine ⟨Finset.univ.image v,fun i => ?_⟩
  obtain ⟨c,hc,he⟩ := h i
  let b (j : V) : hol n := ⟨c j,hc j⟩
  rw [(comb Finset.univ _ (g ∘ v) b).mpr (he ())]
  refine Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
  exact Ideal.subset_span ⟨v j,Finset.mem_image_of_mem _ (Finset.mem_univ j),rfl⟩

private instance (n : ℕ) : IsNoetherianRing (R n) := by
  classical
  constructor
  intro I
  choose g hg using fun u : I => (toGerm n).rangeRestrict_surjective u.val
  obtain ⟨s,hs⟩ := finitely_generated g
  refine ⟨s.image (germ n ∘ g),?_⟩
  rw [Finset.coe_image]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,_,rfl⟩
    change germ n (g i) ∈ I
    rw [hg]
    exact i.property
  intro u hu
  simpa only [hg] using hs ⟨u,hu⟩

private def origin (n : ℕ) : Ideal (R n) where
  carrier := {v | ∃ f : hol n, germ n f = v ∧ f.val 0 = 0}
  zero_mem' := ⟨0,map_zero _,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f+g,map_add ..,show f.val 0 + g.val 0 = 0 by rw [hf,hg,add_zero]⟩
  smul_mem' := by
    rintro u _ ⟨g,rfl,hg⟩
    obtain ⟨f,rfl⟩ := (toGerm n).rangeRestrict_surjective u
    exact ⟨f*g,map_mul ..,show f.val 0 * g.val 0 = 0 by rw [hg,mul_zero]⟩

private theorem origin_le (n : ℕ) : origin n ≤ Ideal.jacobson ⊥ := by
  rintro _ ⟨f,rfl,hf⟩
  refine Ideal.mem_jacobson_iff.mpr fun y => ?_
  obtain ⟨g,rfl⟩ := (toGerm n).rangeRestrict_surjective y
  let v : hol n := g*f+1
  have hv : v.val 0 ≠ 0 := by change g.val 0 * f.val 0 + 1 ≠ 0; simp [hf]
  let u : hol n := ⟨fun x => (v.val x)⁻¹,v.property.inv hv⟩
  have he : germ n (u*v) = germ n 1 := germ_eq.mpr
    ((v.property.continuousAt.eventually_ne hv).mono fun x hx => inv_mul_cancel₀ hx)
  refine ⟨germ n u,?_⟩
  simp only [v,map_mul,map_add,map_one,mul_add,mul_one,← mul_assoc] at he
  exact sub_eq_zero.mpr he

private theorem closed_ideal {I : Ideal (R n)} {f : R n}
    (h : ∀ k : ℕ, ∃ a ∈ I, f-a ∈ origin n ^ k) : f ∈ I := by
  let Q := Ideal.Quotient.mk I
  have h₀ : Q f ∈ ⨅ k : ℕ, (origin n)^k • (⊤ : Submodule (R n) (R n ⧸ I)) := by
    refine (Submodule.mem_iInf _).mpr fun k => ?_
    obtain ⟨a,ha,hk⟩ := h k
    have hy : (f-a) • (1 : R n ⧸ I) ∈ (origin n)^k • (⊤ : Submodule (R n) (R n ⧸ I)) :=
      Submodule.smul_mem_smul hk (Submodule.mem_top)
    rw [Algebra.smul_def,mul_one,map_sub] at hy
    change Q f - Q a ∈ _ at hy
    rwa [show Q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,sub_zero] at hy
  rw [Ideal.iInf_pow_smul_eq_bot_of_le_jacobson _ (origin_le n)] at h₀
  exact Ideal.Quotient.eq_zero_iff_mem.mp h₀

private def seriesFn (p : Series n) (hp : 0 < p.radius) : hol n :=
  ⟨p.sum,(p.hasFPowerSeriesOnBall hp).analyticAt⟩

private def coefficient (p : Series n) (i : Fin n) : Series n :=
  fun k => (p (k+1)).curryLeft (Pi.single i 1)

private theorem radius_coefficient {p : Series n} (hp : 0 < p.radius) (i : Fin n) :
    0 < (coefficient p i).radius := by
  obtain ⟨C,r,_,hr,h⟩ := p.le_mul_pow_of_radius_pos hp
  refine growth_radius (C := C*r) hr fun k => ?_
  have hb := (p (k+1)).curryLeft.le_opNorm (Pi.single i 1)
  rw [ContinuousMultilinearMap.curryLeft_norm,Pi.norm_single,norm_one,mul_one] at hb
  exact (hb.trans (h (k+1))).trans_eq (by rw [pow_succ]; ring)

private theorem coefficient_sum (p : Series n) (k : ℕ) (x : Vec n) :
    (p (k+1)) (fun _ => x) = ∑ i, x i * coefficient p i k (fun _ => x) := by
  let L := (p (k+1)).curryLeft
  have he : L x = ∑ i, x i • coefficient p i k := by
    conv_lhs => rw [← sum_coord x,map_sum]
    exact Finset.sum_congr rfl fun i _ => L.map_smul (x i) (Pi.single i 1)
  have ht := DFunLike.congr_fun he (fun _ => x)
  simp only [L,ContinuousMultilinearMap.curryLeft_apply,ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smul_apply,smul_eq_mul] at ht
  rw [show Fin.cons x (fun _ : Fin k => x) = fun _ => x from funext fun i => Fin.cases rfl (fun _ => rfl) i] at ht
  exact ht

private theorem mem_order (m : ℕ) (p : Series n) (hp : 0 < p.radius) (hz : ∀ k < m, p k = 0) :
    germ n (seriesFn p hp) ∈ origin n ^ m := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    let f (i : Fin n) := seriesFn (coefficient p i) (radius_coefficient hp i)
    let b (i : Fin n) : hol n := ⟨fun x => x i,analyticAt_pi_iff.mp analyticAt_id i⟩
    have he : germ n (seriesFn p hp) = ∑ i, germ n (b i) * germ n (f i) := by
      apply (comb ..).mpr
      have ha (i) := ((coefficient p i).hasFPowerSeriesOnBall (radius_coefficient hp i)).eventually_hasSum
      filter_upwards [(p.hasFPowerSeriesOnBall hp).eventually_hasSum,eventually_all.mpr ha] with x hx hy
      simp only [zero_add] at hx hy
      have h₁ := (hasSum_nat_add_iff' 1).mpr hx
      simp only [Finset.sum_range_one,hz 0 (Nat.zero_lt_succ _),ContinuousMultilinearMap.zero_apply,sub_zero] at h₁
      apply h₁.unique
      exact (hasSum_sum (s := Finset.univ) fun i _ => (hy i).mul_left (x i)).congr_fun (fun k => coefficient_sum p k x)
    rw [he,pow_succ']
    refine Submodule.sum_mem _ fun i _ => Ideal.mul_mem_mul (show germ n (b i) ∈ origin n from ⟨b i,rfl,rfl⟩) ?_
    apply ih
    intro k hk
    ext v
    simp [coefficient,hz (k+1) (by omega)]

/-! ## Removing all but finitely many weights -/

private def errors (s : Finset (Weight h)) (g : Weight h → hol n) : Ideal (R n) where
  carrier := {u | ∃ c : Weight h → hol n, (∀ i ∈ s, (c i).val 0 = 0) ∧
    u = ∑ i ∈ s, germ n (c i) * germ n (g i)}
  zero_mem' := ⟨fun _ => 0,fun _ _ => rfl,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨fun i => a i + b i,fun i hi => ?_,by simp only [map_add,add_mul,Finset.sum_add_distrib]⟩
    change (a i).val 0 + (b i).val 0 = 0
    rw [ha i hi,hb i hi,add_zero]
  smul_mem' := by
    rintro z _ ⟨a,ha,rfl⟩
    obtain ⟨b,rfl⟩ := (toGerm n).rangeRestrict_surjective z
    refine ⟨fun i => b * a i,fun i hi => ?_,by simp only [smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum]⟩
    change b.val 0 * (a i).val 0 = 0
    rw [ha i hi,mul_zero]

private theorem distinguish {v u : Weight h} (hne : v ≠ u) :
    ∃ z : Fin h → ℂˣ, character v z ≠ character u z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let z (j : Fin h) : ℂˣ := if j = i then Units.mk0 2 (by norm_num) else 1
  have he (k : Weight h) : character k z = (2:ℂ)^(k i) := by
    unfold character
    rw [Finset.prod_eq_single i (fun j _ h => by simp [z,h]) (by simp)]
    simp [z]
  refine ⟨z,fun hh => hi ?_⟩
  rw [he,he] at hh
  apply (zpow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
  simpa using congrArg norm hh

/-- Scaling preserves the analytic relation. Comparing it with the original
relation cancels the constant coefficient of any one different weight. -/
private theorem omissions (s : Finset (Weight h)) (g : Weight h → hol n)
    (he : ∀ i (z : Fin h → ℂˣ) x,
      (g i).val (fun j => character (w j) z * x j) = character i z * (g i).val x)
    (v : Weight h) (hv : v ∉ s) (hgen : germ n (g v) ∈ Ideal.span ((germ n ∘ g) '' (s : Set _))) :
    germ n (g v) ∈ errors s g := by
  classical
  have hl (t : Finset (Weight h)) (ht : t ⊆ s) :
      ∃ c : Weight h → hol n, (∀ i ∈ t, (c i).val 0 = 0) ∧
        ∀ᶠ x in 𝓝 0, (g v).val x = ∑ i ∈ s, (c i).val x * (g i).val x := by
    induction t using Finset.induction with
    | empty =>
      obtain ⟨b,hb⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (R n)).mp hgen
      choose c hc using fun i => (toGerm n).rangeRestrict_surjective (b i)
      exact ⟨c,by simp,(comb ..).mp (by simpa only [hc,smul_eq_mul,Function.comp_apply] using hb.symm)⟩
    | insert i t hi ih =>
      obtain ⟨b,hb,hb'⟩ := ih (Finset.Subset.trans (Finset.subset_insert ..) ht)
      obtain ⟨z,hz⟩ := distinguish (show v ≠ i from fun h => hv (h.symm ▸ ht (Finset.mem_insert_self ..)))
      let A : Vec n → Vec n := fun x j => character (w j) z * x j
      have hA : AnalyticAt ℂ A 0 := analyticAt_pi_iff.mpr fun j => analyticAt_const.mul (analyticAt_pi_iff.mp analyticAt_id j)
      have ha : A 0 = 0 := funext fun j => mul_zero _
      let D := character v z - character i z
      let c (j : Weight h) : hol n := ⟨fun x => D⁻¹ *
        ((b j).val (A x) * character j z - character i z * (b j).val x),
        analyticAt_const.mul ((((b j).property.comp_of_eq hA ha).mul analyticAt_const).sub
          (analyticAt_const.mul (b j).property))⟩
      refine ⟨c,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp only [c,ha]; ring
        simp only [c,ha,hb _ hj,mul_zero,zero_mul,sub_zero]
      filter_upwards [hb',(ha ▸ hA.continuousAt.tendsto).eventually hb'] with x hx hx'
      have hsum : ∑ j ∈ s, (c j).val x * (g j).val x =
          D⁻¹ * ((g v).val (A x) - character i z * (g v).val x) := by
        rw [hx',hx,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c,A]
        rw [he]
        ring
      rw [hsum,show (g v).val (A x) = _ from he v z x,← sub_mul,inv_mul_cancel_left₀ (sub_ne_zero.mpr hz)]
  obtain ⟨c,hc,h⟩ := hl s (Finset.Subset.refl _)
  exact ⟨c,hc,(comb ..).mpr h⟩

/-- The coefficients are units with constant term one. Each weighted component
scales by its character even for arbitrarily large scalings. No uniform
convergence of the original Taylor series away from the origin is asserted. -/
theorem decompose {f : Vec n → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (s : Finset (Weight h)) (J B : Weight h → Vec n → ℂ),
      (∀ v, AnalyticAt ℂ (J v) 0 ∧ AnalyticAt ℂ (B v) 0 ∧ B v 0 = 1) ∧
      (∀ v (z : Fin h → ℂˣ) x y, (∀ i, y i = character (w i) z * x i) →
        J v y = character v z * J v x) ∧
      ∀ᶠ x in 𝓝 0, f x = ∑ v ∈ s, B v x * J v x := by
  classical
  obtain ⟨p,hp⟩ := hf
  let a : hol n := ⟨f,⟨p,hp⟩⟩
  let g (v : Weight h) := seriesFn (part w p {v}) (radius_part w hp.radius_pos {v})
  obtain ⟨s,hs⟩ := finitely_generated g
  let r := a - ∑ v ∈ s, g v
  have hr : germ n r ∈ errors s g := by
    apply closed_ideal
    intro k
    obtain ⟨t,ht,hk⟩ := small_order w p s k
    let u := ∑ v ∈ t \ s, g v
    let q := part w p (↑t)ᶜ
    have hq : 0 < q.radius := radius_part w hp.radius_pos _
    refine ⟨germ n u,?_,?_⟩
    · rw [show u = ∑ v ∈ t \ s, g v from rfl,map_sum]
      refine Submodule.sum_mem _ fun i hi => omissions w s g ?_ i (Finset.mem_sdiff.mp hi).2 (hs i)
      exact fun i z x => part_scale w p i z (fun _ => rfl)
    have he : germ n (r-u) = germ n (seriesFn q hq) := by
      apply germ_eq.mpr
      filter_upwards [decomp_sum w hp t] with x hx
      have hu : r-u = a - ∑ v ∈ t, g v := by
        rw [← Finset.sum_sdiff ht]
        unfold r u
        abel
      rw [hu]
      change f x - (∑ v ∈ t, g v).val x = q.sum x
      rw [sum_val,hx]
      exact add_sub_cancel_left _ _
    rw [← map_sub,he]
    exact mem_order k q hq hk
  obtain ⟨c,hc,hc'⟩ := hr
  let B (i : Weight h) (x : Vec n) := 1 + ((c i).val x - (c i).val 0)
  refine ⟨s,fun i => (g i).val,B,fun i => ⟨(g i).property,
    analyticAt_const.add ((c i).property.sub analyticAt_const),by simp [B]⟩,
    fun i z x y e => part_scale w p i z e,?_⟩
  filter_upwards [(comb s r g c).mp hc'] with x hx
  change f x - (∑ i ∈ s, g i).val x = _ at hx
  rw [sum_val,sub_eq_iff_eq_add] at hx
  rw [hx,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by simp only [B,hc i hi,sub_zero]; ring

end
end ZilberPink.Coordinates.Weierstrass.WeightedTaylor

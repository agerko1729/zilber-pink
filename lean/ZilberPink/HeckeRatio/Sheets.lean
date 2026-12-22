import ZilberPink.HeckeRatio.Monodromy
import ZilberPink.CommonPole.Arithmetic
import ZilberPink.HodgeExceptionCount
import ZilberPink.CommonPole.Curves

/-!
# Discriminant ratios on the nondiagonal Hecke sheets

Integer translations fix the two discriminants on a diagonal
parametrization. A polynomial identity in the translation parameter
removes the two factors of automorphy. The remaining identity
is impossible because the orders at the cusp differ.
-/

namespace ZilberPink.Legendre.CM.Node.Continuation
open Coordinates UpperHalfPlane MatrixGroups Set Filter IncidenceCount
open scoped Topology
noncomputable section

private theorem disc_translate {z : ℂ} (hz : 0 < z.im) (k : ℤ) :
    disc (z+k) = disc z := by
  rw [←frac_trans,disc_action _ hz]
  simp [row,trans]

private theorem nome_scale (n : ℕ) (z : ℂ) : q ((n:ℂ)*z) = q z ^ n := by
  unfold q Delta.nome
  rw [show ↑Real.pi*Complex.I*((n:ℂ)*z)=(n:ℂ)*(↑Real.pi*Complex.I*z) by ring,
    Complex.exp_nat_mul,pow_right_comm]

private theorem disc_ratio_limit {n : ℕ} (hn : 1 < n) :
    Tendsto (fun z => disc ((n:ℂ)*z)/disc z) cusp (𝓝 0) := by
  have h₁ : Tendsto unit (𝓝 0) (𝓝 1) := by simpa [unit_zero] using unit_analytic.continuousAt.tendsto
  have h₂ : Tendsto (fun z => q z ^ n) cusp (𝓝 0) := by
    simpa [show n ≠ 0 by omega] using q_limit.pow n
  have hh := ((q_limit.pow (n-1)).mul (h₁.comp h₂)).div (h₁.comp q_limit) one_ne_zero
  rw [zero_pow (by omega : n-1 ≠ 0),zero_mul,zero_div] at hh
  apply hh.congr'
  filter_upwards [cusp_pos] with z hz
  have hw : 0 < ((n:ℂ)*z).im := by simpa using mul_pos (Nat.cast_pos.mpr (by omega : 0 < n) : (0:ℝ)<n) hz
  have he : q z ^ n = q z * q z^(n-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  rw [disc_eq hw,disc_eq hz,nome_scale]
  change q z^(n-1)*unit (q z^n) / unit (q z) = _
  rw [he,mul_assoc,mul_div_mul_left _ _ (q_ne z)]

private theorem free_row (A B : MatZ) (n : ℕ) (a b : ℂ) {z : ℂ}
    (h : ∀ k : ℤ, row A ((n:ℂ)*(z+k)) 1 ^ 12 * a = row B (z+k) 1 ^ 12 * b) (t : ℂ) :
    row A ((n:ℂ)*t) 1 ^ 12 * a = row B t 1 ^ 12 * b := by
  open Polynomial in
  let p := fun (T : MatZ) (d v : ℂ) => (C ((T 1 0:ℂ)*d) * X + C (T 1 1:ℂ))^12 * C v
  have he (T : MatZ) (d v u : ℂ) : (p T d v).eval u = row T (d*u) 1 ^ 12 * v := by simp [p,row,mul_assoc]
  have hp : p A n a = p B 1 b := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hu : Function.Injective (fun k : ℤ => z + (k:ℂ)) :=
      fun _ _ h' => Int.cast_injective (add_left_cancel h')
    apply (infinite_range_of_injective hu).mono
    rintro _ ⟨k,rfl⟩
    simp only [mem_setOf_eq,he,one_mul]
    exact h k
  simpa only [he,one_mul] using congrArg (Polynomial.eval t) hp

private theorem nonconstant (A B : SL(2,ℤ)) {n : ℕ} (hn : 1 < n) (c : ℂ) :
    ¬ ∀ z : ℂ, 0 < z.im → disc (frac A ((n:ℂ)*z)) = c * disc (frac B z) := by
  intro h
  have hd (G : SL(2,ℤ)) : 0 < (G:MatZ).det := by rw [G.property];norm_num
  have hb (z : ℂ) (hz : 0 < z.im) : 0 < ((n:ℂ)*z).im := by
    simpa using mul_pos (Nat.cast_pos.mpr (by omega : 0 < n) : (0:ℝ)<n) hz
  have he (z : ℂ) (hz : 0 < z.im) :
      row A ((n:ℂ)*Complex.I) 1 ^ 12 * disc ((n:ℂ)*z) = row B Complex.I 1 ^ 12 * (c*disc z) := by
    apply free_row _ _ _ _ _ (z:=z) _ Complex.I
    intro k
    have hw : 0 < (z+k).im := by simpa using hz
    have ht := h (z+k) hw
    rw [disc_action A (hb _ hw),disc_action B hw,disc_translate hz k] at ht
    have hu : disc ((n:ℂ)*(z+k)) = disc ((n:ℂ)*z) := by
      rw [show (n:ℂ)*(z+k) = n*z + ((n:ℤ)*k:ℤ) by push_cast;ring,disc_translate (hb _ hz)]
    rw [hu] at ht
    exact ht.trans (mul_left_comm ..)
  let D := row A ((n:ℂ)*Complex.I) 1 ^ 12
  let E := row B Complex.I 1 ^ 12 * c
  have hD : D ≠ 0 := pow_ne_zero _ (row_ne (hd A) (hb _ (by simp)))
  have he' (z : ℂ) (hz : 0 < z.im) : disc ((n:ℂ)*z)/disc z = E/D := by
    rw [div_eq_div_iff (disc_ne hz) hD,mul_comm,show E*disc z = row B Complex.I 1^12*(c*disc z) by
      unfold E;ring]
    exact he z hz
  have hv : E/D = 0 := tendsto_nhds_unique tendsto_const_nhds
    ((disc_ratio_limit hn).congr' (cusp_pos.mono he'))
  exact div_ne_zero (disc_ne (hb _ (by simp))) (disc_ne (by simp)) ((he' Complex.I (by simp)).trans hv)

/-- Existential on the two upper half-plane representatives. -/
def Occurs (c x y : ℂ) : Prop :=
  ∃ z w : ℂ, 0 < z.im ∧ 0 < w.im ∧ Delta.J z + 768 = x ∧ Delta.J w + 768 = y ∧ disc z = c * disc w

local instance countableSL : Countable SL(2,ℤ) := by
  haveI : Countable MatZ := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact Subtype.val_injective.countable

/-- Imposing a fixed ratio off the diagonal gives only countably
many values even as the determinant ranges over all positive integers. -/
theorem matched_countable (c : ℂ) :
    {x | ∃ y, Occurs c x y ∧ relatedJ x y ∧ x ≠ y}.Countable := by
  let F := fun (n : ℕ) (A B : SL(2,ℤ)) (z : ℂ) => disc (frac A ((n:ℂ)*z)) - c * disc (frac B z)
  have ha (A : SL(2,ℤ)) (z : ℂ) (hz : 0 < z.im) : AnalyticAt ℂ (fun t => disc (frac A t)) z := by
    have hd : 0 < (A:MatZ).det := by rw [A.property];norm_num
    exact (lift_analytic CuspForm.discriminant (frac_pos hd hz)).comp (analytic_frac hd hz)
  have hd (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : 0 < z.im) : 0 < ((n:ℂ)*z).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hn : (0:ℝ)<n) hz
  let S := fun (n : ℕ) A B => (fun z : ℂ => Delta.J ((n:ℂ)*z)+768) ''
    ({z | F n A B z = 0} ∩ {z | 0 < z.im})
  have hc (n : ℕ) (hn : 1 < n) (A B : SL(2,ℤ)) : (S n A B).Countable := by
    apply Set.Countable.image
    apply HeckeLift.analytic_count (convex_halfSpace_im_gt 0).isPreconnected
    · intro z hz
      exact ((ha A _ (hd n (by omega) z hz)).comp (analyticAt_const.mul analyticAt_id)).sub
        (analyticAt_const.mul (ha B z hz))
    exact fun hh => nonconstant A B hn c (fun z hz => sub_eq_zero.mp (hh z hz))
  apply ((to_countable {n : ℕ | 1 < n}).biUnion (fun n hn =>
    countable_iUnion fun A => countable_iUnion (hc n hn A))).mono
  rintro x ⟨y,⟨z,w,hz,hw,hx,hy,hf⟩,⟨N,hN,hm⟩,hne⟩
  obtain ⟨n,hn,_,t,ht,he⟩ := HeckeDegree.sheet_of_correspondence hN hm
  have h₁ : Delta.J ((n:ℂ)*t) + 768 = x := congrFun he 0
  have h₂ : Delta.J t + 768 = y := congrFun he 1
  have hp : 1 < n := by
    by_contra! h
    rw [show n=1 by omega,Nat.cast_one,one_mul] at h₁
    exact hne (h₁.symm.trans h₂)
  obtain ⟨A,hA⟩ := (Delta.J_eq_iff hz (hd n hn t ht)).mp (add_right_cancel (hx.trans h₁.symm))
  obtain ⟨B,hB⟩ := (Delta.J_eq_iff hw ht).mp (add_right_cancel (hy.trans h₂.symm))
  refine mem_iUnion₂.mpr ⟨n,hp,mem_iUnion₂.mpr ⟨A,B,t,⟨?_,ht⟩,h₁⟩⟩
  simp only [mem_setOf_eq,F,hA,hB,hf,sub_self]

end
end ZilberPink.Legendre.CM.Node.Continuation

/-!
# Exceptional ratios in one chart on a smooth curve

At an unmatched point a discriminant identity is either isolated
or the first invariant is locally constant. Second countability
then controls the set of invariant values.
-/

namespace ZilberPink.Legendre.CM.Node.Continuation
open Coordinates Filter Set IncidenceCount
open scoped Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

private theorem analytic_dichotomy {x : X} (L : M.LocalPlot univ x 1)
    {f : X → ℂ} (hf : AnalyticAt ℂ (f ∘ L.g) 0) :
    M.Near x (fun y => f y = 0) ∨ M.Near x (fun y => f y = 0 → y = x) := by
  let v := fun t : ℂ => fun _ : Fin 1 => t
  have hv : AnalyticAt ℂ v 0 := AnalyticAt.pi fun _ => analyticAt_id
  have he (t : Vec 1) : v (t 0) = t := funext fun i => congrArg t (Subsingleton.elim 0 i)
  have ht : Tendsto (fun t : Vec 1 => t 0) (𝓝 0) (𝓝 0) := (continuous_apply 0).tendsto _
  rcases (hf.comp_of_eq hv rfl).eventually_eq_zero_or_eventually_ne_zero with h|h
  · left
    apply L.near_of_eventually
    simpa only [Function.comp_apply,he] using ht.eventually h
  right
  apply L.near_of_eventually
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp h)] with t hn h'
  have h₀ : t 0 = 0 := by
    by_contra ha
    apply hn ha
    simpa only [Function.comp_apply,he] using h'
  rw [←he t,h₀,show v 0 = 0 from rfl,L.center]

theorem countable_image_of_local {P : Set X} {g : X → ℂ}
    (hp : ∀ x ∈ P, ∃ S : Set ℂ, S.Countable ∧ M.Near x (fun y => y ∈ P → g y ∈ S)) :
    (g '' P).Countable := by
  have hh : ((g ∘ M.value) '' (M.value ⁻¹' P)).Countable := by
    apply Fuchsian.Infinitesimal.Equations.Exceptions.countable_of_near
    intro p h
    obtain ⟨S,hS,he⟩ := hp (M.value p) h
    refine ⟨S,hS,?_⟩
    rw [←M.point_value p,M.eventually_point_iff]
    exact he
  apply hh.mono
  rintro _ ⟨x,hx,he⟩
  exact ⟨M.point x,hx,he⟩

variable [IrreducibleSpace X] {A B : UpperCharts M} {x : X}

omit [IrreducibleSpace X] in
private theorem related_of_germ {W : RationalChange 2} (h : MatchGerm A B W.l x x) :
    relatedJ (A.jValue x) (B.jValue x) := by
  have hz := A.pos x x (A.covers x)
  have hw := B.pos x x (B.covers x)
  obtain ⟨_,n,hn,_,ht⟩ := IsogenyHeight.exists_boundedMatch hz hw ⟨W,h.self⟩
  exact ⟨n,hn,(correspondence_iff_matches hn hz hw).mpr ht⟩

def Marked (A B : UpperCharts M) (i : X) (T U : RationalChange 2) (c : X → ℂ) : Set X :=
  {x | x ∈ A.patch i ∧ x ∈ B.patch i ∧ ¬relatedJ (A.jValue x) (B.jValue x) ∧
    form T.l (A.value i x) = c x * form U.l (B.value i x)}

theorem countable_marked (hs : M.Smooth) (hd : M.SmoothOfDim 1) (A B : UpperCharts M)
    (i : X) (T U : RationalChange 2) (c : X → ℂ) (hc : ∀ x, M.GermAnalytic c x) :
    (A.jValue '' Marked A B i T U c).Countable := by
  apply countable_image_of_local (M:=M)
  rintro x ⟨hi,hj,hn,_⟩
  obtain ⟨L⟩ := hd.exists_local_plot x
  refine ⟨{A.jValue x},countable_singleton _,?_⟩
  by_cases h : M.Near x (fun y => A.value x y = A.value x x)
  · apply (h.and (A.openPatch _ _ (A.covers x))).mono
    rintro y ⟨he,hm⟩ _
    rw [mem_singleton_iff,A.jValue_patch hm,he]
    rfl
  let F := fun y => form T.l (A.value i y)-c y*form U.l (B.value i y)
  have ha (V : UpperCharts M) (W : Mat 2) (hv : x ∈ V.patch i) :
      AnalyticAt ℂ (fun t => form W (V.value i (L.g t))) 0 :=
    (form_analytic W (V.pos i x hv)).comp_of_eq (V.analytic i 1 L.g L.plot (by rwa [L.center]))
      (by simp [L.center])
  have hF : AnalyticAt ℂ (F ∘ L.g) 0 := (ha A _ hi).sub (((L.center.symm ▸ hc x).plot L.plot).mul (ha B _ hj))
  rcases analytic_dichotomy L hF with hm|hm
  · have he : Holds A B T.l U.l c i x := hm.mono fun _ hx => sub_eq_zero.mp hx
    let T' := T.comp (A.variation.transition hi (A.covers x))
    let U' := U.comp (B.variation.transition hj (B.covers x))
    have he' : Holds A B T'.l U'.l c x x :=
      (changed (A:=A) (B:=B) hi hj rfl rfl).mpr he
    obtain ⟨W,hW⟩ := he'.rational hs hc h
    exact (hn (related_of_germ hW)).elim
  exact hm.mono fun y he hy => by rw [he (sub_eq_zero.mpr hy.2.2.2)]; exact mem_singleton _

open MatrixGroups
attribute [local instance] countableSL

private theorem as_form (R : SL(2,ℤ)) {z : ℂ} (hz : 0 < z.im) :
    disc (frac R z) = form (modularChange R).l z := disc_action R hz

theorem countable_smooth (hs : M.Smooth) (hd : M.SmoothOfDim 1) (A B : UpperCharts M) (c : X → ℂ) (hc : ∀ x, M.GermAnalytic c x) :
    (A.jValue '' {x | ¬relatedJ (A.jValue x) (B.jValue x) ∧ Occurs (c x) (A.jValue x) (B.jValue x)}).Countable := by
  apply countable_image_of_local (M:=M)
  intro i _
  let S := fun (R T : SL(2,ℤ)) => A.jValue '' Marked A B i (modularChange R) (modularChange T) c
  have hu : (⋃ R, ⋃ T, S R T).Countable :=
    countable_iUnion fun _ => countable_iUnion fun _ => countable_marked hs hd _ _ _ _ _ _ hc
  refine ⟨_,hu,?_⟩
  apply ((A.openPatch i i (A.covers i)).and (B.openPatch i i (B.covers i))).mono
  rintro x ⟨ha,hb⟩ ⟨hh,he⟩
  obtain ⟨z,w,hz,hw,h₁,h₂,h₃⟩ := he
  rw [A.jValue_patch ha] at h₁
  rw [B.jValue_patch hb] at h₂
  obtain ⟨R,hR⟩ := (Delta.J_eq_iff hz (A.pos i x ha)).mp (add_right_cancel h₁)
  obtain ⟨T,hT⟩ := (Delta.J_eq_iff hw (B.pos i x hb)).mp (add_right_cancel h₂)
  rw [←hR,←hT,as_form _ (A.pos i x ha),as_form _ (B.pos i x hb)] at h₃
  exact mem_iUnion₂.mpr ⟨R,T,x,⟨ha,hb,hh,h₃⟩,rfl⟩

end
end ZilberPink.Legendre.CM.Node.Continuation

namespace ZilberPink.Legendre.CM.Node.Continuation
open Coordinates ModelObj TriangleCusp Set AffineLine HeckeExcess IncidenceCount
noncomputable section
variable {k : ℕ}

def scalar (w : ℂ ⊕ Fin k) (v : Vec k) : ℂ := w.elim id v

private def points (Y : Subvariety (power k).X) (i j : Fin k) (w : ℂ ⊕ Fin k) :=
  {x ∈ (Y : Set (power k).X) | ¬relatedJ (Invariants x i) (Invariants x j) ∧ Occurs (scalar w (Invariants x)) (Invariants x i) (Invariants x j)}

private theorem countable_lift (Y : Subvariety (power k).X) (hd : sdim Y ≤ 1) (i j : Fin k) (w : ℂ ⊕ Fin k) :
    ((fun x => Invariants x i) '' points Y i j w).Countable := by
  by_cases h : 0 < sdim Y
  swap
  · obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
    have he : point x = Y := by
      by_contra hn
      exact h ((Int.natCast_nonneg _).trans_lt (sdim_strictMono (power k).smooth.1
        (lt_of_le_of_ne (show point x ≤ Y from singleton_subset_iff.mpr hx) hn)))
    rw [←he]
    exact ((countable_singleton x).mono fun _ ht => ht.1).image _
  obtain ⟨P⟩ := (power k).exists_smoothPiece Y
  have hr : P.regular.imageClosure (whole P.B.X) = Y := by
    apply SetLike.coe_injective
    change closure (P.val '' univ) = _
    rw [image_univ,P.closure_range]
  have hdim : sdim (whole P.B.X) = 1 := by
    rw [←P.regular.sdim_imageClosure_eq_of_injOn _ P.embedding.injective.injOn,hr]
    omega
  have hs : P.B.M.SmoothOfDim 1 := by
    have he : (Order.height (whole P.B.X)).toNat = 1 := by
      change ((Order.height (whole P.B.X)).toNat : ℤ) = 1 at hdim
      omega
    rw [←he]
    exact P.B.smooth.2
  have hc : ((Y : Set (power k).X) ∩ P.Uᶜ).Finite := by
    apply (power k).M.finite_proper_curve hd (Y.isClosed.inter P.isOpen.isClosed_compl) inter_subset_left
    obtain ⟨x,hx,hy⟩ := P.nonempty
    exact fun he => (he hy).2 hx
  let A := fun i => (PeriodSquare.parameter ((origin.slot_regular Factors.line k i).comp P.regular)).charts
  have hA (i : Fin k) (x : P.B.X) : (A i).jValue x = Invariants (P.val x) i :=
    Delta.J_patch _ ((A i).covers x)
  let c := fun t => scalar w (Invariants (P.val t))
  have hG (x : P.B.X) : P.B.M.GermAnalytic c x := by
    rcases w with d|l
    · obtain ⟨K⟩ := hs.exists_local_plot x
      exact ProjectiveModel.GermAnalytic.of_plot K analyticAt_const
    have he : c = (A l).jValue := funext fun t => (hA l t).symm
    rw [he]
    exact (A l).analytic_jValue P.B.smooth x
  have hf := countable_smooth P.B.smooth hs (A i) (A j) c hG
  apply (hf.union ((hc.image (fun x => Invariants x i)).countable)).mono
  rintro _ ⟨x,⟨hx,he,ht⟩,rfl⟩
  by_cases hu : x ∈ P.U
  · obtain ⟨t,rfl⟩ := P.range_val.symm.subset ⟨hu,hx⟩
    left
    refine ⟨t,?_,hA i t⟩
    simpa only [mem_setOf_eq,hA,c] using And.intro he ht
  right
  exact ⟨x,⟨hx,hu⟩,rfl⟩

theorem countable_graph (C : Subvariety (target k).X) (hd : sdim C ≤ 1)
    (i j : Fin k) (w : ℂ ⊕ Fin k) :
    {x | ∃ v : Vec k, into v ∈ (C : Set (target k).X) ∧ v i = x ∧
      ¬relatedJ (v i) (v j) ∧ Occurs (scalar w v) (v i) (v j)}.Countable := by
  let I := regular_invariants k
  let S := (invariants k) ⁻¹' (C : Set (target k).X)
  have hc : IsClosed S := C.isClosed.preimage I.continuous
  have hd' (Y : Subvariety (power k).X) (h : Y ∈ maximalMembers (inside S)) : sdim Y ≤ 1 := by
    have hY : I.imageClosure Y ≤ C := closure_minimal (image_subset_iff.mpr h.1) C.isClosed
    have hh := (sdim_strictMono (target k).smooth.1).monotone hY
    rw [I.dimension_of_finite_fiberIn Y (fun x => (finite_invariants k x).subset inter_subset_right)] at hh
    exact hh.trans hd
  letI := (power k).M.noetherian
  apply ((finite_maximalMembers_inside hc).countable.biUnion
    (fun Y hY => countable_lift Y (hd' Y hY) i j w)).mono
  rintro x ⟨v,hxy,rfl,he,ht⟩
  obtain ⟨z,hz⟩ := surjective_invariants k v
  have ha : z ∈ S := by
    change into (Invariants z) ∈ (C : Set _)
    rwa [hz]
  obtain ⟨Y,hY,hm⟩ := exists_maximal_inside hc (show point z ∈ inside S from singleton_subset_iff.mpr ha)
  exact mem_iUnion₂.mpr ⟨Y,hY,z,⟨hm rfl,by rw [hz]; exact ⟨he,ht⟩⟩,congrFun hz i⟩

theorem countable_curve (C : Subvariety (target 2).X) (hd : sdim C ≤ 1) (c : ℂ) :
    {x | ∃ y, into ![x,y] ∈ (C : Set (target 2).X) ∧ x ≠ y ∧ Occurs c x y}.Countable := by
  apply ((matched_countable c).union (countable_graph C hd 0 1 (.inl c))).mono
  rintro x ⟨y,h,hne,ho⟩
  by_cases hr : relatedJ x y
  · exact .inl ⟨y,ho,hr,hne⟩
  exact .inr ⟨![x,y],h,rfl,hr,ho⟩

end
end ZilberPink.Legendre.CM.Node.Continuation

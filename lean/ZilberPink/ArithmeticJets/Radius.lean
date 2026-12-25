import ZilberPink.ArithmeticJets.Regular
import ZilberPink.ArithmeticJets.OrbitNorm
import ZilberPink.ArithmeticJets.Quadratic
import ZilberPink.ArithmeticJets.Derivatives
import ZilberPink.ArithmeticJets.TraceDual
import ZilberPink.FrameTaylorCenters

/-!
# Taylor bounds at an ordinary center

Apply the orbit norm to regular functions on a connected normal
arithmetic covering. The radius loss depends on the deck group order.
-/

namespace ZilberPink.ArithmeticFrame.JetBound
open RiemannCover FrameTaylor
noncomputable section
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G]
  (L : FieldOfConstants) (D : Deck M G) (h : M.IsArithmetic) (x : M.Ω)

def branches (f : M.Ω → ℂ) (g : G) : PowerSeries L := value L M (D.act g x) f

private theorem base (g : G) : (M.π (D.act g x)).val = (M.π x).val :=
  congrArg Subtype.val ((D.arrow g).proj _)

include h in
private theorem branches_const (q : ℚ) :
    branches L D x (fun _ => (q:ℂ)) = fun _ => PowerSeries.C (q:L) :=
  funext fun g => Defined.value_const h (base D x g) q

/-- Take the expansions of one regular function simultaneously
on an entire fiber. -/
def branchRing : Subring (G → PowerSeries L) where
  carrier := {b | ∃ f, Defined L M (M.π x).val f ∧ b = branches L D x f}
  one_mem' := ⟨_,Defined.const h 1, by rw [branches_const L D h]; simp; rfl⟩
  zero_mem' := ⟨_,Defined.const h 0, by rw [branches_const L D h]; simp; rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨u,hu,rfl⟩
    exact ⟨_,hf.add hu h,funext fun g => (hf.value_add hu h (base D x g)).symm⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨u,hu,rfl⟩
    exact ⟨_,hf.mul hu h,funext fun g => (hf.value_mul hu h (base D x g)).symm⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    let hc := Defined.const (L:=L) (z:=(M.π x).val) h (-1)
    refine ⟨_,hc.mul hf h,funext fun g => ?_⟩
    change -value L M (D.act g x) f = value L M (D.act g x) _
    rw [hc.value_mul hf h (base D x g),Defined.value_const h (base D x g)]
    simp

theorem hasse_mem (b : branchRing L D h x) (i : ℕ) :
    (fun g => Jets.hasse i (b.val g)) ∈ branchRing L D h x := by
  obtain ⟨f,hf,he⟩ := b.property
  rw [he]
  exact ⟨_,hf.divided h i,funext fun g => (hf.value_divided h (base D x g) i).symm⟩

variable [ConnectedSpace M.Ω]

private theorem translate_mem {b : G → PowerSeries L} (hb : b ∈ branchRing L D h x) (g : G) :
    (fun t => b (g*t)) ∈ branchRing L D h x := by
  obtain ⟨f,hf,rfl⟩ := hb
  refine ⟨_,hf.pull h h (D.arrow g),funext fun t => ?_⟩
  dsimp only [branches]
  rw [hf.value_pull h h (D.arrow g) (base D x t),show D.act (g*t) x = _ from D.mul ..]

omit [ConnectedSpace M.Ω] in
private theorem value_sum {I : Type} (h : M.IsArithmetic) (s : Finset I) (u : I → M.Ω → ℂ)
    (hu : ∀ i, Defined L M (M.π x).val (u i)) :
    value L M x (fun y => ∑ i ∈ s, u i y) = ∑ i ∈ s, value L M x (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Defined.value_const (L:=L) h (x:=x) rfl 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [(hu i).value_add (Defined.sum h s hu) h rfl,ih]

variable [Fintype G] {v : AbsoluteValue L ℝ} {a : ℝ}

private theorem diagonal_bound (hna : IsNonarchimedean v) (ha : 0 < a)
    (hp : ∀ t ∈ P, ∃ c : L, (c:ℂ) = t-(M.π x).val ∧ a ≤ v c)
    {b : G → PowerSeries L} (hb : b ∈ branchRing L D h x) (he : ∀ g, b g = b 1) :
    PowerSeries.HasGaussNorm v a (b 1) := by
  obtain ⟨f,hf,rfl⟩ := hb
  let u := fun g => f ∘ D.act g
  have hu (g) : Defined L M (M.π x).val (u g) := hf.pull h h (D.arrow g)
  let b := fun y => ∑ g, u g y
  have hb : Defined L M (M.π x).val b := Defined.sum h Finset.univ hu
  have hi (g y) : b (D.act g y) = b y := by
    change _ = ∑ t, u t y
    rw [← Equiv.sum_comp (Equiv.mulRight g)]
    exact Finset.sum_congr rfl fun i _ => congrArg f (D.mul i g y).symm
  let c : L := Fintype.card G
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he' (g) : value L M x (u g) = branches L D x f 1 :=
    (hf.value_pull h h (D.arrow g) rfl).trans (he g)
  have hs : value L M x b = PowerSeries.C c * branches L D x f 1 := by
    rw [show value L M x b = _ from value_sum L x h Finset.univ u hu]
    simp [he',c,nsmul_eq_mul]
  have hbd := Jets.bounded_mul hna ha.le (Jets.bounded_const (v:=v) (a:=a) c⁻¹)
    (rational_bound D h hb hi hna ha hp (x:=x) rfl)
  rw [hs,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at hbd
  exact hbd

def branchData (hna : IsNonarchimedean v) (ha : 0 < a)
    (hp : ∀ t ∈ P, ∃ c : L, (c:ℂ) = t-(M.π x).val ∧ a ≤ v c) :
    UniversalNorm.Data L G v a :=
  ⟨branchRing L D h x,fun _ => translate_mem L D h x,
   fun _ => diagonal_bound L D h x hna ha hp,hna,ha⟩

end
end ZilberPink.ArithmeticFrame.JetBound

namespace ZilberPink.ArithmeticFrame.JetBound
open RiemannCover FrameTaylor MonoidAlgebra
noncomputable section
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {L : FieldOfConstants} {D : Deck M G} {h : M.IsArithmetic} (A : Frame D h) (x : M.Ω)

/-- Evaluating the frame at all lifts gives an invertible matrix.
Consequently its columns also separate the formal branches. -/
theorem independent_branches
    (he : ∀ i, Defined L M (M.π x).val (A.coefficient i)) :
    ∃ e : G → branchRing L D h x, (Matrix.of fun i j => (e i).val j).det ≠ 0 := by
  let e (i : G) : branchRing L D h x :=
    ⟨branches L D x (A.coefficient (true,i)),_,he (true,i),rfl⟩
  let U := Matrix.of fun i j => (e i).val j
  let c := (algebraMap L ℂ).comp (PowerSeries.constantCoeff (R:=L))
  let V := Matrix.of fun g i => (A.inverse (D.act g x)).coeff (i⁻¹)
  have hc (i j : G) : c (U i j) = (A.value (D.act j x)).coeff i := by
    have hj : (M.π (D.act j x)).val = (M.π x).val := congrArg Subtype.val ((D.arrow j).proj _)
    have H := (he (true,i)).value_coeff hj 0
    simpa [U,e,c,branches,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      OrbitDescent.Jet.coeff,Frame.coefficient] using H
  have hi : V * U.map c = 1 := by
    ext g t
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Matrix.map_apply,hc,V,Matrix.of_apply]
    simp_rw [mul_comm ((A.inverse _).coeff _)]
    rw [frame_pairing,A.action,A.inverse_action,mul_assoc,← mul_assoc (A.value _),A.right,one_mul,← map_mul]
    change (Finsupp.single (t*g⁻¹) (1:ℂ)) 1 = _
    simp [Finsupp.single_apply,mul_inv_eq_one,eq_comm]
  refine ⟨e,fun he' => ?_⟩
  have hz : U.det = 0 := he'
  have hh := congrArg Matrix.det hi
  rw [Matrix.det_mul,show (U.map c).det = c U.det from (c.map_det U).symm,hz,map_zero,mul_zero,Matrix.det_one] at hh
  exact zero_ne_one hh

end
end ZilberPink.ArithmeticFrame.JetBound

namespace ZilberPink.UniversalNorm.Data
noncomputable section
variable {K G : Type} [Field K] [CharZero K] [Group G] [Fintype G] [DecidableEq G]
    {v : AbsoluteValue K ℝ} {a : ℝ} (D : Data K G v a)

/-- The loss in Taylor radius is at most the cube of the absolute
value of the number of sheets. -/
theorem radius (hs : D.Stable)
    (he : ∃ e : G → D.ring, (Matrix.of fun i j => (e i).val j).det ≠ 0)
    (f : D.ring) (g : G) :
    PowerSeries.HasGaussNorm v (a * v (Fintype.card G : K)^3) (D.ev g f) := by
  have hv : 0 < v (Fintype.card G : K) := v.pos (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hb := (one_le_inv₀ hv).mpr (Jets.nat_le_one D.nonarch (Fintype.card G))
  have h := D.radius_of_dual hs D.boundsOrder hb (fun _ hf => D.beta_eq_norm hf) D.coeff_le
    (fun _ hc => D.boundsOrder.basis (inv_pos.mpr hv) hc he) f g
  simpa only [inv_pow,div_inv_eq_mul] using h

end
end ZilberPink.UniversalNorm.Data

namespace ZilberPink.ArithmeticFrame.JetBound
open RiemannCover FrameTaylor
noncomputable section
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
  {G : Type} [Group G] [Finite G] {D : Deck M G} {h : M.IsArithmetic}
  {L : FieldOfConstants} {v : AbsoluteValue L ℝ} {a : ℝ} {z : ℂ}

/-- On a connected normal arithmetic cover, the bound at an ordinary
center depends only on the distances to the punctures and the group
order. The frame and the test function must have expansions in L. -/
theorem order_radius (A : Frame D h) (hA : ∀ i, Defined L M z (A.coefficient i))
    (hna : IsNonarchimedean v) (ha : 0 < a)
    (hp : ∀ t ∈ P, ∃ c : L, (c:ℂ) = t-z ∧ a ≤ v c)
    (x : M.Ω) (hx : (M.π x).val = z) (f : M.Ω → ℂ) (hf : Defined L M z f) :
    PowerSeries.HasGaussNorm v (a * v (Nat.card G : L)^3) (value L M x f) := by
  classical
  subst z
  letI := Fintype.ofFinite G
  let U := branchData L D h x hna ha hp
  let b : U.ring := ⟨branches L D x f, f, hf, rfl⟩
  have he := U.radius (hasse_mem L D h x) (independent_branches A x hA) b 1
  change PowerSeries.HasGaussNorm v _ (value L M ((D.arrow 1).map x) f) at he
  rwa [D.one,← Nat.card_eq_fintype_card] at he

end
end ZilberPink.ArithmeticFrame.JetBound

namespace ZilberPink.ArithmeticFrame.JetBound
open RiemannCover FrameTaylor
noncomputable section
variable {P T : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Finite G]
  {D : Deck M G} {h : M.IsArithmetic} {Q : ℕ}

/-- After extending the coefficient field once, every further field
admits the same lower bound at all lifts of the centers. -/
def Radius (M : Model P n) (T : Finset ℂ) (Q : ℕ) : Prop :=
  ∃ K : FieldOfConstants, NumberField K ∧ ∀ (L : FieldOfConstants), K ≤ L →
  ∀ v : AbsoluteValue L ℝ, IsNonarchimedean v → ∀ z ∈ T, ∀ a : ℝ, 0 < a →
  (∀ t ∈ P, ∃ c : L, (c:ℂ) = t-z ∧ a ≤ v c) →
  ∀ x : M.Ω, (M.π x).val = z → ∀ f, Defined L M z f →
    PowerSeries.HasGaussNorm v (a * v (Q:L)) (value L M x f)

theorem Radius.mono (hr : Radius M T Q) {R : ℕ} (hd : Q ∣ R) : Radius M T R := by
  obtain ⟨r,rfl⟩ := hd
  obtain ⟨K,hK,hs⟩ := hr
  refine ⟨K,hK,fun L hL v hna z hz a ha hp x hx f hf => ?_⟩
  refine Jets.bounded_mono (mul_nonneg ha.le (v.nonneg _)) ?_ (hs L hL v hna z hz a ha hp x hx f hf)
  rw [Nat.cast_mul,map_mul,← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg ha.le (v.nonneg _)) (Jets.nat_le_one hna _)

private theorem frame_constants (A : Frame D h) (hT : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ K : FieldOfConstants, NumberField K ∧ ∀ L, K ≤ L →
      ∀ z ∈ T, ∀ i, Defined L M z (A.coefficient i) := by
  obtain ⟨K,B,hK,hB,_,he⟩ := A.taylor hT
  refine ⟨K,hK,fun L hL z hz i => Defined.of_coeff (A.coefficient_regular i) ?_⟩
  exact fun x hx j => hL ((he x (hx.symm ▸ hz) i).field hB j)

theorem radius_card [ConnectedSpace M.Ω] (D : Deck M G) (h : M.IsArithmetic)
    (hT : ∀ z ∈ T, IsAlgebraic ℚ z) : Radius M T ((Nat.card G)^3) := by
  obtain ⟨A⟩ := D.frame h
  obtain ⟨K,hK,hA⟩ := frame_constants A hT
  refine ⟨K,hK,fun L hL v hna z hz a ha hp x hx f hf => ?_⟩
  rw [Nat.cast_pow,map_pow]
  exact order_radius A (hA L hL z hz) hna ha hp x hx f hf

/-- Over a normal quotient, the radius costs only |4| per
degree-two step in the kernel. -/
theorem radius_extension [ConnectedSpace M.Ω] (D : Deck M G) (h : M.IsArithmetic)
    {l : ℕ} {N : Model P l} [ConnectedSpace N.Ω] {H : Type} [Group H] [Finite H]
    {D' : Deck N H} {h' : N.IsArithmetic} (A : Frame D' h') (p : Arrow M N) (r : G →* H)
    (hc : ∀ g x, p.map (D.act g x) = D'.act (r g) (p.map x))
    {k : ℕ} (hk : Nat.card r.ker = 2^k) (hT : ∀ z ∈ T, IsAlgebraic ℚ z) :
    Radius M T ((Nat.card H)^3 * 4^k) := by
  letI := Fintype.ofFinite H
  letI := Fintype.ofFinite G
  obtain ⟨K,hK,he⟩ := frame_constants A hT
  refine ⟨K,hK,fun L hL v hna z hz a ha hp x hx f hf => ?_⟩
  let b := a * v (Nat.card H : L)^3
  have hv : 0 < v (Nat.card H : L) := v.pos (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hb : 0 < b := mul_pos ha (pow_pos hv _)
  have hba : b ≤ a := mul_le_of_le_one_right ha.le (pow_le_one₀ hv.le (Jets.nat_le_one hna _))
  have hp' : ∀ t ∈ P, ∃ c : L, (c:ℂ) = t-z ∧ b ≤ v c := by
    intro t ht
    obtain ⟨c,hc',hl⟩ := hp t ht
    exact ⟨c,hc',hba.trans hl⟩
  have hA := he L hL z hz
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow,← mul_assoc]
  exact step D A p r hc h hk hna hb hp' hA
    (fun y hy i => order_radius A hA hna ha hp y hy _ (hA i)) x hx f hf

end
end ZilberPink.ArithmeticFrame.JetBound

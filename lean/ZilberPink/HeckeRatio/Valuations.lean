import ZilberPink.HeckeRatio.Jets
import ZilberPink.HeckeRatio.Product

/-!
# Fixed algebraic units near the origin of a valuation ring
-/

namespace ZilberPink.Legendre.CM.DiscPart

open ModularValuation Node.HeckeTarget Polynomial
noncomputable section

variable {V : ValuationSubring ℂ} {t a b x y : ℂ}

structure UnitBound (V : ValuationSubring ℂ) (a x : ℂ) : Prop where
  ne : x ≠ 0
  direct : a*x ∈ V
  inverse : a/x ∈ V

private theorem nat_scale {A B : ℕ} (h : A ∣ B) (hx : (A:ℂ)*x ∈ V) : (B:ℂ)*x ∈ V := by
  obtain ⟨u,rfl⟩ := h
  rw [Nat.cast_mul,mul_right_comm]
  exact V.toSubring.mul_mem hx (natCast_mem V.toSubring u)

theorem unit_bound (P : Polynomial Coeff) (hP : P.eval 0 ≠ 0) :
    ∃ A : ℕ, 0 < A ∧ ∀ {B : ℕ}, A ∣ B →
      ∀ {V : ValuationSubring ℂ} {t : ℂ}, (B:ℂ)*t ∉ V → UnitBound V B (aeval t⁻¹ P) := by
  let c := P.eval 0
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast hP
  obtain ⟨H,hH⟩ : X ∣ C c⁻¹*P - 1 := X_dvd_iff.mpr (by
    rw [coeff_zero_eq_eval_zero]
    simp [c,hP])
  obtain ⟨a,ha,h₁⟩ := denominator c
  obtain ⟨b,hb,h₂⟩ := denominator c⁻¹
  obtain ⟨e,he,h₃⟩ := disk_integral H
  refine ⟨a*b*e,by positivity,fun {B} hB {V t} ht => ?_⟩
  have ha' : a ∣ B := (dvd_mul_right a b).trans ((dvd_mul_right _ e).trans hB)
  have hb' : b ∣ B := (dvd_mul_left b a).trans ((dvd_mul_right _ e).trans hB)
  have he' : e ∣ B := (dvd_mul_left e _).trans hB
  have hB' := (mul_ne_zero_iff.mp (pole_ne V ht)).1
  have ht' : t ∉ V := fun h => ht (V.toSubring.mul_mem (natCast_mem V.toSubring B) h)
  have h₄ := h₃ V.toSubring (fun _ h => integral_mem V h) _ (V.nonunits_subset (inv_small V ht'))
  let u := (c:ℂ)⁻¹*aeval t⁻¹ P
  have h₅ : u-1 ∈ V.nonunits := by
    have h := congrArg (aeval t⁻¹) hH
    rw [map_sub,map_mul,aeval_C,map_inv₀,map_one,map_mul,aeval_X] at h
    change u-1=_ at h
    rw [h]
    convert mul_nonunit V (nat_scale he' h₄) (inv_small V ht) using 1
    rw [mul_inv_rev]
    field_simp
  have hu : u ∈ V := by simpa using V.toSubring.add_mem (V.nonunits_subset h₅) V.one_mem
  have hn : u ∉ V.nonunits := by
    intro hn
    have hh := V.nonunits.sub_mem hn h₅
    simp [V.mem_nonunits_iff_or,V.one_mem] at hh
  rw [V.mem_nonunits_iff_or,not_or,not_not] at hn
  have h₂' : (b:ℂ)*(c:ℂ)⁻¹ ∈ O := h₂
  rw [show aeval t⁻¹ P = (c:ℂ)*u by simp [u,hc]]
  refine ⟨mul_ne_zero hc hn.1,?_,?_⟩
  · rw [←mul_assoc]
    exact V.toSubring.mul_mem (nat_scale ha' (integral_mem V h₁)) hu
  · rw [div_eq_mul_inv,mul_inv,←mul_assoc]
    exact V.toSubring.mul_mem (nat_scale hb' (integral_mem V h₂')) hn.2

end
end ZilberPink.Legendre.CM.DiscPart

/-!
# Uniform integrality at poles

For a family of valuation rings with distinguished parameters X,
a function is bounded if one positive integer D clears it at every
place where DX lies outside the valuation ring. Such functions form
a ring containing the constants algebraic over the rationals.
-/

namespace ZilberPink.Legendre.CM.DiscPart.Plane

open Node.HeckeTarget Polynomial
noncomputable section

variable {I : Type*} (V : I → ValuationSubring ℂ) (x : I → ℂ)

private theorem weaken {B D : ℕ} (h : B ∣ D) {v : ValuationSubring ℂ} {t : ℂ}
    (ht : (B:ℂ)*t ∈ v) : (D:ℂ)*t ∈ v := by
  obtain ⟨a,rfl⟩ := h
  rw [Nat.cast_mul,mul_right_comm]
  exact v.toSubring.mul_mem ht (natCast_mem _ a)

def bounded : Subring (I → ℂ) where
  carrier := {f | ∃ D : ℕ, 0 < D ∧ ∀ i, (D:ℂ)*x i ∉ V i → (D:ℂ)*f i ∈ V i}
  zero_mem' := ⟨1,one_pos,by simp⟩
  one_mem' := ⟨1,one_pos,by simp⟩
  neg_mem' := by
    rintro f ⟨D,hD,h⟩
    exact ⟨D,hD,fun i hi => by simpa using (V i).toSubring.neg_mem (h i hi)⟩
  add_mem' := by
    rintro f g ⟨d,hd,h⟩ ⟨e,he,h'⟩
    refine ⟨d*e,mul_pos hd he,fun i hi => ?_⟩
    have h₁ := dvd_mul_right d e
    have h₂ := dvd_mul_left e d
    rw [Pi.add_apply,mul_add]
    exact (V i).toSubring.add_mem (weaken h₁ (h i (mt (weaken h₁) hi)))
      (weaken h₂ (h' i (mt (weaken h₂) hi)))
  mul_mem' := by
    rintro f g ⟨d,hd,h⟩ ⟨e,he,h'⟩
    refine ⟨d*e,mul_pos hd he,fun i hi => ?_⟩
    rw [Pi.mul_apply,Nat.cast_mul,mul_mul_mul_comm]
    exact (V i).toSubring.mul_mem (h i (mt (weaken (dvd_mul_right d e)) hi))
      (h' i (mt (weaken (dvd_mul_left e d)) hi))

variable {V x} {f g : I → ℂ}

theorem bounded_of_mem (h : ∀ i, f i ∈ V i) : f ∈ bounded V x :=
  ⟨1,one_pos,by simpa using fun i _ => h i⟩

theorem bounded_const (c : Coeff) : (fun _ : I => (c:ℂ)) ∈ bounded V x := by
  obtain ⟨A,hA,h⟩ := denominator c
  exact ⟨A,hA,fun i _ => integral_mem _ h⟩

theorem bounded_inv : (fun i => (x i)⁻¹) ∈ bounded V x :=
  ⟨1,one_pos,by simpa using fun i h => (V i).nonunits_subset (inv_small (V i) h)⟩

theorem bounded_mul (h : f ∈ bounded V x) (h' : g ∈ bounded V x) :
    (fun i => f i*g i) ∈ bounded V x := (bounded V x).mul_mem h h'

theorem bounded_add (h : f ∈ bounded V x) (h' : g ∈ bounded V x) :
    (fun i => f i+g i) ∈ bounded V x := (bounded V x).add_mem h h'

theorem bounded_sub (h : f ∈ bounded V x) (h' : g ∈ bounded V x) :
    (fun i => f i-g i) ∈ bounded V x := (bounded V x).sub_mem h h'

theorem bounded_pow (h : f ∈ bounded V x) (k : ℕ) :
    (fun i => f i^k) ∈ bounded V x := (bounded V x).pow_mem h k

theorem bounded_pol (h : f ∈ bounded V x) (p : Pol) :
    (fun i => aeval (f i) p) ∈ bounded V x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using bounded_add hp hq
  | monomial n c =>
    simp only [aeval_monomial]
    exact bounded_mul (bounded_const c) (bounded_pow h n)

theorem bounded_ev (h : f ∈ bounded V x) (p : PairPol) :
    (fun i => ev (x i)⁻¹ (f i) p) ∈ bounded V x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using bounded_add hp hq
  | monomial n c =>
    simp only [←C_mul_X_pow_eq_monomial,map_mul,map_pow,ev_X,ev_C]
    exact bounded_mul (bounded_pol bounded_inv c) (bounded_pow h n)

theorem bounded_cancel (p : Pol) (hp : p.eval 0 ≠ 0)
    (h : (fun i => f i * aeval (x i)⁻¹ p) ∈ bounded V x) : f ∈ bounded V x := by
  obtain ⟨D,hD,hh⟩ := unit_bound p hp
  obtain ⟨A,hA,h⟩ := h
  refine ⟨D*A,mul_pos hD hA,fun i hi => ?_⟩
  have he := hh (dvd_refl D) (mt (weaken (dvd_mul_right D A)) hi)
  have hg := h i (mt (weaken (dvd_mul_left A D)) hi)
  rw [Nat.cast_mul]
  convert (V i).toSubring.mul_mem he.inverse hg using 1
  field_simp [he.ne]

end
end ZilberPink.Legendre.CM.DiscPart.Plane

/-!
# One divisor valid to every precision in a valuation ring
-/

namespace ZilberPink.Legendre.CM.DiscPart.Plane

open Filter Node.HeckeTarget
noncomputable section

private def At (V : ValuationSubring ℂ) (s x y u : ℂ) (e k : ℕ) :=
  s^(k+1)*(u*y/x-(e:ℂ)^12*(part k y/part k x)) ∈ V

private theorem At.drop {V : ValuationSubring ℂ} {s x y u : ℂ} {e k j : ℕ}
    (hx : x ∉ V) (hy : y ∉ V) (hs : s ∉ V) (ha : s/x ∈ V) (hb : s/y ∈ V)
    (h : At V s x y u e k) (hj : j ≤ k) : At V s x y u e j := by
  have hn := pole_ne V hs
  have ht : s⁻¹^(k-j)*s^(k+1) = s^(j+1) := by
    rw [show k+1=k-j+(j+1) by omega,pow_add,inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hn),one_mul]
  have h₁ := V.toSubring.mul_mem (V.toSubring.pow_mem (V.nonunits_subset (inv_small V hs)) (k-j)) h
  rw [←mul_assoc,ht] at h₁
  have h₂ := V.toSubring.mul_mem (V.toSubring.pow_mem (natCast_mem V.toSubring e) 12)
    (ratio_close V hj hx hy ha hb)
  unfold At
  convert V.toSubring.add_mem h₁ h₂ using 1;ring

theorem simultaneous {N : ℕ} {A : MatZ} {z : ℂ} (hN : 0 < N) (hA : A.det = N) (hz : 0 < z.im)
    (V : ValuationSubring ℂ) {s : ℂ} (hs : s ∉ V)
    (hx : Delta.J z ∉ V) (hy : Delta.J (frac A z) ∉ V)
    (ha : s / Delta.J z ∈ V) (hb : s / Delta.J (frac A z) ∈ V) :
    ∃ e ∈ N.divisors, ∀ k, s^(k+1)*(multiplier N A z * Delta.J (frac A z) / Delta.J z -
      (e:ℂ)^12 * (part k (Delta.J (frac A z)) / part k (Delta.J z))) ∈ V := by
  let H := At V s (Delta.J z) (Delta.J (frac A z)) (multiplier N A z)
  have he : ∀ᶠ k : ℕ in atTop, ∃ e ∈ N.divisors, H e k := .of_forall (by
    intro k
    obtain ⟨e,he,h⟩ := approximate hN V k hA hz hx hy
    exact ⟨e,he,h _ ha hb⟩)
  obtain ⟨e,he,h⟩ := N.divisors.frequently_exists.mp he.frequently
  refine ⟨e,he,fun j => ?_⟩
  obtain ⟨k,hk,h⟩ := frequently_atTop.mp h j
  exact At.drop hx hy hs ha hb h hk

def clear (e : ℕ) (c u : ℂ) :=
  if u - (e:ℂ)^12*c = 0 then (e:ℂ)^12 else u - (e:ℂ)^12*c

structure Sample (G : PairPol) (D : ℕ) where
  V : ValuationSubring ℂ
  x : ℂ
  y : ℂ
  u : ℂ
  e : ℕ
  une : u ≠ 0
  hx : x ∉ V
  hy : y ∉ V
  hd : (D:ℂ)*x/y ∈ V
  relation : ev x⁻¹ (x/y) G = 0
  estimate : ∀ k, ((D:ℂ)*x)^(k+1)*(u*y/x-(e:ℂ)^12*(part k y/part k x)) ∈ V

namespace Sample

variable {G : PairPol} {D : ℕ}

def b (i : Sample G D) := (i.e:ℂ)^12
def v (i : Sample G D) := i.x/i.y
def s (i : Sample G D) := i.x⁻¹
def ring (G : PairPol) (D : ℕ) := bounded (V : Sample G D → _) x

theorem b_mem : b ∈ ring G D := bounded_of_mem fun i => i.V.toSubring.pow_mem (natCast_mem _ _) _
theorem s_mem : s ∈ ring G D := bounded_inv
theorem v_mem (hD : 0 < D) : v ∈ ring G D := ⟨D,hD,fun i _ => by rw [v,←mul_div_assoc];exact i.hd⟩

theorem x_ne (i : Sample G D) : i.x ≠ 0 := pole_ne i.V i.hx
theorem y_ne (i : Sample G D) : i.y ≠ 0 := pole_ne i.V i.hy

theorem control (hD : 0 < D) (k : ℕ) :
    (fun i : Sample G D => i.x^(k+1)*(i.u*part k i.x - i.b*i.v*part k i.y)) ∈ ring G D := by
  refine ⟨D^(k+2),by positivity,fun i _ => ?_⟩
  have hx := part_unit i.V k i.hx
  have hu := i.V.toSubring.mul_mem (i.estimate k) (i.V.toSubring.mul_mem i.hd hx.1)
  convert hu using 1
  rw [Nat.cast_pow,show k+2 = (k+1)+1 by omega,pow_succ (D:ℂ),mul_pow]
  unfold b v
  field_simp [i.x_ne,i.y_ne,hx.2.1]

theorem gap (hD : 0 < D) : (fun i : Sample G D => i.x*(i.u-i.b*i.v)) ∈ ring G D := by
  simpa [part,poly] using control (G:=G) hD 0

theorem u_mem (hD : 0 < D) : u ∈ ring G D := by
  have h := bounded_add (bounded_mul (s_mem (G:=G) (D:=D)) (gap hD)) (bounded_mul b_mem (v_mem hD))
  convert h using 1
  ext i
  simp [s,i.x_ne]

theorem ev_mem (hD : 0 < D) (A : PairPol) :
    (fun i : Sample G D => ev i.s i.v A) ∈ ring G D := bounded_ev (v_mem hD) A

theorem test_eq (i : Sample G D) (k : ℕ) (l : Coeff) :
    ev i.s i.v (test k l) = i.v * part k i.y - (l:ℂ)*part k i.x := by
  have he : i.s*i.v = i.y⁻¹ := by unfold s v;field_simp [i.x_ne,i.y_ne]
  rw [test_eval,he,s,trunc_eval k (inv_ne_zero i.x_ne),trunc_eval k (inv_ne_zero i.y_ne),inv_inv,inv_inv]

end Sample
end
end ZilberPink.Legendre.CM.DiscPart.Plane

/-!
# The exceptional factors at a pole

A zero multiplier difference cannot be used to clear denominators.
At such points the algebraic certificate for the fixed ratio gives
a bound after multiplying by the twelfth power of the divisor.
-/

namespace ZilberPink.Legendre.CM.DiscPart.Plane.Sample

open Polynomial Node.HeckeTarget
noncomputable section

variable {G : PairPol} {D : ℕ} (hD : 0 < D)

private def flag (l : Coeff) (i : Sample G D) :=
  if i.u-i.b*(l:ℂ) = 0 then (1:ℂ) else 0

private theorem flag_mem (l : Coeff) : flag l ∈ ring G D := bounded_of_mem (fun i => by
  unfold flag
  split_ifs <;> simp)

include hD in
private theorem matched (l : Coeff) (h : l ≠ 0 → Nonempty (Branch G l)) :
    (fun i : Sample G D => i.x * flag l i * i.b) ∈ ring G D := by
  by_cases hl : l = 0
  · apply bounded_of_mem
    intro i
    simp [flag,hl,i.une]
  obtain ⟨M⟩ := h hl
  obtain ⟨k,j,p,A,B,hj,hp,he⟩ := M.certificate
  apply bounded_cancel p hp
  have ht := bounded_mul (flag_mem (G:=G) (D:=D) l) (bounded_mul (bounded_pow s_mem (k-j))
    (bounded_sub (bounded_mul (control hD k) (ev_mem hD A)) (bounded_mul b_mem (ev_mem hD B))))
  convert ht using 1
  funext i
  dsimp only
  unfold flag
  split_ifs with h
  swap
  · simp
  simp only [one_mul,mul_one]
  have hv := congrArg (ev i.s i.v) he
  have he' : ev i.s i.v G = 0 := i.relation
  rw [map_sub,ev_C,map_mul,map_pow,aeval_X,he',map_add,map_mul,map_mul,map_pow,ev_C,aeval_X,i.test_eq] at hv
  have ha : i.s^(k-j)*i.x^(k+1)*i.s^j = i.x := by
    rw [mul_right_comm,←pow_add,Nat.sub_add_cancel hj,s,inv_pow,pow_succ,←mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ i.x_ne),one_mul]
  have hb : i.x^(k+1)*i.s^(k+1) = 1 := by rw [s,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ i.x_ne)]
  rw [sub_eq_zero.mp h]
  change i.x*i.b*aeval i.s p = _
  linear_combination -i.s^(k-j)*i.x^(k+1)*i.b*hv - i.b*aeval i.s p*ha - i.s^(k-j)*i.b*ev i.s i.v B*hb

theorem clear_eq (l : Coeff) (i : Sample G D) :
    clear i.e l i.u = i.u - i.b*(l:ℂ) + flag l i*i.b := by
  unfold clear flag b
  split_ifs with h <;> simp [h]

include hD in
theorem clear_mem (l : Coeff) : (fun i : Sample G D => clear i.e l i.u) ∈ ring G D := by
  simp only [clear_eq]
  exact bounded_add (bounded_sub (u_mem hD) (bounded_mul b_mem (bounded_const l)))
    (bounded_mul (flag_mem l) b_mem)

include hD in
theorem clear_gap (l : Coeff) (h : l ≠ 0 → Nonempty (Branch G l)) :
    (fun i : Sample G D => i.x * (clear i.e l i.u - i.b*(i.v-(l:ℂ)))) ∈ ring G D := by
  convert bounded_add (gap (G:=G) hD) (matched hD l h) using 1
  funext i
  rw [clear_eq]
  ring

include hD in
theorem scaled_initial : (fun i : Sample G D => i.x * aeval i.v (initial G)) ∈ ring G D := by
  obtain ⟨H,hH⟩ := initial_difference G
  convert (ring G D).neg_mem (ev_mem hD H) using 1
  funext i
  have h := congrArg (ev i.s i.v) hH
  rw [show ev i.s i.v G = 0 from i.relation,map_add,ev_const,map_mul,ev_C,aeval_X] at h
  have hh : i.x*i.s = 1 := mul_inv_cancel₀ i.x_ne
  change _ = -ev i.s i.v H
  linear_combination -i.x*h - ev i.s i.v H * hh

end
end ZilberPink.Legendre.CM.DiscPart.Plane.Sample

/-!
# Product over the limiting ratios

Keep the multiplicities of the roots of the initial polynomial.
The finite-place comparison with the product of multiplier
differences does not require distinct or simple roots.
-/

namespace ZilberPink.Legendre.CM.DiscPart.Plane

open Polynomial Node.HeckeTarget
noncomputable section

def factors (S : Multiset Coeff) (e : ℕ) (u : ℂ) :=
  (S.map (fun l : Coeff => clear e l u)).prod

private def model (S : Multiset Coeff) (b v : ℂ) :=
  b^S.card * (S.map (fun l : Coeff => v-(l:ℂ))).prod

@[simp] theorem factors_nil (e : ℕ) (u : ℂ) : factors 0 e u = 1 := by simp [factors]
@[simp] theorem factors_cons (l : Coeff) (S : Multiset Coeff) (e : ℕ) (u : ℂ) :
    factors (l ::ₘ S) e u = clear e l u * factors S e u := by simp [factors]

private theorem model_cons (l : Coeff) (S : Multiset Coeff) (b v : ℂ) :
    model (l ::ₘ S) b v = b*(v-(l:ℂ)) * model S b v := by
  simp only [model,Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,pow_succ]
  ring

private theorem model_eval (R : Pol) (hR : R ≠ 0) (b v : ℂ) :
    model R.roots b v = b^R.roots.card * (R.leadingCoeff:ℂ)⁻¹ * aeval v R := by
  have : IsAlgClosure ℚ Coeff := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed Coeff := IsAlgClosure.isAlgClosed ℚ
  have h := congrArg (aeval v) (IsAlgClosed.splits R).eq_prod_roots
  rw [map_mul,aeval_C,map_multiset_prod,Multiset.map_map] at h
  simp only [Function.comp_def,map_sub,aeval_X,aeval_C] at h
  have hv : (R.leadingCoeff:ℂ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hR
  change aeval v R = (R.leadingCoeff:ℂ) * _ at h
  rw [h,model,mul_assoc,←mul_assoc (R.leadingCoeff:ℂ)⁻¹,inv_mul_cancel₀ hv,one_mul]
  rfl

namespace Sample

variable {G : PairPol} {D : ℕ} (hD : 0 < D) (h : ∀ l ≠ 0, Nonempty (Branch G l))

include hD in
private theorem model_mem (S : Multiset Coeff) :
    (fun i : Sample G D => model S i.b i.v) ∈ ring G D := by
  induction S using Multiset.induction_on with
  | empty => simp [model];exact (ring G D).one_mem
  | cons l S ih =>
    simp only [model_cons]
    exact bounded_mul (bounded_mul b_mem (bounded_sub (v_mem hD) (bounded_const l))) ih

include hD h in
private theorem factors_gap (S : Multiset Coeff) :
    (fun i : Sample G D => i.x*(factors S i.e i.u - model S i.b i.v)) ∈ ring G D := by
  induction S using Multiset.induction_on with
  | empty => simp [model];exact (ring G D).zero_mem
  | cons l S ih =>
    have ht := bounded_add (bounded_mul (clear_gap hD l (h l)) (model_mem hD S))
      (bounded_mul (clear_mem hD l) ih)
    convert ht using 1
    funext i
    rw [factors_cons,model_cons]
    ring

include hD h in
theorem factors_scaled (hG : initial G ≠ 0) :
    (fun i : Sample G D => i.x * factors (initial G).roots i.e i.u) ∈ ring G D := by
  let R := initial G
  have ht := bounded_mul (bounded_mul (bounded_pow (b_mem (G:=G) (D:=D)) R.roots.card)
    (bounded_const R.leadingCoeff⁻¹)) (scaled_initial hD)
  have hu := bounded_add (factors_gap hD h R.roots) ht
  convert hu using 1
  funext i
  rw [model_eval R hG]
  change i.x*factors R.roots i.e i.u = _ + i.b^R.roots.card*(R.leadingCoeff:ℂ)⁻¹*(i.x*aeval i.v R)
  ring

end Sample
end
end ZilberPink.Legendre.CM.DiscPart.Plane

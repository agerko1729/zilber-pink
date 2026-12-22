import ZilberPink.FiniteDiscriminant.Interpolation
import ZilberPink.EllipticPeriods.Arithmetic

namespace ZilberPink.Schneider.ExpPeriod
open RatioLog
noncomputable section

/-- The exponents record the weights of the two Weierstrass coordinates.
No nonvanishing assumptions are needed for the scaling identity. -/
theorem flow_scale (u M N a h d b z x y : ℂ) (r i j k : ℕ) :
    flow (u*a) (u^2*M^4*h) (M*N*d) (N*b) (u*z) (u*M^2*x) (u*M^3*y) r i j k =
      (u*M*N)^r*u^i*(u*M^2)^j*(u*M^3)^k * flow a h d b z x y r i j k := by
  induction r generalizing j k with
  | zero => simp only [flow,pow_zero,mul_pow];ring
  | succ r ih =>
    simp only [flow,increment,ih]
    cases j <;> cases k <;>
      simp only [Nat.add_sub_cancel,Nat.cast_zero,zero_mul,pow_add,pow_one,pow_zero] <;> ring

theorem datum_scale (u M N a h d b z x y : ℂ) (r : ℕ) {L : ℕ} (i : Grid L) :
    datum (u*a) (u^2*M^4*h) (M*N*d) (N*b) (u*z) (u*M^2*x) (u*M^3*y) r i =
      (u*M*N)^r*u^(2*L)*M^(2*i.2.val) * datum a h d b z x y r i := by
  have h : i.1.val+i.2.val ≤ 2*L := by have := i.1.isLt; have := i.2.isLt; omega
  have he : u^(2*L) = u^(2*L-(i.1.val+i.2.val))*(u^i.1.val*u^i.2.val) := by
    rw [←pow_add,←pow_add,Nat.sub_add_cancel h]
  rw [datum,datum,flow_scale,he,pow_mul]
  simp only [pow_zero,mul_pow]
  ring

end
end ZilberPink.Schneider.ExpPeriod

namespace ZilberPink.Schneider.Tate.Disk

open ExpPeriod RatioLog
noncomputable section

/-- Integral values agreeing to the indicated precision. -/
private structure Agree (D : Disk) (p : ℤ) (x y : ℂ) : Prop where
  left : x ∈ D.V
  right : y ∈ D.V
  diff : D.At p (x-y)

namespace Agree
variable {D : Disk} {p : ℤ} {x y u v : ℂ}

private theorem same (hx : x ∈ D.V) : Agree D p x x :=
  ⟨hx,hx,by rw [sub_self];exact D.at_zero p⟩

private theorem nat (n : ℕ) : Agree D p n n := same (by simp)

private theorem add (h : Agree D p x y) (g : Agree D p u v) : Agree D p (x+u) (y+v) := by
  refine ⟨D.V.toSubring.add_mem h.left g.left,D.V.toSubring.add_mem h.right g.right,?_⟩
  rw [show x+u-(y+v)=(x-y)+(u-v) by ring]
  exact h.diff.add g.diff

private theorem mul (h : Agree D p x y) (g : Agree D p u v) : Agree D p (x*u) (y*v) := by
  refine ⟨D.V.toSubring.mul_mem h.left g.left,D.V.toSubring.mul_mem h.right g.right,?_⟩
  rw [show x*u-y*v=u*(x-y)+y*(u-v) by ring]
  exact (h.diff.scale g.left).add (g.diff.scale h.right)

private theorem pow (h : Agree D p x y) (n : ℕ) : Agree D p (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact same D.V.one_mem
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

private theorem flow_agree {a a' h h' d d' b b' z z' x x' y y' : ℂ}
    (ha : Agree D p a a') (hh : Agree D p h h') (hd : Agree D p d d')
    (hb : Agree D p b b') (hz : Agree D p z z') (hx : Agree D p x x') (hy : Agree D p y y')
    (r i j k : ℕ) :
    Agree D p (ExpPeriod.flow a h d b z x y r i j k) (ExpPeriod.flow a' h' d' b' z' x' y' r i j k) := by
  have hs : Agree D p 6 6 := by simpa using nat (D:=D) (p:=p) 6
  induction r generalizing j k with
  | zero => exact (hz.pow i).mul ((hx.pow j).mul (hy.pow k))
  | succ r ih =>
    have ht := ((ha.mul hd).mul (nat i)).mul (ih j k)
    have hu := ((nat j).mul ha).mul (ih (j-1) (k+1))
    have hv := (nat k).mul ((hs.mul (ih (j+2) (k-1))).add (hh.mul (ih j (k-1))))
    exact ht.add (hb.mul (hu.add hv))

end Agree

theorem datum_compare {D : Disk} {p : ℤ} {a d b h x δ h₀ x₀ : ℂ}
    (ha : a ∈ D.V) (hd : d ∈ D.V) (hb : b ∈ D.V) (hh : h ∈ D.V) (hx : x ∈ D.V)
    (hδ : δ ∈ D.V) (hh₀ : h₀ ∈ D.V) (hx₀ : x₀ ∈ D.V)
    (eH : D.At p (a^2*d^4*h₀ - δ^2*b^4*h))
    (eX : D.At p (a*d^2*x₀ - δ*b^2*x)) (r : ℕ) {L : ℕ} (i : Grid L) :
    D.At p ((a*d*b)^r * a^(2*L) * b^(2*(L-i.2.val)) * d^(2*i.2.val) *
        ExpPeriod.datum δ h₀ 1 1 δ x₀ 0 r i -
      (δ*b)^r * δ^(2*L) * b^(2*L) * ExpPeriod.datum a h d b a x 0 r i) := by
  let V := D.V.toSubring
  have hA : Agree D p (a*δ) (a*δ) := Agree.same (V.mul_mem ha hδ)
  have hD : Agree D p (d*b) (d*b) := Agree.same (V.mul_mem hd hb)
  have hH : Agree D p (a^2*d^4*h₀) (δ^2*b^4*h) :=
    ⟨V.mul_mem (V.mul_mem (V.pow_mem ha _) (V.pow_mem hd _)) hh₀,
      V.mul_mem (V.mul_mem (V.pow_mem hδ _) (V.pow_mem hb _)) hh,eH⟩
  have hX : Agree D p (a*d^2*x₀) (δ*b^2*x) :=
    ⟨V.mul_mem (V.mul_mem ha (V.pow_mem hd _)) hx₀,
      V.mul_mem (V.mul_mem hδ (V.pow_mem hb _)) hx,eX⟩
  have hF := Agree.flow_agree hA hH hD (Agree.same hb) hA hX (Agree.same D.V.zero_mem)
    r i.1.val i.2.val 0
  have hG : D.At p (ExpPeriod.datum (a*δ) (a^2*d^4*h₀) (d*b) b (a*δ) (a*d^2*x₀) 0 r i -
      ExpPeriod.datum (a*δ) (δ^2*b^4*h) (d*b) b (a*δ) (δ*b^2*x) 0 r i) :=
    ((hA.pow _).mul hF).diff
  have h₁ := datum_scale a d b δ h₀ 1 1 δ x₀ 0 r i
  have h₂ := datum_scale δ b 1 a h d b a x 0 r i
  simp only [mul_one,one_mul,mul_zero,mul_comm δ a,mul_comm b d] at h₁ h₂
  rw [h₁,h₂] at hG
  have he : b^(2*L) = b^(2*(L-i.2.val))*b^(2*i.2.val) := by
    rw [←pow_add,←mul_add,Nat.sub_add_cancel i.2.isLt.le]
  rw [he]
  convert hG.scale (V.pow_mem hb (2*(L-i.2.val))) using 1
  ring

end
end ZilberPink.Schneider.Tate.Disk

namespace ZilberPink.Schneider.Tate.Packet
open RatioLog
noncomputable section

variable {D : Disk} {p l L : ℕ} {ν x h : ℂ} (P : Packet D p l ν x h)

theorem term_band (s : ℕ) (i : Grid L) :
    Band D s (8*(L:ℤ)*(s+1)^2) (termFn P.N P.B i) := by
  have hf : Band D s s Complex.exp := by
    rw [show Complex.exp = tone 1 1 by funext z;simp [tone]]
    exact .term 1 (by simpa using D.at_of_mem D.V.one_mem)
  have hf' := ((hf.pow i.1.val).mul ((P.numer s).pow i.2.val)).mul ((P.denom s).pow (L-i.2.val))
  refine hf'.mono ?_
  have h₁ : (i.1.val:ℤ) ≤ L := by exact_mod_cast i.1.isLt.le
  have h₂ : (s:ℤ) ≤ 6*(s+1)^2 := by nlinarith only [Int.natCast_nonneg s, sq_nonneg (s:ℤ)]
  have ht := mul_le_mul h₂ h₁ (Int.natCast_nonneg i.1.val) (by positivity)
  rw [Nat.cast_sub i.2.isLt.le]
  linarith only [ht]

def weight (a b : ℂ) (c : Grid L → ℤ) (i : Grid L) :=
  (c i:ℂ)*b^(2*(L-i.2.val))*a^(2*i.2.val)

theorem weight_mem {a b : ℂ} (ha : a ∈ D.V) (hb : b ∈ D.V) (c : Grid L → ℤ) (i : Grid L) :
    weight a b c i ∈ D.V :=
  D.V.toSubring.mul_mem
    (D.V.toSubring.mul_mem (intCast_mem D.V.toSubring _) (D.V.toSubring.pow_mem hb _))
    (D.V.toSubring.pow_mem ha _)

def aux (w : Grid L → ℂ) (z : ℂ) := ∑ i, w i * termFn P.N P.B i z

theorem aux_band (s : ℕ) {w : Grid L → ℂ} (hw : ∀ i, w i ∈ D.V) :
    Band D s (8*(L:ℤ)*(s+1)^2) (P.aux w) :=
  Band.sum fun i _ => (P.term_band s i).scale (hw i)

def coeff (L r v : ℕ) :=
  (r.choose v:ℂ)*iteratedDeriv (r-v) (fun t => P.B t ^ L) 0 * P.B 0^(r-v)

theorem bottom_mem : P.B 0 ∈ D.V := by simpa [Disk.At] using P.denom_int.jet 0

theorem numerator_mem : P.N 0 ∈ D.V := by simpa [Disk.At] using P.numer_int.jet 0

theorem coeff_mem (L r v : ℕ) : P.coeff L r v ∈ D.V := by
  have hj : iteratedDeriv (r-v) (P.B ^ L) 0 ∈ D.V := by
    simpa [Disk.At] using (P.denom_int.pow L).jet (r-v)
  exact D.V.toSubring.mul_mem (D.V.toSubring.mul_mem (natCast_mem D.V.toSubring _) hj)
    (D.V.toSubring.pow_mem P.bottom_mem _)

def layer (w : Grid L → ℂ) (r : ℕ) :=
  ∑ i, w i * ExpPeriod.datum (P.B 0) P.A 1 1 (P.B 0) (P.N 0) 0 r i

theorem expand {w : Grid L → ℂ} (hw : ∀ i, w i ∈ D.V) (r : ℕ) :
    D.At p (P.B 0^(r+2*L) * iteratedDeriv r (P.aux w) 0 -
      ∑ v ∈ Finset.range (r+1), P.coeff L r v * P.layer w v) := by
  have hc : (∑ v ∈ Finset.range (r+1), P.coeff L r v * P.layer w v) =
      ∑ i, w i * convolution P.N P.B P.A i r := by
    simp only [layer,coeff,convolution,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  unfold aux
  rw [hc,iteratedDeriv_fun_sum (fun i _ => (((P.term_band 0 i).scale (hw i)).analytic 0).contDiffAt),
    Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Disk.At.sum fun i _ => ?_
  rw [iteratedDeriv_const_mul_field,mul_left_comm,←mul_sub]
  exact (P.jets i r).scale (hw i)

end
end ZilberPink.Schneider.Tate.Packet

/-!
# Transferring annular interpolation to integral jets

Two sets of jets agree after multiplication by scalars. To
cancel those scalars we explicitly budget the precision lost
on their inverses. The expansion by powers of the denominator
is triangular, with diagonal (B 0)^L.
-/

namespace ZilberPink.Schneider.Tate
open RatioLog
noncomputable section

variable {D : Disk}

/-- An integral nonzero scalar whose inverse costs at most n units of precision. -/
structure Cost (D : Disk) (n : ℤ) (a : ℂ) : Prop where
  mem : a ∈ D.V
  ne : a ≠ 0
  inv : D.At (-n) a⁻¹

namespace Cost
variable {m n : ℤ} {a b : ℂ}

theorem mono (ha : Cost D m a) (hm : m ≤ n) : Cost D n a :=
  ⟨ha.mem,ha.ne,ha.inv.mono (neg_le_neg hm)⟩

theorem mul (ha : Cost D m a) (hb : Cost D n b) : Cost D (m+n) (a*b) := by
  refine ⟨D.V.toSubring.mul_mem ha.mem hb.mem,mul_ne_zero ha.ne hb.ne,?_⟩
  rw [mul_inv,neg_add]
  exact ha.inv.mul hb.inv

theorem pow (ha : Cost D m a) (n : ℕ) : Cost D (m*n) (a^n) := by
  refine ⟨D.V.toSubring.pow_mem ha.mem n,pow_ne_zero n ha.ne,?_⟩
  rw [←inv_pow,←neg_mul]
  exact ha.inv.pow n

theorem cancel (ha : Cost D m a) (he : D.At (n+m) (a*b)) : D.At n b := by
  have h := ha.inv.mul he
  rwa [inv_mul_cancel_left₀ ha.ne,show -m+(n+m)=n by omega] at h

end Cost

namespace Packet
variable {p l L r k s : ℕ} {ν x h : ℂ} (P : Packet D p l ν x h)

theorem transfer {w : Grid L → ℂ} {α β t : ℕ → ℂ} {M : ℤ}
    (hM : (l:ℤ)*(L+r+1) ≤ M) (hw : ∀ i, w i ∈ D.V)
    (ha : ∀ v ≤ r, Cost D (10*M) (α v)) (hb : Cost D (10*M) (β r))
    (he : ∀ v ≤ r, D.At p (α v * P.layer w v - β v * t v))
    (hz : ∀ v < r, t v = 0)
    (hc : 2*(8*(L:ℤ)*(s+1)^2 + k + 100*M) ≤ (s:ℤ)*r)
    (hc' : k+200*M ≤ (p:ℤ)) :
    D.At k (t r) := by
  have h₀ : 0 ≤ M := (show 0 ≤ (l:ℤ)*(L+r+1) by positivity).trans hM
  have hB : Cost D l (P.B 0) := ⟨P.bottom_mem,P.ne,P.inv⟩
  have hB' (v : ℕ) (hv : v ≤ r+2*L) : Cost D (10*M) (P.B 0^v) := by
    refine (hB.pow v).mono ?_
    have hl : (v:ℤ) ≤ 2*(L+r+1) := by omega
    linarith only [hM,h₀,mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg l)]
  have hlow (v : ℕ) (hv : v < r) : D.At (k+110*M) (P.layer w v) := by
    apply (ha v hv.le).cancel
    have hh := he v hv.le
    rw [hz v hv,mul_zero,sub_zero] at hh
    exact hh.mono (by omega)
  have hsum (n v : ℕ) (hv : v ≤ r) :
      D.At (k+110*M) (∑ i ∈ Finset.range v, P.coeff L n i * P.layer w i) :=
    Disk.At.sum fun i hi => (hlow i ((Finset.mem_range.mp hi).trans_le hv)).scale (P.coeff_mem ..)
  have hjet (v : ℕ) (hv : v < r) : D.At (k+100*M) (iteratedDeriv v (P.aux w) 0) := by
    apply (hB' (v+2*L) (by omega)).cancel
    have hx := ((P.expand hw v).mono (show (k:ℤ)+110*M ≤ p by omega)).add
      (hsum v (v+1) (by omega))
    rw [sub_add_cancel] at hx
    exact hx.mono (by omega)
  have hj := (P.aux_band s hw).interpolate (by linarith only [hc]) hjet
  have hfull := (hj.scale (hB.pow (r+2*L)).mem).sub
    ((P.expand hw r).mono (show (k:ℤ)+100*M ≤ p by omega))
  rw [sub_sub_cancel,Finset.sum_range_succ] at hfull
  have ht := hfull.sub ((hsum r r le_rfl).mono (by omega))
  have hd : P.coeff L r r = P.B 0^L := by simp [coeff]
  rw [add_sub_cancel_left,hd] at ht
  have hr : D.At (k+10*M) (P.layer w r) := (hB' L (by omega)).cancel (ht.mono (by omega))
  apply hb.cancel
  have h := (hr.scale (ha r le_rfl).mem).sub ((he r le_rfl).mono (by omega))
  rwa [sub_sub_cancel] at h

end Packet
end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate.Packet
open ExpPeriod RatioLog
noncomputable section

variable {D : Disk} {p l L : ℕ} {ν x h : ℂ} (P : Packet D p l ν x h)

private def alpha (a d b : ℂ) (L r : ℕ) := (a*d*b)^r * a^(2*L)
private def beta (δ b : ℂ) (L r : ℕ) := (δ*b)^r * δ^(2*L) * b^(2*L)

private theorem compare_layer {a d b H X : ℂ} (ha : a ∈ D.V) (hd : d ∈ D.V) (hb : b ∈ D.V)
    (hh : H ∈ D.V) (hx : X ∈ D.V) (eb : b=d*ν) (eh : H=a^2*h) (ex : X=a*x)
    (c : Grid L → ℤ) (r : ℕ) :
    D.At p (alpha a d b L r * P.layer (weight d b c) r -
      beta (P.B 0) b L r * ExpPeriod.row a H d b a X 0 c r) := by
  let V := D.V.toSubring
  have h₁ : D.At p (a^2*d^4*P.A - (P.B 0)^2*b^4*H) := by
    rw [eb,eh]
    convert P.h_close.scale (V.mul_mem (V.pow_mem ha 2) (V.pow_mem hd 4)) using 1
    ring
  have h₂ : D.At p (a*d^2*P.N 0 - P.B 0*b^2*X) := by
    rw [eb,ex]
    convert P.x_close.scale (V.mul_mem ha (V.pow_mem hd 2)) using 1
    ring
  unfold layer ExpPeriod.row
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Disk.At.sum fun i _ => ?_
  have he := Disk.datum_compare ha hd hb hh hx P.bottom_mem P.intA P.numerator_mem h₁ h₂ r i
  unfold alpha beta weight
  convert he.scale (intCast_mem V (c i)) using 1
  ring

theorem test {K : Type} [Field K] {m r s k : ℕ}
    {F : Seed K m} {σ : K →+* ℂ} {U : Germ}
    (P : Packet D p l ν (U.x 0) U.h) (hy : U.y 0 = 0) (hF : Matches F σ U ν)
    (ha : D.At (-(l:ℤ)) (F.a:ℂ)⁻¹) (hd : D.At (-(l:ℤ)) (F.d:ℂ)⁻¹)
    (c : Grid L → ℤ) (hz : ∀ j < r, ExpPeriod.test F c j = 0)
    (hc : 2 * (8*L*(s+1)^2 + k + 100*(L+r+1)*l) ≤ s*r)
    (hc' : k + 200*(L+r+1)*l ≤ p) :
    D.At k (σ (ExpPeriod.test F c r)) := by
  let a := (F.a:ℂ)
  let d := (F.d:ℂ)
  let b := σ F.b
  let δ := P.B 0
  let M := (l:ℤ)*((L:ℤ)+r+1)
  have hs {z : K} (h : Sized z m) : σ z ∈ D.V := by
    have : IsIntegrallyClosedIn D.V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn D.V ℂ)
    exact Legendre.ModularValuation.mem_of_integral D.V.toSubring (h.integral.map σ.toIntAlgHom)
  have hA : Cost D l a := ⟨natCast_mem D.V.toSubring _,Nat.cast_ne_zero.mpr F.a_pos.ne',ha⟩
  have hD : Cost D l d := ⟨natCast_mem D.V.toSubring _,Nat.cast_ne_zero.mpr F.d_pos.ne',hd⟩
  have hE : Cost D l δ := ⟨P.bottom_mem,P.ne,P.inv⟩
  have eb : b = d*ν := hF.2.2.2
  have hB : Cost D (2*l) b := by
    refine ⟨hs F.hb,eb.symm ▸ mul_ne_zero hD.ne P.nonzero,?_⟩
    rw [eb,mul_inv]
    exact (hD.inv.mul P.freq).mono (by omega)
  have hα (j : ℕ) (hj : j ≤ r) : Cost D (10*M) (alpha a d b L j) := by
    refine ((((hA.mul hD).mul hB).pow j).mul (hA.pow (2*L))).mono ?_
    have hv : (4:ℤ)*j+2*L ≤ 10*(L+r+1) := by omega
    unfold M
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg l)]
  have hβ : Cost D (10*M) (beta δ b L r) := by
    refine ((((hE.mul hB).pow r).mul (hE.pow (2*L))).mul (hB.pow (2*L))).mono ?_
    have hv : (3:ℤ)*r+6*L ≤ 10*(L+r+1) := by omega
    unfold M
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg l)]
  refine P.transfer (s:=s) (t:=fun j => σ (ExpPeriod.test F c j)) (M:=M) le_rfl
    (weight_mem hD.mem hB.mem c) hα hβ ?_ (fun j hj => by simp only [hz j hj,map_zero]) ?_ ?_
  · intro j _
    have he : σ F.y = 0 := by rw [hF.2.1,hy,mul_zero]
    simp only [ExpPeriod.test,ExpPeriod.map_row,map_natCast,he]
    exact P.compare_layer hA.mem hD.mem hB.mem (hs F.hh) (hs F.hx) eb hF.2.2.1 hF.1 c j
  · have hu : 2*(8*(L:ℤ)*(s+1)^2 + k + 100*(L+r+1)*l) ≤ (s:ℤ)*r := by exact_mod_cast hc
    unfold M
    linarith only [hu]
  have hu : (k:ℤ)+200*(L+r+1)*l ≤ p := by exact_mod_cast hc'
  unfold M
  linarith only [hu]

end
end ZilberPink.Schneider.Tate.Packet

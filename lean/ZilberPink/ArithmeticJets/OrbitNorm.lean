import ZilberPink.ArithmeticJets.Gauss
import Mathlib.RingTheory.Polynomial.Vieta
import ZilberPink.ArithmeticJets.TraceDual

/-!
# Series over the sheets of a finite group cover

Only the invariant series need a bound at the initial radius.
-/

namespace ZilberPink.UniversalNorm

noncomputable section

structure Data (K G : Type) [Field K] [Group G] (v : AbsoluteValue K ℝ) (a : ℝ) where
  ring : Subring (G → PowerSeries K)
  translated : ∀ f ∈ ring, ∀ g : G, (fun t => f (g*t)) ∈ ring
  bounded : ∀ f ∈ ring, (∀ g, f g = f 1) → PowerSeries.HasGaussNorm v a (f 1)
  nonarch : IsNonarchimedean v
  pos : 0 < a

namespace Data

variable {K G : Type} [Field K] [Group G] {v : AbsoluteValue K ℝ} {a : ℝ}
  (D : Data K G v a)

def ev (g : G) : D.ring →+* PowerSeries K :=
  (Pi.evalRingHom _ g).comp D.ring.subtype

def act (g : G) : D.ring →+* D.ring where
  toFun f := ⟨fun t => f.val (g*t),D.translated f.val f.property g⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def Fixed (f : D.ring) : Prop := ∀ g, D.ev g f = D.ev 1 f

def norm (f : D.ring) : ℝ := PowerSeries.gaussNorm v a (D.ev 1 f)

def trace [Fintype G] (f : D.ring) : D.ring := ∑ g, D.act g f

end Data
end
end ZilberPink.UniversalNorm

namespace ZilberPink.UniversalNorm.Data

noncomputable section
variable {K G : Type} [Field K] [Group G] {v : AbsoluteValue K ℝ} {a : ℝ}
  (D : Data K G v a) {f g : D.ring}

@[simp] theorem ev_act (i j : G) (x : D.ring) : D.ev i (D.act j x) = D.ev (j*i) x := rfl
theorem eq_of_ev (h : ∀ i, D.ev i f = D.ev i g) : f = g := Subtype.ext (funext h)

@[simp] theorem act_one (x : D.ring) : D.act 1 x = x :=
  D.eq_of_ev fun i => by rw [ev_act,one_mul]

theorem act_fixed (hf : D.Fixed f) (i : G) : D.act i f = f :=
  D.eq_of_ev fun j => (hf (i*j)).trans (hf j).symm

theorem fixed_zero : D.Fixed 0 := fun _ => by rw [map_zero,map_zero]
theorem fixed_one : D.Fixed 1 := fun _ => by rw [map_one,map_one]
theorem fixed_nat (n : ℕ) : D.Fixed n := fun _ => by rw [map_natCast,map_natCast]
theorem fixed_neg (hf : D.Fixed f) : D.Fixed (-f) :=
  fun i => by rw [map_neg,map_neg,hf i]
theorem fixed_add (hf : D.Fixed f) (hg : D.Fixed g) : D.Fixed (f+g) :=
  fun i => by rw [map_add,map_add,hf i,hg i]
theorem fixed_mul (hf : D.Fixed f) (hg : D.Fixed g) : D.Fixed (f*g) :=
  fun i => by rw [map_mul,map_mul,hf i,hg i]
theorem fixed_pow (hf : D.Fixed f) (n : ℕ) : D.Fixed (f^n) :=
  fun i => by rw [map_pow,map_pow,hf i]

theorem fixed_sum {I : Type} (s : Finset I) (u : I → D.ring)
    (hu : ∀ i ∈ s, D.Fixed (u i)) : D.Fixed (∑ i ∈ s,u i) := fun j => by
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => hu i hi j

theorem hasNorm (hf : D.Fixed f) : PowerSeries.HasGaussNorm v a (D.ev 1 f) :=
  D.bounded f.val f.property hf

theorem norm_nonneg (x : D.ring) : 0 ≤ D.norm x := Jets.norm_nonneg ..

theorem norm_pos (hf : D.Fixed f) (h : f ≠ 0) : 0 < D.norm f := by
  apply Jets.norm_pos D.pos (D.hasNorm hf)
  intro h0
  exact h (D.eq_of_ev fun i => by rw [hf i,h0,map_zero])

theorem norm_const {c : K} (hf : D.ev 1 f = PowerSeries.C c) : D.norm f = v c := by
  rw [norm,hf]
  refine le_antisymm ?_ ?_
  · apply Jets.norm_le
    rintro (_|n) <;> simp [Jets.weight]
  · simpa [Jets.weight] using Jets.weight_le (Jets.bounded_const (v := v) (a := a) c) 0

@[simp] theorem norm_zero : D.norm 0 = 0 := by
  rw [D.norm_const (c := 0) (by simp),map_zero]
@[simp] theorem norm_one : D.norm 1 = 1 := by
  rw [D.norm_const (c := 1) (by simp),map_one]
theorem norm_nat (n : ℕ) : D.norm n = v (n:K) := D.norm_const (by simp)

theorem norm_mul (hf : D.Fixed f) (hg : D.Fixed g) :
    D.norm (f*g) = D.norm f * D.norm g := by
  unfold norm
  rw [map_mul,Jets.norm_mul D.nonarch D.pos (D.hasNorm hf) (D.hasNorm hg)]

theorem norm_pow (hf : D.Fixed f) (n : ℕ) : D.norm (f^n) = D.norm f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,D.norm_mul (D.fixed_pow hf _) hf,ih,pow_succ]

@[simp] theorem norm_neg (x : D.ring) : D.norm (-x) = D.norm x := by
  simp [norm,PowerSeries.gaussNorm_eq]

theorem norm_add (hf : D.Fixed f) (hg : D.Fixed g) :
    D.norm (f+g) ≤ max (D.norm f) (D.norm g) := by
  apply Jets.norm_le
  intro n
  rw [Jets.weight,map_add,map_add]
  rcases le_max_iff.mp (D.nonarch (PowerSeries.coeff n (D.ev 1 f))
    (PowerSeries.coeff n (D.ev 1 g))) with h|h
  · exact (mul_le_mul_of_nonneg_right h (pow_nonneg D.pos.le _)).trans
      ((Jets.weight_le (D.hasNorm hf) n).trans (le_max_left ..))
  · exact (mul_le_mul_of_nonneg_right h (pow_nonneg D.pos.le _)).trans
      ((Jets.weight_le (D.hasNorm hg) n).trans (le_max_right ..))

variable [Fintype G]

theorem ev_trace (x : D.ring) (i : G) : D.ev i (D.trace x) = ∑ j,D.ev j x := by
  rw [trace,map_sum]
  simp only [ev_act]
  exact Equiv.sum_comp (Equiv.mulRight i) (fun j => D.ev j x)

theorem fixed_trace (x : D.ring) : D.Fixed (D.trace x) :=
  fun i => by rw [ev_trace,ev_trace]

@[simp] theorem trace_zero : D.trace 0 = 0 := by simp [trace]
@[simp] theorem trace_one : D.trace 1 = (Fintype.card G : D.ring) := by simp [trace]
theorem trace_add (x y : D.ring) : D.trace (x+y) = D.trace x + D.trace y := by
  simp only [trace,map_add,Finset.sum_add_distrib]
theorem trace_mul (hf : D.Fixed f) (x : D.ring) : D.trace (f*x) = f * D.trace x := by
  simp only [trace,map_mul,D.act_fixed hf,Finset.mul_sum]

end
end ZilberPink.UniversalNorm.Data

namespace ZilberPink.UniversalNorm.Data

noncomputable section
variable {K G : Type} [Field K] [Group G] {v : AbsoluteValue K ℝ} {a : ℝ}
  (D : Data K G v a) {f g : D.ring}

/-- A finite spanning list with a positive weight for each entry. It need
only span a module containing 1 over the fixed ring. -/
structure SheetList where
  I : Type
  fin : Fintype I
  term : I → D.ring
  wt : I → ℝ
  pos : ∀ i, 0 < wt i
  unit : ∃ i, term i = 1

variable {D} {r s : ℝ}

namespace SheetList

def acted (e : SheetList D) (t : G) : SheetList D where
  I := e.I
  fin := e.fin
  term i := D.act t (e.term i)
  wt := e.wt
  pos := e.pos
  unit := by obtain ⟨i,h⟩ := e.unit; exact ⟨i,by rw [h,map_one]⟩

def tensor (e b : SheetList D) : SheetList D where
  I := e.I × b.I
  fin := by letI := e.fin; letI := b.fin; infer_instance
  term i := e.term i.1 * b.term i.2
  wt i := e.wt i.1 * b.wt i.2
  pos i := mul_pos (e.pos _) (b.pos _)
  unit := by
    obtain ⟨i,hi⟩ := e.unit
    obtain ⟨j,hj⟩ := b.unit
    exact ⟨(i,j),by rw [hi,hj,one_mul]⟩

/-- Sums represented with a common bound on the weighted terms. -/
inductive Within (e : SheetList D) (r : ℝ) : D.ring → Prop
  | term (i : e.I) (c : D.ring) (h : D.Fixed c) (hb : D.norm c * e.wt i ≤ r) :
      Within e r (c * e.term i)
  | add {x y : D.ring} : Within e r x → Within e r y → Within e r (x+y)

variable {e b : SheetList D}

theorem Within.mono (hf : e.Within r f) (h : r ≤ s) : e.Within s f := by
  induction hf with
  | term i c hc hb => exact .term i c hc (hb.trans h)
  | add _ _ hi hj => exact hi.add hj

theorem Within.act (hf : e.Within r f) (t : G) : (e.acted t).Within r (D.act t f) := by
  induction hf with
  | term i c hc hb =>
    rw [map_mul,D.act_fixed hc]
    exact Within.term (e := e.acted t) i c hc hb
  | add _ _ hi hj => rw [map_add]; exact hi.add hj

theorem within_self (e : SheetList D) (i : e.I) : e.Within (e.wt i) (e.term i) := by
  rw [← one_mul (e.term i)]
  exact .term i 1 D.fixed_one (by simp)

theorem within_zero (e : SheetList D) (hr : 0 ≤ r) : e.Within r 0 := by
  obtain ⟨i,_⟩ := e.unit
  rw [← zero_mul (e.term i)]
  exact .term i 0 D.fixed_zero (by simpa)

theorem within_sum {J : Type} (e : SheetList D) (hr : 0 ≤ r) (S : Finset J)
    (u : J → D.ring) (hu : ∀ i ∈ S, e.Within r (u i)) : e.Within r (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using e.within_zero hr
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (hu j (by simp)).add (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem Within.mul (hf : e.Within r f) (hg : b.Within s g) :
    (e.tensor b).Within (r*s) (f*g) := by
  induction hf with
  | add _ _ hi hj => rw [add_mul];exact hi.add hj
  | term i c hc hci =>
    induction hg with
    | add _ _ hi hj => rw [mul_add];exact hi.add hj
    | term j d hd hdj =>
      rw [mul_mul_mul_comm c (e.term i) d (b.term j)]
      refine Within.term (e := e.tensor b) (i,j) (c*d) (D.fixed_mul hc hd) ?_
      change D.norm (c*d) * (e.wt i * b.wt j) ≤ r*s
      rw [D.norm_mul hc hd,mul_mul_mul_comm]
      exact mul_le_mul hci hdj (mul_nonneg (D.norm_nonneg d) (b.pos j).le)
        ((mul_nonneg (D.norm_nonneg c) (e.pos i).le).trans hci)

end SheetList

end
end ZilberPink.UniversalNorm.Data

namespace ZilberPink.UniversalNorm.Data

noncomputable section
variable {K G : Type} [Field K] [Group G] {v : AbsoluteValue K ℝ} {a : ℝ}
  (D : Data K G v a) {f g : D.ring}

/-- Multiplication by the element admits weighted action bounds on a
finite module over the invariant ring. -/
def Cost (x : D.ring) (r : ℝ) : Prop :=
  ∃ e : SheetList D, ∀ i, e.Within (r * e.wt i) (x * e.term i)

variable {D} {r s : ℝ}

theorem Cost.mono (hf : D.Cost f r) (h : r ≤ s) : D.Cost f s := by
  obtain ⟨e,he⟩ := hf
  exact ⟨e,fun i => (he i).mono (mul_le_mul_of_nonneg_right h (e.pos i).le)⟩

theorem Cost.act (hf : D.Cost f r) (t : G) : D.Cost (D.act t f) r := by
  obtain ⟨e,he⟩ := hf
  refine ⟨e.acted t,fun i => ?_⟩
  change (e.acted t).Within (r * e.wt i) (D.act t f * D.act t (e.term i))
  rw [← map_mul]
  exact (he i).act t

theorem Cost.mul (hf : D.Cost f r) (hg : D.Cost g s) : D.Cost (f*g) (r*s) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨e.tensor b,fun ij => ?_⟩
  change (e.tensor b).Within (r*s*(e.wt ij.1*b.wt ij.2)) (f*g*(e.term ij.1*b.term ij.2))
  rw [mul_mul_mul_comm r s,mul_mul_mul_comm f g]
  exact (he _).mul (hb _)

theorem Cost.add (hf : D.Cost f r) (hg : D.Cost g r) : D.Cost (f+g) r := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨e.tensor b,fun ⟨i,j⟩ => ?_⟩
  change (e.tensor b).Within (r*(e.wt i*b.wt j)) ((f+g)*(e.term i*b.term j))
  rw [add_mul]
  apply SheetList.Within.add
  · rw [← mul_assoc,← mul_assoc]
    exact (he i).mul (b.within_self j)
  · rw [mul_left_comm r,mul_left_comm g]
    exact (e.within_self i).mul (hb j)

variable (D)

theorem cost_fixed (hf : D.Fixed f) : D.Cost f (D.norm f) := by
  let e : SheetList D := ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,fun _ => zero_lt_one,⟨(),rfl⟩⟩
  exact ⟨e,fun i => .term i f hf le_rfl⟩

theorem cost_zero (hr : 0 ≤ r) : D.Cost 0 r :=
  (D.cost_fixed D.fixed_zero).mono (by simpa using hr)

theorem cost_sum {I : Type} (S : Finset I) (u : I → D.ring) (hr : 0 ≤ r)
    (hu : ∀ i ∈ S, D.Cost (u i) r) : D.Cost (∑ i ∈ S, u i) r := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using D.cost_zero hr
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (hu j (by simp)).add (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem cost_prod {I : Type} (S : Finset I) (u : I → D.ring)
    (hu : ∀ i ∈ S, D.Cost (u i) r) : D.Cost (∏ i ∈ S, u i) (r^S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using D.cost_fixed D.fixed_one
  | insert j S hj ih =>
    rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,pow_succ']
    exact (hu j (by simp)).mul (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

end
end ZilberPink.UniversalNorm.Data

namespace ZilberPink.UniversalNorm.Data

noncomputable section
variable {K G : Type} [Field K] [Group G] {v : AbsoluteValue K ℝ} {a : ℝ}
  (D : Data K G v a) {f g : D.ring}

variable {D} {r y : ℝ}

/-- Evaluate a cost certificate using an ultrametric functional.
A maximal ratio on its weighted list bounds the eigenvalue. -/
theorem Cost.test (hf : D.Cost f r) (L : D.ring → ℝ)
    (h1 : 0 < L 1) (ha : ∀ u w, L (u+w) ≤ max (L u) (L w))
    (hm : ∀ c u, D.Fixed c → L (c*u) ≤ D.norm c * L u)
    (hy : ∀ u, L (f*u) = y * L u) : y ≤ r := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨i,hi⟩ := e.unit
  letI := e.fin
  let b := fun j => L (e.term j) / e.wt j
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ b ⟨i,Finset.mem_univ i⟩
  have hp : 0 < b j := by
    refine lt_of_lt_of_le ?_ (hj i (Finset.mem_univ i))
    exact div_pos (hi ▸ h1) (e.pos i)
  have hbd (t : ℝ) (u : D.ring) (hu : e.Within t u) : L u ≤ b j*t := by
    induction hu with
    | term k c hc hck =>
      calc
        _ ≤ D.norm c * L (e.term k) := hm c _ hc
        _ ≤ D.norm c * (b j * e.wt k) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ (e.pos k)).mp (hj _ (Finset.mem_univ k)))
            (D.norm_nonneg _)
        _ ≤ b j * t := by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left hck hp.le
    | add _ _ hx hy => exact (ha _ _).trans (max_le hx hy)
  have hc := hbd _ _ (he j)
  have hh : L (e.term j) = b j * e.wt j := (div_mul_cancel₀ _ (e.pos j).ne').symm
  rw [hy,hh,mul_left_comm (b j) r] at hc
  exact le_of_mul_le_mul_right hc (mul_pos hp (e.pos j))

theorem Cost.norm_le [Fintype G] [CharZero K] (hf : D.Cost f r) (hu : D.Fixed f) :
    D.norm f ≤ r := by
  apply hf.test (fun x => D.norm (D.trace x))
  · rw [D.trace_one,D.norm_nat]
    exact v.pos (by exact_mod_cast Fintype.card_ne_zero (α := G))
  · intro u w
    rw [D.trace_add]
    exact D.norm_add (D.fixed_trace _) (D.fixed_trace _)
  · intro c u hc
    rw [D.trace_mul hc,D.norm_mul hc (D.fixed_trace _)]
  · intro u
    rw [D.trace_mul hu,D.norm_mul hu (D.fixed_trace _)]

theorem Cost.constant_le (hf : D.Cost f r) (g : G) :
    v (PowerSeries.constantCoeff (D.ev g f)) ≤ r := by
  apply hf.test (fun x => v (PowerSeries.constantCoeff (D.ev g x)))
  · simp
  · intro u w
    rw [map_add,map_add]
    exact D.nonarch _ _
  · intro c u hc
    rw [map_mul,map_mul,map_mul,hc g]
    apply mul_le_mul_of_nonneg_right _ (v.nonneg _)
    simpa [Jets.weight,norm] using Jets.weight_le (D.hasNorm hc) 0
  · intro u
    rw [map_mul,map_mul,map_mul]

end
end ZilberPink.UniversalNorm.Data

namespace ZilberPink.UniversalNorm.Data

noncomputable section
variable {K G : Type} [Field K] [Group G] {v : AbsoluteValue K ℝ} {a : ℝ}
  (D : Data K G v a) {f g : D.ring}

open Finset
variable [Fintype G]

def elem (x : D.ring) (k : ℕ) : D.ring :=
  ∑ t ∈ powersetCard k (univ : Finset G), ∏ i ∈ t,D.act i x

@[simp] theorem elem_zero (x : D.ring) : D.elem x 0 = 1 := by simp [elem]

theorem fixed_elem (x : D.ring) (k : ℕ) : D.Fixed (D.elem x k) := by
  intro g
  simp only [elem,map_sum,map_prod,ev_act,mul_one]
  simp only [← Finset.esymm_map_val]
  have h : (univ.val.map fun i : G => D.ev (i*g) x) = univ.val.map (fun i => D.ev i x) := by
    change univ.val.map ((fun i => D.ev i x) ∘ Equiv.mulRight g) = _
    rw [← Multiset.map_map,Multiset.map_univ_val_equiv]
  rw [h]

theorem elem_mul (hf : D.Fixed f) (x : D.ring) (k : ℕ) :
    D.elem (f*x) k = f^k * D.elem x k := by
  unfold elem
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  simp only [map_mul,D.act_fixed hf,prod_mul_distrib,prod_const,(mem_powersetCard.mp ht).2]

/-- The orbit polynomial vanishes at the original element. -/
theorem orbit_eq (x : D.ring) :
    x^(Fintype.card G) =
      ∑ j ∈ range (Fintype.card G), (-1)^j * D.elem x (j+1) * x^(Fintype.card G-(j+1)) := by
  let m := univ.val.map (fun i => D.act i x)
  have hm : m.card = Fintype.card G := by simp [m]
  have he (j : ℕ) : m.esymm j = D.elem x j := Finset.esymm_map_val _ _ _
  have h := congrArg (Polynomial.evalRingHom x) (Multiset.prod_X_sub_X_eq_sum_esymm m)
  have hz : (Polynomial.evalRingHom x)
      (m.map (fun t => Polynomial.X - Polynomial.C t)).prod = 0 := by
    rw [map_multiset_prod,Multiset.map_map]
    apply Multiset.prod_eq_zero
    refine Multiset.mem_map.mpr ⟨x,?_,by simp⟩
    exact Multiset.mem_map.mpr ⟨1,mem_univ _,D.act_one x⟩
  rw [hz,hm,map_sum,sum_range_succ'] at h
  simp only [he,map_mul,map_neg,map_one,map_pow,Polynomial.coe_evalRingHom,
    Polynomial.eval_C,Polynomial.eval_X,pow_zero,elem_zero,Nat.sub_zero,one_mul] at h
  rw [eq_comm,add_eq_zero_iff_eq_neg] at h
  rw [← neg_inj,← h,← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [pow_succ];ring

end
end ZilberPink.UniversalNorm.Data

namespace ZilberPink.UniversalNorm.Data

noncomputable section
variable {K G : Type} [Field K] [Group G] {v : AbsoluteValue K ℝ} {a : ℝ}
  (D : Data K G v a) {f g : D.ring}

variable [Fintype G]

private theorem indices (G : Type) [Group G] [Fintype G] :
    (Finset.Icc 1 (Fintype.card G)).Nonempty :=
  ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,Fintype.card_pos⟩⟩

/-- Spectral bound from the coefficients of the orbit polynomial. -/
def beta (x : D.ring) : ℝ :=
  (Finset.Icc 1 (Fintype.card G)).sup' (indices G) fun k =>
    D.norm (D.elem x k) ^ (k:ℝ)⁻¹

theorem beta_attains (x : D.ring) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card G ∧ D.norm (D.elem x k) = D.beta x ^ k := by
  obtain ⟨k,hk,h⟩ := Finset.exists_mem_eq_sup' (indices G)
    (fun k => D.norm (D.elem x k) ^ (k:ℝ)⁻¹)
  obtain ⟨hk,hk'⟩ := Finset.mem_Icc.mp hk
  exact ⟨k,hk,hk',by rw [beta,h,Real.rpow_inv_natCast_pow (D.norm_nonneg _) (by omega)]⟩

theorem root_le (x : D.ring) {k : ℕ} (hk : 0 < k) (hk' : k ≤ Fintype.card G) :
    D.norm (D.elem x k) ^ (k:ℝ)⁻¹ ≤ D.beta x :=
  Finset.le_sup' (fun j => D.norm (D.elem x j) ^ (j:ℝ)⁻¹)
    (show k ∈ Finset.Icc 1 (Fintype.card G) from Finset.mem_Icc.mpr ⟨hk,hk'⟩)

theorem beta_nonneg (x : D.ring) : 0 ≤ D.beta x :=
  (Real.rpow_nonneg (D.norm_nonneg _) _).trans (D.root_le x Nat.zero_lt_one Fintype.card_pos)

theorem elem_le (x : D.ring) {k : ℕ} (hk : k ≤ Fintype.card G) :
    D.norm (D.elem x k) ≤ D.beta x ^ k := by
  rcases k.eq_zero_or_pos with rfl|hp
  · simp
  rw [← Real.rpow_inv_natCast_pow (D.norm_nonneg (D.elem x k)) hp.ne']
  exact pow_le_pow_left₀ (Real.rpow_nonneg (D.norm_nonneg _) _) (D.root_le x hp hk) k

theorem beta_le {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k, 0 < k → k ≤ Fintype.card G → D.norm (D.elem f k) ≤ r^k) : D.beta f ≤ r := by
  obtain ⟨k,hk,hk',he⟩ := D.beta_attains f
  exact (pow_le_pow_iff_left₀ (D.beta_nonneg f) hr hk.ne').mp (he.symm.le.trans (h k hk hk'))

theorem beta_pos (x : D.ring) (hx : x ≠ 0) : 0 < D.beta x := by
  by_contra! hz
  have he : D.beta x = 0 := le_antisymm hz (D.beta_nonneg x)
  have h (j : ℕ) (hj : j < Fintype.card G) : D.elem x (j+1) = 0 := by
    by_contra h'
    have hh := D.elem_le x (Nat.succ_le_of_lt hj)
    rw [he,zero_pow (Nat.succ_ne_zero _)] at hh
    exact (D.norm_pos (D.fixed_elem x (j+1)) h').not_ge hh
  have hh : x^(Fintype.card G) = 0 := by
    rw [D.orbit_eq]
    exact Finset.sum_eq_zero fun j hj => by rw [h j (Finset.mem_range.mp hj),mul_zero,zero_mul]
  apply hx
  apply D.eq_of_ev
  intro i
  rw [map_zero]
  by_contra hn
  exact pow_ne_zero (Fintype.card G) hn (by rw [← map_pow,hh,map_zero])

end
end ZilberPink.UniversalNorm.Data

namespace ZilberPink.UniversalNorm.Data

noncomputable section
variable {K G : Type} [Field K] [Group G] {v : AbsoluteValue K ℝ} {a : ℝ}
  (D : Data K G v a) {f g : D.ring}

variable [Fintype G]

omit [Fintype G] in
theorem fixed_sign (j : ℕ) : D.Fixed ((-1)^j) :=
  D.fixed_pow (D.fixed_neg D.fixed_one) _

omit [Fintype G] in
theorem norm_sign (j : ℕ) : D.norm ((-1)^j) = 1 := by
  rw [D.norm_pow (D.fixed_neg D.fixed_one),D.norm_neg,D.norm_one,one_pow]

def powers (x : D.ring) (hx : x ≠ 0) : SheetList D where
  I := Fin (Fintype.card G)
  fin := inferInstance
  term i := x^i.val
  wt i := D.beta x ^ i.val
  pos i := pow_pos (D.beta_pos x hx) i.val
  unit := ⟨⟨0,Fintype.card_pos⟩,pow_zero _⟩

/-- The companion list of powers realizes the spectral bound. -/
theorem cost_beta (x : D.ring) : D.Cost x (D.beta x) := by
  by_cases hx : x = 0
  · subst x
    exact D.cost_zero (D.beta_nonneg _)
  let e := D.powers x hx
  refine ⟨e,?_⟩
  change ∀ i : Fin (Fintype.card G), e.Within (D.beta x * D.beta x ^ i.val) (x*x^i.val)
  intro i
  rw [← pow_succ',← pow_succ']
  by_cases hi : i.val + 1 < Fintype.card G
  · exact e.within_self ⟨i.val+1,hi⟩
  rw [show i.val + 1 = Fintype.card G by omega,D.orbit_eq]
  apply e.within_sum (pow_nonneg (D.beta_nonneg x) _)
  intro j hj
  have hj' := Finset.mem_range.mp hj
  let p : Fin (Fintype.card G) := ⟨Fintype.card G-(j+1),by omega⟩
  refine SheetList.Within.term (e := e) p ((-1)^j * D.elem x (j+1))
    (D.fixed_mul (D.fixed_sign j) (D.fixed_elem x (j+1))) ?_
  rw [D.norm_mul (D.fixed_sign j) (D.fixed_elem x (j+1)),D.norm_sign,one_mul]
  calc
    _ ≤ D.beta x ^ (j+1) * D.beta x ^ (Fintype.card G-(j+1)) :=
      mul_le_mul_of_nonneg_right (D.elem_le x (Nat.succ_le_of_lt hj')) (e.pos p).le
    _ = _ := by rw [← pow_add,show j+1+(Fintype.card G-(j+1)) = Fintype.card G by omega]

theorem coeff_le (g : G) (x : D.ring) :
    v (PowerSeries.coeff 0 (D.ev g x)) ≤ D.beta x := by
  simpa using (D.cost_beta x).constant_le g

variable {D} [CharZero K] {r : ℝ}

/-- Every valid action bound dominates the spectral bound. -/
theorem Cost.beta_le (hf : D.Cost f r) : D.beta f ≤ r := by
  have hr : 0 ≤ r := (v.nonneg _).trans (hf.constant_le 1)
  refine D.beta_le hr fun k _ _ => ?_
  apply Cost.norm_le _ (D.fixed_elem f k)
  unfold elem
  apply D.cost_sum _ _ (pow_nonneg hr k)
  intro u hu
  rw [← (Finset.mem_powersetCard.mp hu).2]
  exact D.cost_prod u _ (fun i _ => hf.act i)

end
end ZilberPink.UniversalNorm.Data

namespace ZilberPink.UniversalNorm.Data

noncomputable section
variable {K G : Type} [Field K] [Group G] {v : AbsoluteValue K ℝ} {a : ℝ}
  (D : Data K G v a) {f g : D.ring}

variable [Fintype G] [CharZero K]

theorem beta_eq_norm (hf : D.Fixed f) : D.beta f = D.norm f :=
  le_antisymm (D.cost_fixed hf).beta_le ((D.cost_beta f).norm_le hf)

@[simp] theorem beta_zero : D.beta 0 = 0 := by rw [D.beta_eq_norm D.fixed_zero,D.norm_zero]
@[simp] theorem beta_one : D.beta 1 = 1 := by rw [D.beta_eq_norm D.fixed_one,D.norm_one]
theorem beta_nat (n : ℕ) : D.beta n = v (n:K) := by rw [D.beta_eq_norm (D.fixed_nat n),D.norm_nat]

theorem beta_mul (x y : D.ring) : D.beta (x*y) ≤ D.beta x * D.beta y :=
  ((D.cost_beta x).mul (D.cost_beta y)).beta_le

theorem beta_add (x y : D.ring) : D.beta (x+y) ≤ max (D.beta x) (D.beta y) :=
  (((D.cost_beta x).mono (le_max_left ..)).add ((D.cost_beta y).mono (le_max_right ..))).beta_le

theorem beta_sum {I : Type} (S : Finset I) (u : I → D.ring) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ i ∈ S, D.beta (u i) ≤ r) : D.beta (∑ i ∈ S, u i) ≤ r :=
  (D.cost_sum S u hr (fun i hi => (D.cost_beta (u i)).mono (hu i hi))).beta_le

theorem beta_act (x : D.ring) (i : G) : D.beta (D.act i x) ≤ D.beta x :=
  ((D.cost_beta x).act i).beta_le

theorem beta_trace (x : D.ring) : D.beta (D.trace x) ≤ D.beta x :=
  D.beta_sum _ _ (D.beta_nonneg x) fun i _ => D.beta_act x i

theorem beta_fixed_mul (hf : D.Fixed f) (x : D.ring) :
    D.beta (f*x) = D.beta f * D.beta x := by
  refine le_antisymm (D.beta_mul ..) ?_
  obtain ⟨k,hk,hk',he⟩ := D.beta_attains x
  apply (pow_le_pow_iff_left₀ (mul_nonneg (D.beta_nonneg f) (D.beta_nonneg x))
    (D.beta_nonneg (f*x)) hk.ne').mp
  rw [mul_pow,D.beta_eq_norm hf,← he,← D.norm_pow hf,← D.norm_mul (D.fixed_pow hf _) (D.fixed_elem x k),
    ← D.elem_mul hf]
  exact D.elem_le _ hk'

@[simp] theorem beta_neg (x : D.ring) : D.beta (-x) = D.beta x := by
  rw [neg_eq_neg_one_mul,D.beta_fixed_mul (D.fixed_neg D.fixed_one),
    D.beta_eq_norm (D.fixed_neg D.fixed_one),D.norm_neg,D.norm_one,one_mul]

end
end ZilberPink.UniversalNorm.Data

namespace ZilberPink.UniversalNorm.Data

noncomputable section
variable {K G : Type} [Field K] [Group G] {v : AbsoluteValue K ℝ} {a : ℝ}
  (D : Data K G v a) {f g : D.ring}

variable [Fintype G]
open Finset

theorem trace_act (t : G) (x : D.ring) : D.trace (D.act t x) = D.trace x := by
  apply D.eq_of_ev
  intro i
  simp only [ev_trace,ev_act]
  exact Equiv.sum_comp (Equiv.mulLeft t) (fun j => D.ev j x)

theorem trace_sum {I : Type} (S : Finset I) (u : I → D.ring) :
    D.trace (∑ i ∈ S, u i) = ∑ i ∈ S, D.trace (u i) := by
  simp only [trace,map_sum]
  rw [Finset.sum_comm]

theorem trace_fixed (h : D.Fixed f) : D.trace f = (Fintype.card G : D.ring) * f := by
  simp [trace,D.act_fixed h,nsmul_eq_mul]

variable [CharZero K]

/-- Trace a product of translates in an elementary symmetric sum
attaining the spectral bound. Then shift one factor back to x.
No diagonalization or choice of extended valuations is involved. -/
theorem detect_order (x : D.ring) (hx : x ≠ 0) :
    ∃ y : D.ring, y ≠ 0 ∧ D.beta x * D.beta y ≤
      (v (Fintype.card G : K))⁻¹ * D.beta (D.trace (x*y)) := by
  classical
  let n := Fintype.card G
  have hn : 0 < v (n:K) := v.pos (by exact_mod_cast Fintype.card_ne_zero (α := G))
  obtain ⟨k,hk,hk',he⟩ := D.beta_attains x
  let S := powersetCard k (univ : Finset G)
  let m := fun t : Finset G => ∏ i ∈ t, D.act i x
  have hs : S.Nonempty := powersetCard_nonempty.mpr hk'
  have ha : IsNonarchimedean D.beta := D.beta_add
  obtain ⟨t,ht,h⟩ := ha.finset_image_add_of_nonempty (fun s => D.trace (m s)) hs
  have hs' : v (n:K) * D.beta x ^ k ≤ D.beta (D.trace (m t)) := by
    rw [← D.trace_sum] at h
    change D.beta (D.trace (D.elem x k)) ≤ _ at h
    rw [D.trace_fixed (D.fixed_elem x k),D.beta_fixed_mul (D.fixed_nat _),D.beta_nat,
      D.beta_eq_norm (D.fixed_elem x k),he] at h
    exact h
  have hc : t.card = k := (mem_powersetCard.mp ht).2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < t.card by omega)
  let y := D.act i⁻¹ (m (t.erase i))
  have hy : x * y = D.act i⁻¹ (m t) := by
    have hi' : D.act i⁻¹ (D.act i x) = x := D.eq_of_ev fun j => by simp
    rw [show m t = D.act i x * m (t.erase i) from (mul_prod_erase _ _ hi).symm,map_mul,hi']
  have ht' : D.beta (D.trace (x*y)) = D.beta (D.trace (m t)) := by rw [hy,trace_act]
  have hy' : y ≠ 0 := by
    intro hy0
    rw [← ht',hy0,mul_zero,trace_zero,beta_zero] at hs'
    exact (mul_pos hn (pow_pos (D.beta_pos x hx) _)).not_ge hs'
  have hb : D.beta y ≤ D.beta x ^ (t.erase i).card :=
    (D.beta_act (m (t.erase i)) i⁻¹).trans
      (D.cost_prod _ _ (fun j _ => (D.cost_beta x).act j)).beta_le
  refine ⟨y,hy',?_⟩
  rw [ht',inv_mul_eq_div]
  apply (le_div_iff₀ hn).mpr
  calc
    _ ≤ (D.beta x * D.beta x ^ (t.erase i).card) * v (n:K) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (D.beta_nonneg _)) hn.le
    _ = v (n:K) * D.beta x ^ k := by
      rw [← pow_succ',card_erase_add_one hi,hc,mul_comm]
    _ ≤ _ := hs'

def boundsOrder : Bounds D.ring D.beta (v (Fintype.card G : K))⁻¹ where
  zero := D.beta_zero
  pos := D.beta_pos
  neg := D.beta_neg
  fixed_mul x y h := D.beta_fixed_mul (f := x) (fun i => h i 1) y
  mul := D.beta_mul
  add := D.beta_add
  trace := D.trace
  trace_apply := D.ev_trace
  trace_le := D.beta_trace
  detect := D.detect_order

end
end ZilberPink.UniversalNorm.Data

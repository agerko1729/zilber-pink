import ZilberPink.ArithmeticJets.TraceDual
import ZilberPink.ArithmeticJets.Gauss
import ZilberPink.ArithmeticJets.OrbitNorm

/-!
# Hasse derivatives of the orbit algebra

Differentiate the multiplication table and contract with the
scaled trace dual. The resulting induction controls the growth
of all Taylor coefficients on a sheet.
-/

namespace ZilberPink.UniversalNorm
noncomputable section
variable {I K : Type} [Fintype I] [CommRing K]
  {A : Subring (I → K)} {β : A → ℝ} {a C B : ℝ}

/-- The Hasse product rule and the radius estimate on the diagonal. -/
structure Derivatives (A : Subring (I → K)) (β : A → ℝ) (a : ℝ) where
  D : ℕ → A →+ A
  id : ∀ f, D 0 f = f
  product : ∀ n f g, D n (f*g) = ∑ i ∈ Finset.range (n+1), D i f * D (n-i) g
  fixed : ∀ n (f : A), (∀ i j, f.val i = f.val j) → a^n * β (D n f) ≤ β f

namespace Derivatives
variable (d : Derivatives A β a) (e : BasisBounds A β C) {n : ℕ}

def terms (s : Finset ℕ) (n : ℕ) (f g : A) : A :=
  ∑ i ∈ s, d.D i f * d.D (n-i) g

def rest (n : ℕ) (f g : A) := d.terms ((Finset.range (n+1)).erase 0) n f g

omit [Fintype I] in
theorem expand (n : ℕ) (f g : A) : d.D n (f*g) = f * d.D n g + d.rest n f g := by
  rw [d.product,← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ n)),
    d.id,Nat.sub_zero]
  rfl

omit [Fintype I] in
theorem endpoints (hn : 0 < n) (f g : A) :
    d.rest n f g = d.D n f * g + d.terms (Jets.interior n) n f g := by
  have hm : n ∈ (Finset.range (n+1)).erase 0 := by simp [hn.ne']
  rw [rest,terms,← Finset.add_sum_erase _ _ hm,Nat.sub_self,d.id]
  rfl

private theorem cancel (n : ℕ) (f : A) :
    ∑ i, (∑ j, e.coeff f i j * d.D n (e.e j)) * e.s i =
    ∑ j, e.δ * (f * d.D n (e.e j)) * e.s j := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_right_comm (e.coeff f _ j) (d.D n (e.e j))]
  rw [← Finset.sum_mul,e.adjoint]
  ring

/-- The order-n derivatives of the basis cancel against the transpose
multiplication law on its dual. Only lower derivatives of non-diagonal
terms remain on the right. -/
theorem isolate (hn : 0 < n) (f : A) :
    e.δ * (e.δ * d.D n f) =
      (∑ i, ∑ j, d.rest n (e.coeff f i j) (e.e j) * e.s i) -
      (∑ i, d.rest n e.δ (f * e.e i) * e.s i) -
      (∑ i, e.δ * d.terms (Jets.interior n) n f (e.e i) * e.s i) := by
  have h (i : I) := congrArg (d.D n) (e.primal f i)
  simp only [map_sum,mul_assoc] at h
  have hl (i : I) :
      (∑ j, e.coeff f i j * d.D n (e.e j)) * e.s i +
      (∑ j, d.rest n (e.coeff f i j) (e.e j) * e.s i) =
      e.δ * (f * d.D n (e.e i)) * e.s i + e.δ * d.D n f * (e.e i * e.s i) +
      e.δ * d.terms (Jets.interior n) n f (e.e i) * e.s i + d.rest n e.δ (f * e.e i) * e.s i := by
    have he := h i
    rw [d.expand n e.δ,d.expand n f,d.endpoints hn f] at he
    simp_rw [d.expand n (e.coeff f i _),Finset.sum_add_distrib] at he
    rw [← Finset.sum_mul,← add_mul,he]
    ring
  have he := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hl i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,e.unit,d.cancel] at he
  linear_combination -he

end Derivatives
end
end ZilberPink.UniversalNorm

namespace ZilberPink.UniversalNorm
noncomputable section
variable {I K : Type} [Fintype I] [CommRing K]
  {A : Subring (I → K)} {β : A → ℝ} {a C B b : ℝ}
  (T : Bounds A β B)

include T

theorem Bounds.scaled_sum {J : Type} (s : Finset J) (f : J → A) {p t : ℝ}
    (hp : 0 < p) (ht : 0 ≤ t) (h : ∀ i ∈ s, p * β (f i) ≤ t) :
    p * β (∑ i ∈ s, f i) ≤ t := by
  rw [mul_comm,← le_div_iff₀ hp]
  refine T.sum s f (div_nonneg ht hp.le) fun i hi => ?_
  rw [le_div_iff₀ hp,mul_comm]
  exact h i hi

theorem Bounds.scaled_sub {f g : A} {p t : ℝ}
    (hp : 0 < p) (hf : p * β f ≤ t) (hg : p * β g ≤ t) : p * β (f-g) ≤ t := by
  rw [sub_eq_add_neg]
  rcases le_max_iff.mp (T.add f (-g)) with h|h
  · exact (mul_le_mul_of_nonneg_left h hp.le).trans hf
  rw [T.neg] at h
  exact (mul_le_mul_of_nonneg_left h hp.le).trans hg

namespace Derivatives
variable (d : Derivatives A β a) (hb : 0 < b) (hC : 1 ≤ C) (ha : C^3*b ≤ a)
  {n : ℕ} (ih : ∀ i < n, 0 < i → ∀ f, C * b^i * β (d.D i f) ≤ β f)

include hb in
private theorem terms_le (f g : A) (s : Finset ℕ) {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hs : ∀ i ∈ s, i ≤ n ∧ u * b^i * β (d.D i f) ≤ β f ∧
      w * b^(n-i) * β (d.D (n-i) g) ≤ β g) :
    u * w * b^n * β (d.terms s n f g) ≤ β f * β g := by
  refine T.scaled_sum _ _ (by positivity) (mul_nonneg (T.nonneg f) (T.nonneg g)) fun i hi => ?_
  obtain ⟨hin,hf,hg⟩ := hs i hi
  have hp : b^n = b^i * b^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hin]
  calc
    _ ≤ u * w * b^n * (β (d.D i f) * β (d.D (n-i) g)) :=
      mul_le_mul_of_nonneg_left (T.mul ..) (by positivity)
    _ = (u * b^i * β (d.D i f)) * (w * b^(n-i) * β (d.D (n-i) g)) := by rw [hp]; ring
    _ ≤ _ := mul_le_mul hf hg (mul_nonneg (by positivity) (T.nonneg _)) (T.nonneg _)

include hb hC ha ih in
theorem rest_le (f g : A) (hf : ∀ i j, f.val i = f.val j) :
    C^3 * b^n * β (d.rest n f g) ≤ β f * β g := by
  have hb' : b ≤ a := (le_mul_of_one_le_left hb.le (one_le_pow₀ hC)).trans ha
  unfold rest
  rw [← mul_one (C^3)]
  apply terms_le T d hb f g _ (by positivity) zero_lt_one
  intro i hi
  simp only [Finset.mem_erase,Finset.mem_range] at hi
  have hp : C^3 * b^i ≤ a^i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.1
    rw [pow_succ' b, pow_succ' a,← mul_assoc]
    exact mul_le_mul ha (pow_le_pow_left₀ hb.le hb' j) (pow_nonneg hb.le _) (hb.le.trans hb')
  refine ⟨by omega,(mul_le_mul_of_nonneg_right hp (T.nonneg _)).trans (d.fixed i f hf),?_⟩
  by_cases he : n-i = 0
  · rw [he,d.id,pow_zero,one_mul,one_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (pow_nonneg hb.le _))
    (T.nonneg _)).trans (ih _ (by omega) (by omega) g)

include hb hC ih in
theorem interior_le (f g : A) :
    C^2 * b^n * β (d.terms (Jets.interior n) n f g) ≤ β f * β g := by
  rw [pow_two]
  refine terms_le T d hb f g _ (by positivity) (by positivity) fun i hi => ?_
  obtain ⟨hl,hu⟩ := Jets.interior_lt hi
  exact ⟨hu.le,ih _ hu hl f,ih _ (by omega) (by omega) g⟩

end Derivatives
end
end ZilberPink.UniversalNorm

namespace ZilberPink.UniversalNorm
noncomputable section
variable {I K : Type} [Fintype I] [CommRing K]
  {A : Subring (I → K)} {β : A → ℝ} {a C B b : ℝ}
  (T : Bounds A β B)

include T in
private theorem scaled_mul {x y : A} {u p t q : ℝ} (hu : 0 < u) (hp : 0 < p)
    (hx : u * p * β x ≤ t) (hy : t * β y ≤ u * q) :
    p * β (x*y) ≤ q := by
  apply le_of_mul_le_mul_left _ hu
  calc
    _ ≤ u * (p * (β x * β y)) := by gcongr; exact T.mul ..
    _ = (u * p * β x) * β y := by ring
    _ ≤ t * β y := mul_le_mul_of_nonneg_right hx (T.nonneg _)
    _ ≤ _ := hy

namespace Derivatives
variable (d : Derivatives A β a) (e : BasisBounds A β C)

include T e in
/-- A trace dual bounded by C costs at most C³ in radius.
The extra factor C on every positive derivative pays for the dual
in products of two strictly lower positive derivatives. -/
theorem estimate (hb : 0 < b) (hC : 1 ≤ C) (ha : C^3*b ≤ a) (n : ℕ) (hn : 0 < n) :
    ∀ f, C * b^n * β (d.D n f) ≤ β f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f
    let p := C * b^n
    let q := β e.δ * β e.δ * β f
    have hc : 0 < C := zero_lt_one.trans_le hC
    have hp : 0 < p := mul_pos hc (pow_pos hb _)
    have hδ := e.pos
    have hf := T.nonneg f
    have hq : 0 ≤ q := mul_nonneg (mul_nonneg hδ.le hδ.le) hf
    have hd : C^2 * p = C^3 * b^n := by dsimp [p]; ring
    have h₁ (i j : I) : p * β (d.rest n (e.coeff f i j) (e.e j) * e.s i) ≤ q := by
      refine scaled_mul T (pow_pos hc 2) hp (t := β (e.coeff f i j) * β (e.e j)) ?_ ?_
      · rw [hd]
        exact rest_le T d hb hC ha ih _ _ (e.invariant f i j)
      have hj := e.epos j
      have hsi := T.nonneg (e.s i)
      have hsj := T.nonneg (e.s j)
      calc
        _ ≤ (β f * β (e.e i) * β (e.s j)) * β (e.e j) * β (e.s i) := by
          gcongr
          exact e.bound ..
        _ = β f * ((β (e.e i) * β (e.s i)) * (β (e.e j) * β (e.s j))) := by ring
        _ ≤ β f * ((C * β e.δ) * (C * β e.δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (e.dual i) (e.dual j) (by positivity) (by positivity)) hf
        _ = _ := by dsimp [q]; ring
    have hdual (i : I) : β e.δ * (β f * β (e.e i)) * β (e.s i) ≤ C * q := by
      calc
        _ = (β e.δ * β f) * (β (e.e i) * β (e.s i)) := by ring
        _ ≤ (β e.δ * β f) * (C * β e.δ) :=
          mul_le_mul_of_nonneg_left (e.dual i) (by positivity)
        _ = _ := by dsimp [q]; ring
    have h₂ (i : I) : p * β (d.rest n e.δ (f * e.e i) * e.s i) ≤ q := by
      refine scaled_mul T (pow_pos hc 2) hp (t := β e.δ * β (f * e.e i)) ?_ ?_
      · rw [hd]
        exact rest_le T d hb hC ha ih _ _ e.diag
      have hsi := T.nonneg (e.s i)
      calc
        _ ≤ β e.δ * (β f * β (e.e i)) * β (e.s i) := by gcongr; exact T.mul ..
        _ ≤ C * q := hdual i
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hC]) hq
    have h₃ (i : I) :
        p * β (e.δ * d.terms (Jets.interior n) n f (e.e i) * e.s i) ≤ q := by
      refine scaled_mul T hc hp ?_ (hdual i)
      rw [T.fixed_mul _ _ e.diag,show C * p = C^2*b^n by dsimp [p]; ring,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (interior_le T d hb hC ih f (e.e i)) hδ.le
    have he : p * β (e.δ * (e.δ * d.D n f)) ≤ q := by
      rw [d.isolate e hn]
      apply T.scaled_sub hp
      · apply T.scaled_sub hp
        · exact T.scaled_sum _ _ hp hq fun i _ => T.scaled_sum _ _ hp hq fun j _ => h₁ i j
        exact T.scaled_sum _ _ hp hq fun i _ => h₂ i
      exact T.scaled_sum _ _ hp hq fun i _ => h₃ i
    rw [T.fixed_mul _ _ e.diag,T.fixed_mul _ _ e.diag, ← mul_assoc (β e.δ),mul_left_comm] at he
    exact le_of_mul_le_mul_left he (mul_pos hδ hδ)

include T in
/-- It is enough to have nearly optimal bases. The estimate for
each Taylor order is closed in the positive radius. -/
theorem limiting_estimate (ha : 0 < a) (hB : 1 ≤ B)
    (he : ∀ C, B < C → Nonempty (BasisBounds A β C)) (n : ℕ) (f : A) :
    (a / B^3)^n * β (d.D n f) ≤ β f := by
  by_cases hn : n = 0
  · rw [hn,d.id,pow_zero,one_mul]
  have hp : 0 < B := zero_lt_one.trans_le hB
  have h (C : ℝ) (hc : B < C) : a^n * β (d.D n f) ≤ β f * (C^3)^n := by
    have hz : 0 < C := hp.trans hc
    have hC := hB.trans hc.le
    obtain ⟨e⟩ := he C hc
    let r := a / C^3
    have hr : 0 < r := div_pos ha (pow_pos hz _)
    have H := estimate T d e hr hC (le_of_eq (mul_div_cancel₀ a (pow_ne_zero 3 hz.ne'))) n
      (Nat.pos_of_ne_zero hn) f
    have hu : r^n * β (d.D n f) ≤ β f := by
      apply le_trans _ H
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg hr.le n) (T.nonneg _)) hC
    rw [show r = a / C^3 from rfl,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
    exact hu
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have H : IsClosed {C : ℝ | a^n * β (d.D n f) ≤ β f * (C^3)^n} :=
    isClosed_le continuous_const (continuous_const.mul ((continuous_id.pow 3).pow n))
  exact closure_minimal (show Set.Ioi B ⊆ _ from h) H
    (show B ∈ closure (Set.Ioi B) by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)

end Derivatives
end
end ZilberPink.UniversalNorm

namespace ZilberPink.UniversalNorm.Data
open Jets
noncomputable section
variable {K G : Type} [Field K] [Group G] {v : AbsoluteValue K ℝ} {a : ℝ}
    (D : Data K G v a)

def Stable : Prop := ∀ (f : D.ring) (n : ℕ), (fun g => hasse n (f.val g)) ∈ D.ring

def divided (h : D.Stable) (n : ℕ) : D.ring →+ D.ring where
  toFun f := ⟨_,h f n⟩
  map_zero' := by
    apply Subtype.ext
    funext g
    change hasse n 0 = 0
    ext l
    simp
  map_add' f u := by
    apply Subtype.ext
    funext g
    change hasse n (f.val g + u.val g) = hasse n (f.val g) + hasse n (u.val g)
    ext l
    simp [mul_add]

theorem ev_divided (h : D.Stable) (n : ℕ) (f : D.ring) (g : G) :
    D.ev g (D.divided h n f) = hasse n (D.ev g f) := rfl

def derivatives (h : D.Stable) (β : D.ring → ℝ) (hh : ∀ f, D.Fixed f → β f = D.norm f) :
    Derivatives D.ring β a where
  D := D.divided h
  id f := Subtype.ext (funext fun g => hasse_zero (f.val g))
  product n f u := by
    apply Subtype.ext
    funext g
    change D.ev g (D.divided h n (f*u)) = D.ev g _
    simp only [map_sum,map_mul,ev_divided,hasse_mul]
  fixed n f hf := by
    have h₁ : D.Fixed f := fun g => hf g 1
    have h₂ : D.Fixed (D.divided h n f) := fun g => congrArg (hasse n) (h₁ g)
    rw [hh _ h₁,hh _ h₂,mul_comm,← le_div_iff₀ (pow_pos D.pos _)]
    refine Jets.norm_le fun j => ?_
    exact (le_div_iff₀ (pow_pos D.pos _)).mpr
      (weight_hasse D.nonarch D.pos (D.bounded f.val f.property h₁) n j)

variable [Fintype G]

theorem radius_of_dual (h : D.Stable) {β : D.ring → ℝ} {B : ℝ}
    (T : Bounds D.ring β B) (hB : 1 ≤ B)
    (hh : ∀ f, D.Fixed f → β f = D.norm f)
    (h₀ : ∀ g f, v (PowerSeries.coeff 0 (D.ev g f)) ≤ β f)
    (he : ∀ C, B < C → Nonempty (BasisBounds D.ring β C)) (f : D.ring) (g : G) :
    PowerSeries.HasGaussNorm v (a / B^3) (D.ev g f) := by
  have ha := D.pos
  have hp : 0 < B := zero_lt_one.trans_le hB
  apply Jets.bounded_of_le (c := β f)
  intro j
  have hl := Derivatives.limiting_estimate T (D.derivatives h β hh) ha hB he j f
  have hc := h₀ g (D.divided h j f)
  simp only [ev_divided,coeff_hasse,zero_add,Nat.choose_self,Nat.cast_one,one_mul] at hc
  unfold weight
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans hl

end
end ZilberPink.UniversalNorm.Data

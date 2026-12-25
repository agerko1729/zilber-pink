import ZilberPink.Spectrum.OneIndex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four endpoint placements

Freeze one moving index and treat the remaining indices together.
Auxiliary indices introduced by a split stay fixed.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section

variable {ι τ : Type} {K : Type*} [Fintype τ] [DecidableEq τ] [Field K]
  (F : Tensor τ K →+* ℝ) (t : ℝ)

/-- All legs lie at the same fraction of their endpoint distances. -/
def Between (g h z : ι → τ) : Prop :=
  ∀ i, wireDist F (g i) (z i) = t * wireDist F (g i) (h i) ∧
    wireDist F (z i) (h i) = (1-t) * wireDist F (g i) (h i)

/-- All but at most n legs have zero endpoint distance. -/
def ConvexAt (n : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (x : Tensor ι K)
    (g h z : ι → τ) (s : Finset ι), Between F t g h z → s.card ≤ n →
    (∀ i ∉ s, wireDist F (g i) (h i) = 0) →
    Real.log (value F z x) ≤ (1-t)*Real.log (value F g x) + t*Real.log (value F h x)

/-- The distinguished leg p accounts for one further move. -/
structure Corners (n : ℕ) where
  leg : Type
  [fin : Fintype leg]
  [dec : DecidableEq leg]
  p : leg
  first : leg → τ
  last : leg → τ
  middle : leg → τ
  valid : Between F t first last middle
  pos : 0 < wireDist F (first p) (last p)
  rest : Finset leg
  count : rest.card ≤ n
  fixed : ∀ i ∉ rest, i ≠ p → wireDist F (first i) (last i) = 0

attribute [instance] Corners.fin Corners.dec

namespace Corners
variable {F t} {n : ℕ} (P : Corners F t n)

instance : Nonempty P.leg := ⟨P.p⟩

def firstOther := Function.update P.first P.p (P.last P.p)
def lastOther := Function.update P.last P.p (P.first P.p)

theorem fixed_index (hi : ConvexAt F t n) (a : τ) (x : Tensor P.leg K) :
    Real.log (value F (Function.update P.middle P.p a) x) ≤
      (1-t)*Real.log (value F (Function.update P.first P.p a) x) +
      t*Real.log (value F (Function.update P.last P.p a) x) := by
  apply hi _ _ _ _ _ P.rest _ P.count
  · intro i h
    by_cases hp : i = P.p
    · subst i; simp [wireDist, wire_self]
    simpa [hp] using P.fixed i h hp
  intro i
  by_cases hp : i = P.p
  · subst i; simp [wireDist, wire_self]
  simpa [hp] using P.valid i

def enlarge : Corners F t n where
  leg := P.leg ⊕ Bool
  p := .inl P.p
  first := withEnds P.first (P.first P.p) (P.last P.p)
  last := withEnds P.last (P.first P.p) (P.last P.p)
  middle := withEnds P.middle (P.first P.p) (P.last P.p)
  valid := by
    rintro (i|i)
    · exact P.valid i
    simp [withEnds, wireDist, wire_self]
  pos := P.pos
  rest := P.rest.image Sum.inl
  count := Finset.card_image_le.trans P.count
  fixed := by
    rintro (i|i) hi hp
    · exact P.fixed i (fun h => hi (Finset.mem_image_of_mem _ h)) (fun h => hp (congrArg _ h))
    simp [withEnds, wireDist, wire_self]

theorem firstOther_enlarge : P.enlarge.firstOther = withEnds P.firstOther (P.first P.p) (P.last P.p) := by
  funext i
  rcases i with i|i
  · by_cases he : i = P.p
    · subst i; simp [firstOther, enlarge, withEnds]
    simp [firstOther, enlarge, withEnds, he]
  simp [firstOther, enlarge, withEnds]

theorem lastOther_enlarge : P.enlarge.lastOther = withEnds P.lastOther (P.first P.p) (P.last P.p) := by
  funext i
  rcases i with i|i
  · by_cases he : i = P.p
    · subst i; simp [lastOther, enlarge, withEnds]
    simp [lastOther, enlarge, withEnds, he]
  simp [lastOther, enlarge, withEnds]

end Corners

/-- The common scale absorbs the cost of all auxiliary wires. -/
def Rectangle (n : ℕ) (a b c d z : ℝ) : Prop :=
  ∃ (P : Corners F t n) (x : Tensor P.leg K) (w : ℝ), 0 < w ∧
    value F P.first x ≤ w * Real.exp a ∧ value F P.last x ≤ w * Real.exp b ∧
    value F P.firstOther x ≤ w * Real.exp c ∧ value F P.lastOther x ≤ w * Real.exp d ∧
    z = value F P.middle x / w

variable [Nonempty τ] {F t} {n : ℕ}

theorem Rectangle.powers (hf : MonotoneMap (· ≤ ·) F) (a b c d z)
    (h : Rectangle F t n a b c d z) (m : ℕ) : Rectangle F t n (m*a) (m*b) (m*c) (m*d) (z^m) := by
  obtain ⟨P, x, w, hw, ha, hb, hc, hd, rfl⟩ := h
  have hbnd (g : P.leg → τ) (l : ℝ) (hl : value F g x ≤ w * Real.exp l) :
      value F g (x^m) ≤ w^m * Real.exp (m*l) := by
    rw [value_pow, Real.exp_nat_mul, ←mul_pow]
    exact pow_le_pow_left₀ (value_nonneg F hf g x) hl _
  exact ⟨P, x^m, w^m, pow_pos hw m, hbnd _ _ ha, hbnd _ _ hb, hbnd _ _ hc, hbnd _ _ hd,
    by rw [div_pow, value_pow]⟩

end
end ZilberPink.Spectrum.Tensor

/-!
## Eliminating the two mixed endpoint costs

The first two parameters bound the costs at the desired endpoints,
the next two bound the costs at the opposite corners of a rectangle.
A split halves the excess of the mixed costs. Taking powers removes
the fixed loss in the number of terms at each finite depth.
-/

namespace ZilberPink.Spectrum

variable (V : ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (t : ℝ)

private noncomputable def meanBound (t a b c d : ℝ) (k : ℕ) : ℝ :=
  (1-t)*a + t*b + t*(1-t)*(c+d-a-b)/2^k

theorem paired_cost
    (base : ∀ a b c d z, V a b c d z →
      z ≤ Real.exp ((1-t)*a + t*b + t*(1-t)*(c+d-a-b)))
    (split : ∀ a b c d z, V a b c d z → ∀ e, ∃ y y',
      V a b c (b+e) y ∧ V a b (a-e) d y' ∧ z ≤ y+y')
    (powers : ∀ a b c d z, V a b c d z → ∀ n : ℕ, V (n*a) (n*b) (n*c) (n*d) (z^n))
    {a b c d z : ℝ} (hz : V a b c d z) : z ≤ Real.exp ((1-t)*a + t*b) := by
  have step (k : ℕ) (a b c d z : ℝ) (h : V a b c d z) :
      z ≤ 2^k * Real.exp (meanBound t a b c d k) := by
    induction k generalizing a b c d z with
    | zero => simpa [meanBound] using base _ _ _ _ _ h
    | succ k ih =>
      let e := (a+d-b-c)/2
      obtain ⟨y, y', hy, hy', hb⟩ := split _ _ _ _ _ h e
      refine (hb.trans (add_le_add (ih _ _ _ _ _ hy) (ih _ _ _ _ _ hy'))).trans_eq ?_
      have h₁ : meanBound t a b c (b+e) k = meanBound t a b c d (k+1) := by
        simp only [meanBound, e, pow_succ, div_eq_mul_inv, mul_inv_rev]
        ring
      have h₂ : meanBound t a b (a-e) d k = meanBound t a b c d (k+1) := by
        simp only [meanBound, e, pow_succ, div_eq_mul_inv, mul_inv_rev]
        ring
      rw [h₁, h₂, pow_succ]
      ring
  by_contra! hh
  have hp := (Real.exp_pos _).trans hh
  have hgap : 0 < Real.log z - ((1-t)*a + t*b) := sub_pos.mpr ((Real.lt_log_iff_exp_lt hp).mpr hh)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t*(1-t)*(c+d-a-b)/(Real.log z - ((1-t)*a+t*b)))
    (show (1:ℝ)<2 by norm_num)
  have hl : meanBound t a b c d k < Real.log z := by
    unfold meanBound
    rw [div_lt_iff₀ hgap] at hk
    have hu := (div_lt_iff₀ (by positivity : (0:ℝ)<2^k)).mpr (hk.trans_eq (mul_comm _ _))
    linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((2:ℝ)^k)
    ((one_lt_div (Real.exp_pos _)).mpr ((Real.lt_log_iff_exp_lt hp).mp hl))
  have hc := step k _ _ _ _ _ (powers _ _ _ _ _ hz n)
  rw [show meanBound t (n*a) (n*b) (n*c) (n*d) k = n * meanBound t a b c d k by unfold meanBound; ring,
    Real.exp_nat_mul] at hc
  rw [div_pow, lt_div_iff₀ (by positivity)] at hn
  exact hn.not_ge hc

end ZilberPink.Spectrum

/-! ## Convexity with one additional moving leg -/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {τ : Type} {K : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ] [Field K]
  {F : Tensor τ K →+* ℝ} (hf : MonotoneMap (· ≤ ·) F) {t : ℝ} {n : ℕ}
include hf

private theorem Rectangle.base (ht : 0 ≤ t) (ht' : t ≤ 1) (hi : ConvexAt F t n)
    (a b c d z : ℝ) (h : Rectangle F t n a b c d z) :
    z ≤ Real.exp ((1-t)*a + t*b + t*(1-t)*(c+d-a-b)) := by
  obtain ⟨P, x, w, hw, ha, hb, hc, hd, rfl⟩ := h
  by_cases h0 : x = 0
  · rw [h0, value_zero, zero_div]; exact (Real.exp_pos _).le
  have he (g : P.leg → τ) (e : ℝ) (h : value F g x ≤ w * Real.exp e) :
      Real.log (value F g x) ≤ Real.log w + e := by
    rw [← Real.log_exp e, ← Real.log_mul hw.ne' (Real.exp_ne_zero _)]
    exact Real.log_le_log (value_pos F hf g h0) h
  have H (u v x y : ℝ) (h₁ : u ≤ x) (h₂ : v ≤ y) :
      (1-t)*u+t*v ≤ (1-t)*x+t*y :=
    add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left h₂ ht)
  have hl := P.fixed_index hi (P.first P.p) x
  have hr := P.fixed_index hi (P.last P.p) x
  rw [Function.update_eq_self] at hl hr
  have hl' := hl.trans (H _ _ _ _ (he _ _ ha) (he _ _ hd))
  have hr' := hr.trans (H _ _ _ _ (he _ _ hc) (he _ _ hb))
  have hm := one_convex F hf x P.middle P.p _ _ t (P.valid P.p).1 (P.valid P.p).2
  have hmid := hm.trans (H _ _ _ _ hl' hr')
  rw [div_le_iff₀ hw, ← Real.exp_log hw, ← Real.exp_add, ← Real.log_le_iff_le_exp (value_pos F hf _ h0)]
  refine hmid.trans_eq ?_
  ring

private theorem Rectangle.split (a b c d z : ℝ) (h : Rectangle F t n a b c d z) (e : ℝ) :
    ∃ y y', Rectangle F t n a b c (b+e) y ∧ Rectangle F t n a b (a-e) d y' ∧ z ≤ y+y' := by
  obtain ⟨P, x, w, hw, ha, hb, hc, hd, rfl⟩ := h
  let A := P.first P.p
  let B := P.last P.p
  obtain ⟨u, v, r, hr, h⟩ := split_value F hf x P.p A B P.pos e
  have hl {g : P.leg → τ} {l : ℝ} (hg : g P.p = A ∨ g P.p = B) (hx : value F g x ≤ w*Real.exp l) :
      value F (withEnds g A B) u ≤ w*r*Real.exp l ∧ value F (withEnds g A B) v ≤ w*r*Real.exp l := by
    have he : value F g x * r ≤ w*r*Real.exp l := by
      rw [mul_right_comm w]; exact mul_le_mul_of_nonneg_right hx hr.le
    obtain ⟨h₁, h₂⟩ := (h g).2.1 hg
    exact ⟨h₁.trans he, h₂.trans he⟩
  have hg : P.firstOther P.p = B := Function.update_self ..
  have hh : P.lastOther P.p = A := Function.update_self ..
  have hf' := hl (.inl rfl) ha
  have hk := hl (.inr rfl) hb
  have hj := mul_pos hw hr
  refine ⟨value F P.enlarge.middle u / (w*r), value F P.enlarge.middle v / (w*r),
    ⟨P.enlarge, u, w*r, hj, hf'.1, hk.1, ?_, ?_, rfl⟩, ⟨P.enlarge, v, w*r, hj, hf'.2, hk.2, ?_, ?_, rfl⟩, ?_⟩
  · rw [P.firstOther_enlarge]
    exact (hl (.inr hg) hc).1
  · rw [P.lastOther_enlarge]
    have hs := ((h P.lastOther).2.2 0 (by simp [hh, wireDist, wire_self]) (by simp [hh])).1
    have he : Function.update P.lastOther P.p B = P.last := by simp [Corners.lastOther, B]
    rw [he, sub_zero, one_mul] at hs
    refine hs.trans ?_
    rw [Real.exp_add, ←mul_assoc, mul_right_comm w]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hr.le) (Real.exp_pos _).le
  · rw [P.firstOther_enlarge]
    have hs := ((h P.firstOther).2.2 1 (by simp [hg]) (by simp [hg, wireDist, wire_self])).2
    have he : Function.update P.firstOther P.p A = P.first := by simp [Corners.firstOther, A]
    rw [he, neg_one_mul] at hs
    refine hs.trans ?_
    rw [sub_eq_add_neg, Real.exp_add, ←mul_assoc, mul_right_comm w]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hr.le) (Real.exp_pos _).le
  · rw [P.lastOther_enlarge]
    exact (hl (.inl hh) hd).2
  rw [← add_div, le_div_iff₀ hj, ← mul_assoc, div_mul_cancel₀ _ hw.ne']
  exact (h P.middle).1

theorem Corners.joint (hi : ConvexAt F t n) (ht : 0 ≤ t) (ht' : t ≤ 1) (P : Corners F t n)
    (x : Tensor P.leg K) :
    Real.log (value F P.middle x) ≤ (1-t)*Real.log (value F P.first x) +
      t*Real.log (value F P.last x) := by
  by_cases h : x = 0
  · simp [h]
  have hv (g : P.leg → τ) : value F g x ≤ 1 * Real.exp (Real.log (value F g x)) := by
    rw [one_mul, Real.exp_log (value_pos F hf _ h)]
  have hs : Rectangle F t n (Real.log (value F P.first x)) (Real.log (value F P.last x))
      (Real.log (value F P.firstOther x)) (Real.log (value F P.lastOther x)) (value F P.middle x) :=
    ⟨P, x, 1, zero_lt_one, hv _, hv _, hv _, hv _, by simp⟩
  apply (Real.log_le_iff_le_exp (value_pos F hf _ h)).mpr
  exact paired_cost _ t (Rectangle.base hf ht ht' hi) (Rectangle.split hf) (Rectangle.powers hf) hs

end
end ZilberPink.Spectrum.Tensor

/-!
## Joint convexity at a common fraction

Freeze one leg. The induction hypothesis controls the two
placements of all remaining legs. The split removes the costs
of the two mixed endpoint choices.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι τ : Type} {K : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype τ] [DecidableEq τ] [Field K]
  (F : Tensor τ K →+* ℝ) (hf : MonotoneMap (· ≤ ·) F) (t : ℝ)
include hf

theorem log_value_eq (x : Tensor ι K) {g h : ι → τ} (he : ∀ i, wireDist F (g i) (h i) = 0) :
    Real.log (value F g x) = Real.log (value F h x) := by
  refine Quotient.inductionOn x fun T => ?_
  have ha := log_transport F hf T g h
  simp only [he, zero_mul, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at ha
  exact ha

private theorem no_moves (x : Tensor ι K) {g h z : ι → τ} (hc : Between F t g h z)
    (he : ∀ i, wireDist F (g i) (h i) = 0) :
    Real.log (value F z x) ≤ (1-t)*Real.log (value F g x) + t*Real.log (value F h x) := by
  have hl (i) : wireDist F (g i) (z i) = 0 := by rw [(hc i).1, he, mul_zero]
  rw [←log_value_eq F hf x he, ←log_value_eq F hf x hl]
  exact le_of_eq (by ring)

variable [Nonempty ι] [Nonempty τ]

private theorem convex_at (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) : ConvexAt F t n := by
  induction n with
  | zero =>
    intro I _ _ _ x g h z s hc hs he
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hs)] at he
    exact no_moves F hf t x hc (fun i => he i (by simp))
  | succ n ih =>
    intro I _ _ _ x g h z s hc hs he
    by_cases hn : ∀ i, wireDist F (g i) (h i) = 0
    · exact no_moves F hf t x hc hn
    push Not at hn
    obtain ⟨p, hp⟩ := hn
    have hm : p ∈ s := by by_contra hl; exact hp (he _ hl)
    let c : Corners F t n := {
      leg := I, p := p, first := g, last := h, middle := z,
      valid := hc, pos := lt_of_le_of_ne (wireDist_laws F hf (g p) (h p) (h p)).1 hp.symm,
      rest := s.erase p, count := by rw [Finset.card_erase_of_mem hm]; omega,
      fixed := fun i hi hpi => he i (fun h => hi (Finset.mem_erase.mpr ⟨hpi, h⟩)) }
    exact Corners.joint hf ih ht ht' c x

theorem joint_convex (ht : 0 ≤ t) (ht' : t ≤ 1) (x : Tensor ι K) (g h z : ι → τ)
    (h₁ : ∀ i, wireDist F (g i) (z i) = t * wireDist F (g i) (h i))
    (h₂ : ∀ i, wireDist F (z i) (h i) = (1-t) * wireDist F (g i) (h i)) :
    Real.log (value F z x) ≤ (1-t)*Real.log (value F g x) + t*Real.log (value F h x) :=
  convex_at F hf t ht ht' _ _ x g h z Finset.univ (fun i => ⟨h₁ i, h₂ i⟩) le_rfl (by simp)

/-- Log-convexity for the binary wire gives joint convexity of
distance, where the interpolating sites already exist. -/
theorem wire_convex (ht : 0 ≤ t) (ht' : t ≤ 1) {a b c d y z : τ}
    (h₁ : wireDist F a y = t * wireDist F a b) (h₂ : wireDist F y b = (1-t)*wireDist F a b)
    (h₃ : wireDist F c z = t * wireDist F c d) (h₄ : wireDist F z d = (1-t)*wireDist F c d) :
    wireDist F y z ≤ (1-t)*wireDist F a c + t*wireDist F b d := by
  let g := fun p q (i : Bool) => if i then q else (p:τ)
  have hl := joint_convex F hf t ht ht' (2 : Tensor Bool K) (g a c) (g b d) (g y z)
    (by rintro (_|_); exact h₁; exact h₃) (by rintro (_|_); exact h₂; exact h₄)
  simp only [value, g, place_binary] at hl
  unfold wireDist
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hl (Real.log_pos (by norm_num)).le

end
end ZilberPink.Spectrum.Tensor

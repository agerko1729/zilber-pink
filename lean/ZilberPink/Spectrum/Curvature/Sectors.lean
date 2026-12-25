import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import ZilberPink.Spectrum.Curvature.Norms

/-!
# Interpolation and linear separation of rays

All statements allow zero distances. This permits taking a
limit of rescaled metrics before passing to a separated space.
-/

namespace ZilberPink.Spectrum.Curvature
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

def Splits (t : ℝ) (a b z : X) : Prop :=
  dist a z = t * dist a b ∧ dist z b = (1-t) * dist a b

def Along (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (a b : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ z, Splits t a b z

def Busemann (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ a b c d y z : X,
    Splits t a b y → Splits t c d z → dist y z ≤ (1-t)*dist a c + t*dist b d

def Ray (a : ℝ → X) (v : ℝ) : Prop :=
  ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → dist (a s) (a t) = |s-t| * v

abbrev Point := ℝ × ℝ

def Q (p : Point) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2

def mix (t : ℝ) (p q : Point) := (1-t) • p + t • q

def Affine (H : Point → X) : Prop :=
  ∀ p q, Q p → Q q → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Splits t (H p) (H q) (H (mix t p q))

end
end ZilberPink.Spectrum.Curvature

/-!
## Two rays with linear separation span an affine sector

Interpolate at constant coordinate sum. Convexity bounds both
distances of an interpolated point to the boundary rays. Their
sum saturates the triangle inequality, determining the point
up to zero distance.
-/

namespace ZilberPink.Spectrum.Curvature
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

theorem Q.mix {p q : Point} (hp : Q p) (hq : Q q) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Q (mix t p q) :=
  ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hp.1) (mul_nonneg ht hq.1),
   add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hp.2) (mul_nonneg ht hq.2)⟩

private theorem splits_of_le {x y z : X} {t : ℝ}
    (hx : dist x z ≤ t * dist x y) (hy : dist z y ≤ (1-t) * dist x y) : Splits t x y z := by
  constructor <;> linarith only [hx, hy, dist_triangle x z y]

theorem Ray.splits {a : ℝ → X} {A r s t : ℝ} (h : Ray a A) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hu : t ≤ 1) : Splits t (a r) (a s) (a ((1-t)*r+t*s)) := by
  have hm := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hr) (mul_nonneg ht hs)
  rw [Splits, h _ _ hr hm, h _ _ hm hs, h _ _ hr hs,
    show r-((1-t)*r+t*s) = t*(r-s) by ring, show (1-t)*r+t*s-s = (1-t)*(r-s) by ring,
    abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr hu)]
  constructor <;> ring

private theorem weights {p : Point} (hp : Q p) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t*(p.1+p.2) = p.2 ∧ (1-t)*(p.1+p.2) = p.1 := by
  rcases (add_nonneg hp.1 hp.2).eq_or_lt with hz | hz
  · exact ⟨0, le_rfl, zero_le_one, by linarith [hp.1, hp.2], by linarith [hp.1, hp.2]⟩
  have he := div_mul_cancel₀ p.2 hz.ne'
  exact ⟨_, div_nonneg hp.2 hz.le, (div_le_one hz).mpr (le_add_of_nonneg_left hp.1),
    he, by rw [sub_mul, one_mul, he, add_sub_cancel_right]⟩

theorem affine_sector (hb : Busemann X) (hi : Along X) {a b : ℝ → X} {A B c : ℝ}
    (h₁ : Ray a A) (h₂ : Ray b B) (h : ∀ t : ℝ, 0 ≤ t → dist (a t) (b t) = t*c) :
    ∃ H : Point → X, Affine H ∧
      (∀ t : ℝ, 0 ≤ t → dist (H (t, 0)) (a t) = 0) ∧
      (∀ t : ℝ, 0 ≤ t → dist (H (0, t)) (b t) = 0) := by
  let R := fun p : Point => p.1+p.2
  have sizes (p : Point) (hp : Q p) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t * dist (a (R p)) (b (R p)) = p.2*c ∧ (1-t)*dist (a (R p)) (b (R p)) = p.1*c := by
    obtain ⟨t, ht, hu, hl, hr⟩ := weights hp
    rw [h _ (add_nonneg hp.1 hp.2)]
    exact ⟨t, ht, hu, by rw [←mul_assoc, hl], by rw [←mul_assoc, hr]⟩
  have ex (p : Point) : ∃ z, Q p → dist (a (R p)) z = p.2*c ∧ dist z (b (R p)) = p.1*c := by
    by_cases hp : Q p
    · obtain ⟨t, ht, hu, hl, hr⟩ := sizes p hp
      obtain ⟨z, hz⟩ := hi (a (R p)) (b (R p)) t ht hu
      exact ⟨z, fun _ => ⟨hz.1.trans hl, hz.2.trans hr⟩⟩
    exact ⟨a 0, fun e => (hp e).elim⟩
  choose H hH using ex
  refine ⟨H, ?_, ?_, ?_⟩
  · intro p q hp hq t ht hu
    let m := mix t p q
    have hm := hp.mix hq ht hu
    obtain ⟨z, hz⟩ := hi (H p) (H q) t ht hu
    have hr : R m = (1-t)*R p + t*R q := by
      change (1-t)*p.1+t*q.1+((1-t)*p.2+t*q.2) = _
      dsimp only [R]; ring
    have hs {v : ℝ → X} {V : ℝ} (hv : Ray v V) : Splits t (v (R p)) (v (R q)) (v (R m)) := by
      rw [hr]
      exact hv.splits (add_nonneg hp.1 hp.2) (add_nonneg hq.1 hq.2) ht hu
    have ha := hb t ht hu _ _ _ _ _ _ (hs h₁) hz
    have hd := hb t ht hu _ _ _ _ _ _ hz (hs h₂)
    rw [(hH p hp).1, (hH q hq).1, ←mul_assoc, ←mul_assoc, ←add_mul] at ha
    rw [(hH p hp).2, (hH q hq).2, ←mul_assoc, ←mul_assoc, ←add_mul] at hd
    obtain ⟨u, hu₁, hu₂, hl, hr⟩ := sizes m hm
    have he := hb u hu₁ hu₂ _ _ _ _ _ _
      (splits_of_le (ha.trans_eq hl.symm) (hd.trans_eq hr.symm))
      (show Splits u _ _ (H m) from ⟨(hH m hm).1.trans hl.symm, (hH m hm).2.trans hr.symm⟩)
    simp only [dist_self, mul_zero, add_zero] at he
    apply splits_of_le
    · exact (dist_triangle (H p) z (H m)).trans (by linarith only [hz.1, he])
    exact (dist_triangle (H m) z (H q)).trans (by rw [dist_comm (H m) z]; linarith only [hz.2, he])
  · intro t ht
    rw [dist_comm]
    simpa [R] using (hH (t, 0) ⟨ht, le_rfl⟩).1
  intro t ht
  simpa [R] using (hH (0, t) ⟨le_rfl, ht⟩).2

end
end ZilberPink.Spectrum.Curvature

/-!
## Translation of chords in an affine quadrant

Move the starting point of a short chord by interpolation with
a fixed site. Convexity bounds the cost of the shifted chord
in terms of the original one. Affinity cancels the change of
length. Boundary chords follow by a common small translation.
-/

namespace ZilberPink.Spectrum.Curvature
noncomputable section

theorem Q.add {p q} (hp : Q p) (hq : Q q) : Q (p+q) :=
  ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2 hq.2⟩

def inside (p : Point) : Prop := 0 < p.1 ∧ 0 < p.2

theorem inside.closed {p} (hp : inside p) : Q p := ⟨hp.1.le, hp.2.le⟩

private theorem rebase {p r} (hp : inside p) (hr : Q r) :
    ∃ (t : ℝ) (z : Point), 0 < t ∧ t ≤ 1 ∧ Q z ∧ mix t z r = p := by
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min (show (0:ℝ)<1 by norm_num)
    (lt_min (div_pos hp.1 (add_pos_of_pos_of_nonneg zero_lt_one hr.1))
            (div_pos hp.2 (add_pos_of_pos_of_nonneg zero_lt_one hr.2))))
  rw [lt_min_iff, lt_min_iff] at ht'
  have h₀ := sub_pos.mpr ht'.1
  have h (a b : ℝ) (hb : 0 ≤ b) (hab : t < a / (1+b)) : 0 ≤ (1-t)⁻¹*(a-t*b) := by
    rw [lt_div_iff₀ (by linarith)] at hab
    exact mul_nonneg (inv_nonneg.mpr h₀.le) (by linarith)
  refine ⟨t, (1-t)⁻¹ • (p-t • r), ht, ht'.1.le, ⟨h _ _ hr.1 ht'.2.1, h _ _ hr.2 ht'.2.2⟩, ?_⟩
  rw [mix, smul_smul, mul_inv_cancel₀ h₀.ne', one_smul, sub_add_cancel]

variable {X : Type*} [PseudoMetricSpace X] {H : Point → X} (hf : Affine H) (hb : Busemann X)
include hf hb

private theorem interior_le {p q r s : Point} (hp : inside p) (hq : Q q) (hr : Q r) (hs : Q s)
    (he : q-p = s-r) : dist (H p) (H q) ≤ dist (H r) (H s) := by
  obtain ⟨t, z, ht, hu, hz, hp'⟩ := rebase hp hr
  have hx : mix t z s = mix t p q := by
    calc
      _ = mix t z r + t • (s-r) := by unfold mix; module
      _ = p + t • (q-p) := by rw [hp', he]
      _ = _ := by unfold mix; module
  have h := hb t ht.le hu _ _ _ _ _ _ (hf z r hz hr t ht.le hu) (hf z s hz hs t ht.le hu)
  rw [hp', hx, dist_self, mul_zero, zero_add, (hf p q hp.closed hq t ht.le hu).1] at h
  exact le_of_mul_le_mul_left h ht

private theorem chord_le {p q r s : Point} (hp : Q p) (hq : Q q) (hr : Q r) (hs : Q s)
    (he : q-p = s-r) : dist (H p) (H q) ≤ dist (H r) (H s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let u : Point := (1, 1)
  have hu : Q u := ⟨zero_le_one, zero_le_one⟩
  let L (p) := dist (H p) (H (p+u))
  have hl : 0 < 1 + L p + L q := by unfold L; positivity
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1) (div_pos hε hl))
  rw [lt_min_iff, lt_div_iff₀ hl] at ht'
  let w (x) := x + t • u
  have hw (x) (hx : Q x) : inside (w x) :=
    ⟨add_pos_of_nonneg_of_pos hx.1 (mul_pos ht zero_lt_one),
     add_pos_of_nonneg_of_pos hx.2 (mul_pos ht zero_lt_one)⟩
  have hd (x) (hx : Q x) : dist (H x) (H (w x)) = t * L x := by
    rw [show w x = mix t x (x+u) by unfold w mix; module]
    exact (hf _ _ hx (hx.add hu) t ht.le ht'.1.le).1
  have eq : w q - w p = s-r := (by unfold w; rw [add_sub_add_right_eq_sub, he])
  have H₁ := interior_le hf hb (hw p hp) (hw q hq).closed hr hs eq
  have H₂ := dist_triangle4 (H p) (H (w p)) (H (w q)) (H q)
  rw [dist_comm (H (w q)) (H q), hd p hp, hd q hq] at H₂
  linarith only [ht, ht'.2, H₁, H₂]

theorem chord_eq {p q r s : Point} (hp : Q p) (hq : Q q) (hr : Q r) (hs : Q s)
    (he : q-p = s-r) : dist (H p) (H q) = dist (H r) (H s) :=
  le_antisymm (chord_le hf hb hp hq hr hs he) (chord_le hf hb hr hs hp hq he.symm)

end
end ZilberPink.Spectrum.Curvature

/-!
## Extending the distances of an affine quadrant

The length of a chord depends only on its displacement. Every
finite configuration of points translates into the quadrant, so
the triangle and crossing inequalities hold on the whole plane.
-/

namespace ZilberPink.Spectrum.Curvature
noncomputable section
variable {X : Type*} [PseudoMetricSpace X] {H : Point → X}

private theorem difference (v : Point) : ∃ p q, Q p ∧ Q q ∧ p-q = v := by
  let q : Point := (|v.1|, |v.2|)
  refine ⟨v+q, q, ?_, ⟨abs_nonneg _, abs_nonneg _⟩, add_sub_cancel_right _ _⟩
  exact ⟨neg_le_iff_add_nonneg'.mp (neg_le_abs _), neg_le_iff_add_nonneg'.mp (neg_le_abs _)⟩

private theorem finite_chords {N : Point → ℝ}
    (he : ∀ p q, Q p → Q q → N (p-q) = dist (H p) (H q)) (s : Finset Point) :
    ∃ f : Point → X, ∀ p ∈ s, ∀ q ∈ s, N (p-q) = dist (f p) (f q) := by
  obtain ⟨r, hr⟩ := s.bddBelow
  have h (p : Point) (hp : p ∈ s) : Q (p-r) :=
    ⟨sub_nonneg.mpr (hr hp).1, sub_nonneg.mpr (hr hp).2⟩
  refine ⟨fun p => H (p-r), fun p hp q hq => ?_⟩
  rw [← he _ _ (h p hp) (h q hq), sub_sub_sub_cancel_right]

private theorem homogeneous (hf : Affine H) {N : Point → ℝ}
    (he : ∀ p q, Q p → Q q → N (p-q) = dist (H p) (H q)) (t : ℝ) (v : Point) :
    N (t • v) = |t| * N v := by
  have opp (w : Point) : N (-w) = N w := by
    obtain ⟨p, q, hp, hq, rfl⟩ := difference w
    rw [neg_sub, he _ _ hp hq, he _ _ hq hp, dist_comm]
  have small (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (w : Point) : N (u • w) = u * N w := by
    obtain ⟨p, q, hp, hq, rfl⟩ := difference w
    rw [show u • (p-q) = p - mix u p q by unfold mix; module,
      he _ _ hp (hp.mix hq hu hu'), he _ _ hp hq]
    exact (hf p q hp hq u hu hu').1
  have pos (u : ℝ) (hu : 0 ≤ u) : N (u • v) = u * N v := by
    rcases le_total u 1 with hu' | hu'
    · exact small u hu hu' v
    have hn := (zero_lt_one.trans_le hu').ne'
    have h := small u⁻¹ (inv_nonneg.mpr hu) (inv_le_one_of_one_le₀ hu') (u • v)
    rw [inv_smul_smul₀ hn] at h
    rw [h, mul_inv_cancel_left₀ hn]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, pos _ ht]
  rw [abs_of_nonpos ht, ← pos _ (neg_nonneg.mpr ht), neg_smul, opp]

private theorem continuity {N : Point → ℝ}
    (he : ∀ p q, Q p → Q q → N (p-q) = dist (H p) (H q))
    (hn : ∀ v, 0 ≤ N v) (hh : ∀ (t : ℝ) v, N (t • v) = |t| * N v)
    (ht : ∀ v w, N (v+w) ≤ N v + N w) : Continuous N := by
  let C : NNReal := ⟨N (1, 0) + N (0, 1), add_nonneg (hn _) (hn _)⟩
  have hd (v : Point) : N v ≤ C * ‖v‖ := by
    have hl := ht (v.1 • (1, 0)) (v.2 • (0, 1))
    rw [show v.1 • (1, 0) + v.2 • (0, 1) = v by ext <;> simp, hh, hh] at hl
    apply hl.trans
    change _ ≤ (N (1, 0) + N (0, 1)) * ‖v‖
    rw [mul_comm _ ‖v‖, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le v) (hn _))
      (mul_le_mul_of_nonneg_right (norm_snd_le v) (hn _))
  refine (LipschitzWith.of_dist_le_mul (K := C) ?_).continuous
  intro v w
  rw [Real.dist_eq, dist_eq_norm]
  apply le_trans _ (hd (v-w))
  obtain ⟨f, hf⟩ := finite_chords he {v, w, 0}
  simpa (disch := simp) only [← hf, sub_zero] using abs_dist_sub_le (f v) (f w) (f 0)

theorem sector_norm (hf : Affine H) (hb : Busemann X) (hx : Crosses (dist : X → X → ℝ)) :
    ∃ N : Point → ℝ, Continuous N ∧ (∀ v, 0 ≤ N v) ∧
      (∀ (t : ℝ) v, N (t • v) = |t| * N v) ∧ (∀ v w, N (v+w) ≤ N v + N w) ∧
      Crosses (fun x y => N (x-y)) ∧ (∀ p q, Q p → Q q → N (p-q) = dist (H p) (H q)) := by
  choose a b ha hb' hab using difference
  let N (v : Point) := dist (H (a v)) (H (b v))
  have he (p q : Point) (hp : Q p) (hq : Q q) : N (p-q) = dist (H p) (H q) :=
    chord_eq hf hb (ha _) (hb' _) hp hq (by rw [← neg_sub, hab, neg_sub])
  have hn (v : Point) : 0 ≤ N v := dist_nonneg
  have hh := homogeneous hf he
  have ht (v w : Point) : N (v+w) ≤ N v + N w := by
    obtain ⟨f, h⟩ := finite_chords he {v, 0, -w}
    simpa (disch := simp) only [← h, sub_neg_eq_add, sub_zero, zero_add]
      using dist_triangle (f v) (f 0) (f (-w))
  refine ⟨N, continuity he hn hh ht, hn, hh, ht, ?_, he⟩
  intro t u δ ht₀ hu hδ p q r s a₁ a₂ b₁ b₂
  obtain ⟨f, h⟩ := finite_chords he {p, q, r, s, a₁, a₂, b₁, b₂}
  simpa (disch := simp) only [via, ← h] using
    hx t u δ ht₀ hu hδ (f p) (f q) (f r) (f s) (f a₁) (f a₂) (f b₁) (f b₂)

end
end ZilberPink.Spectrum.Curvature

/-!
## Squared distances along a sector

Only integer multiples on one ray are needed for the midpoint
comparison. This avoids choosing an angle or dividing by the
speed of a possibly constant ray.
-/

namespace ZilberPink.Spectrum.Curvature
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

private theorem zero_change {x y u v : X} (h : dist x u = 0) (h' : dist y v = 0) :
    dist x y = dist u v := by
  have hl := dist_triangle4 x u v y
  have hr := dist_triangle4 u x y v
  rw [dist_comm v y, h, h'] at hl
  rw [dist_comm u x, h, h'] at hr
  linarith

variable {a b : ℝ → X} {A B : ℝ}

private theorem rays_of_form (ha : Ray a A) (hb : Ray b B)
    {H : Point → X} (hl : ∀ t : ℝ, 0 ≤ t → dist (H (t, 0)) (a t) = 0)
    (hr : ∀ t : ℝ, 0 ≤ t → dist (H (0, t)) (b t) = 0)
    (N : Point → ℝ) (h : ∀ p q, Q p → Q q → N (p-q) = dist (H p) (H q))
    (hd : ∀ (n : ℕ) (v w : Point), N ((n:ℝ) • v - w)^2 =
      ((n:ℝ)^2-n)*N v^2 + (1-(n:ℝ))*N w^2 + n*N (v-w)^2) (n : ℕ) :
    dist (a n) (b 1)^2 = ((n:ℝ)^2-n)*A^2 + (1-(n:ℝ))*B^2 + n*dist (a 1) (b 1)^2 := by
  let v : Point := (1, 0)
  let w : Point := (0, 1)
  have hx : Q v := ⟨zero_le_one, le_rfl⟩
  have hy : Q w := ⟨le_rfl, zero_le_one⟩
  have h0 : Q 0 := ⟨le_rfl, le_rfl⟩
  have hv : N v = A := by
    rw [← sub_zero v, h v 0 hx h0]
    change dist (H (1, 0)) (H (0, 0)) = A
    rw [zero_change (hl 1 zero_le_one) (hl 0 le_rfl),
      ha 1 0 zero_le_one le_rfl]
    simp
  have hw : N w = B := by
    rw [← sub_zero w, h w 0 hy h0]
    change dist (H (0, 1)) (H (0, 0)) = B
    rw [zero_change (hr 1 zero_le_one) (hr 0 le_rfl),
      hb 1 0 zero_le_one le_rfl]
    simp
  have hz (r : ℝ) (hg : 0 ≤ r) : N (r • v - w) = dist (a r) (b 1) := by
    have he : r • v = (r, 0) := by ext <;> simp [v]
    rw [he, h (r, 0) w ⟨hg, le_rfl⟩ hy]
    exact zero_change (hl r hg) (hr 1 zero_le_one)
  have he := hz 1 zero_le_one
  rw [one_smul] at he
  simpa only [he, hv, hw, hz n (Nat.cast_nonneg _)] using hd n v w

theorem ray_law (hc : Busemann X) (hi : Along X) (hx : Crosses (dist : X → X → ℝ))
    (ha : Ray a A) (hb : Ray b B)
    (he : ∀ t : ℝ, 0 ≤ t → dist (a t) (b t) = t*dist (a 1) (b 1)) (n : ℕ) :
    dist (a n) (b 1)^2 = ((n:ℝ)^2-n)*A^2 + (1-(n:ℝ))*B^2 + n*dist (a 1) (b 1)^2 := by
  obtain ⟨H, h, hl, hr⟩ := affine_sector hc hi ha hb he
  obtain ⟨N, hc', hn, hh, ht, hx', hd⟩ := sector_norm h hc hx
  exact rays_of_form ha hb hl hr N hd (quadratic_nat N hc' hn hh ht hx') n

end
end ZilberPink.Spectrum.Curvature

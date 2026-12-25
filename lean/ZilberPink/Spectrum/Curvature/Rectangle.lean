import ZilberPink.Spectrum.Hadamard

/-!
# Chords of a flat rectangle in a CAT(0) space

When the six distances between corners agree with a Euclidean
rectangle, so do all chords between opposite sides. Applying
squared convexity along two diagonals gives the lower bounds.
-/

namespace ZilberPink.Spectrum.Curvature
variable {X : Type} [MetricSpace X]

structure Rect (a b c d : X) (A B : ℝ) : Prop where
  ab : dist a b ^2 = A
  bc : dist b c ^2 = B
  cd : dist c d ^2 = A
  da : dist d a ^2 = B
  ac : dist a c ^2 = A+B
  bd : dist b d ^2 = A+B

private theorem weighted_quad (hc : CAT0 X) (a b c d : X) {w x y z : ℝ}
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : w+y = x+z) (hpos : 0 < w+y) :
    w*y*dist a c ^2 + x*z*dist b d ^2 ≤
      w*x*dist a b ^2 + x*y*dist b c ^2 + y*z*dist c d ^2 + z*w*dist d a ^2 := by
  let t := y/(w+y)
  let u := z/(w+y)
  have ht : t ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hy hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  have hu : u ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hz hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  obtain ⟨p, hp⟩ := hc.1.along a c t ht.1 ht.2
  obtain ⟨q, hq⟩ := hc.1.along b d u hu.1 hu.2
  have hb := mul_le_mul_of_nonneg_left (hc.2 a c b p t ht hp) (sub_nonneg.mpr hu.2)
  have hd := mul_le_mul_of_nonneg_left (hc.2 a c d p t ht hp) hu.1
  have hh := (sq_nonneg _).trans (hc.2 b d p q u hu hq)
  rw [dist_comm b p, dist_comm b a] at hb
  rw [dist_comm d p, dist_comm d c] at hd
  have h : t*(1-t)*dist a c ^2 + u*(1-u)*dist b d ^2 ≤
      (1-t)*(1-u)*dist a b ^2 + (1-u)*t*dist b c ^2 +
        t*u*dist c d ^2 + u*(1-t)*dist d a ^2 := by linarith only [hb, hd, hh]
  have h₁ : 1-t = w/(w+y) := by unfold t; field_simp; ring
  have h₂ : 1-u = x/(w+y) := by unfold u; field_simp; linarith
  rw [h₁, h₂] at h
  unfold t u at h
  field_simp at h
  linarith only [h]

variable {a b c d p q : X} {A B s t : ℝ}

private theorem deficit (hc : CAT0 X) (R : Rect a b c d A B)
    (hs : 0 ≤ s) (hp : Splits s a b p) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (s+ε)*((1-s)^2*A+B-dist p c ^2) ≤ s*(s^2*A+B-dist p d ^2) + ε^2*(A+B) := by
  have h := weighted_quad hc a p c d (sub_nonneg.mpr hε') zero_le_one
    (add_nonneg hs hε) hs (by ring) (by linarith)
  rw [R.ac, hp.1, mul_pow, R.ab, R.cd, R.da] at h
  linarith only [h]

theorem rect_side (hc : CAT0 X) (R : Rect a b c d A B)
    (hs : s ∈ Set.Icc 0 1) (hp : Splits s a b p) :
    dist p c ^2 = (1-s)^2*A+B ∧ dist p d ^2 = s^2*A+B := by
  rcases hs.2.eq_or_lt with rfl | hs'
  · have h : p = b := dist_eq_zero.mp (by simpa using hp.2)
    simp [h, R.bc, R.bd]
  let x := (1-s)^2*A+B-dist p c ^2
  let y := s^2*A+B-dist p d ^2
  have hy : 0 ≤ y := by
    have h := hc.2 a b d p s hs hp
    rw [dist_comm d p, R.da, dist_comm d b, R.bd, R.ab] at h
    unfold y
    linarith only [h]
  have hyx : y ≤ x := by
    have R' : Rect b a d c A B :=
      ⟨by rw [dist_comm, R.ab], by rw [dist_comm, R.da], by rw [dist_comm, R.cd],
       by rw [dist_comm, R.bc], R.bd, R.ac⟩
    have hp' : Splits (1-s) b a p := by
      rw [Splits, dist_comm b p, dist_comm p a, dist_comm b a, hp.1, hp.2, sub_sub_cancel]
      exact ⟨rfl, rfl⟩
    have h := deficit hc R' (sub_nonneg.mpr hs.2) hp' le_rfl zero_le_one
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hs')
    simpa [x, y] using h
  have hx : x ≤ 0 := by
    by_contra! hpos
    have hh : 0 < 1+(A+B) := by rw [← R.ac]; positivity
    obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min zero_lt_one (div_pos hpos hh))
    rw [lt_min_iff, lt_div_iff₀ hh] at hε'
    have hlt : ε*(A+B) < x := by linarith only [hε, hε'.2]
    have h := deficit hc R hs.1 hp hε.le hε'.1.le
    change (s+ε)*x ≤ s*y + ε^2*(A+B) at h
    linarith only [h, mul_le_mul_of_nonneg_left hyx hs.1, mul_lt_mul_of_pos_left hlt hε]
  unfold x y at *
  constructor <;> linarith only [hy, hyx, hx]

theorem rect_cross (hc : CAT0 X) (R : Rect a b c d A B)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (hp : Splits s a b p) (hq : Splits t d c q) :
    dist p q ^2 = (s-t)^2*A+B := by
  obtain ⟨hpc, hpd⟩ := rect_side hc R hs hp
  have R' : Rect d c b a A B :=
    ⟨by rw [dist_comm, R.cd], by rw [dist_comm, R.bc], by rw [dist_comm, R.ab],
     by rw [dist_comm, R.da], by rw [dist_comm, R.bd], by rw [dist_comm, R.ac]⟩
  have haq := (rect_side hc R' ht hq).2
  rw [dist_comm q a] at haq
  rcases hs.1.eq_or_lt with rfl | hs'
  · have h : a = p := dist_eq_zero.mp (by simpa using hp.1)
    simpa [← h] using haq
  rcases ht.1.eq_or_lt with rfl | ht'
  · have h : d = q := dist_eq_zero.mp (by simpa using hq.1)
    simpa [← h] using hpd
  apply le_antisymm
  · have h := hc.2 d c p q t ht hq
    rw [hpd, hpc, R'.ab] at h
    linarith only [h]
  have h := weighted_quad hc a p q d ht'.le ht'.le hs'.le hs'.le rfl (add_pos ht' hs')
  rw [haq, hpd, hp.1, dist_comm q d, hq.1, mul_pow, mul_pow, R.ab, R'.ab, R.da] at h
  apply le_of_mul_le_mul_left _ (mul_pos ht' hs')
  linarith only [h]

end ZilberPink.Spectrum.Curvature

/-!
## Filling a unit square

Any two vertical chords form opposite sides of a smaller
rectangle. The distances across that rectangle determine all
distances in the filled square.
-/

namespace ZilberPink.Spectrum.Curvature
variable {X : Type} [MetricSpace X]

private theorem segment (h : Geodesic X) (x y : X) :
    ∃ g : ℝ → X, (∀ s ∈ Set.Icc (0:ℝ) 1, Splits s x y (g s)) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
        dist (g s) (g t)^2 = (s-t)^2 * dist x y^2 := by
  obtain ⟨g, hg, he, hh⟩ := h x y
  refine ⟨g, fun s hs => ⟨?_, ?_⟩, fun s hs t ht => ?_⟩
  · simpa [hg, abs_of_nonneg hs.1] using hh 0 (by simp) s hs
  · simpa [he, abs_of_nonpos (sub_nonpos.mpr hs.2)] using hh s hs 1 (by simp)
  rw [hh s hs t ht, mul_pow, sq_abs]

theorem fill_square (hc : CAT0 X) {a b c d : X} (R : Rect a b c d 1 1) :
    ∃ H : ℝ → ℝ → X, H 0 0 = a ∧ H 1 0 = b ∧ H 1 1 = c ∧ H 0 1 = d ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1,
        dist (H s t) (H r u)^2 = (s-r)^2+(t-u)^2 := by
  obtain ⟨p, hp, dp⟩ := segment hc.1 a b
  obtain ⟨q, hq, dq⟩ := segment hc.1 d c
  choose H hH _ using fun s => segment hc.1 (p s) (q s)
  have cross (s r : ℝ) (hs : s ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) :
      dist (p s) (q r)^2 = (s-r)^2+1 := by
    rw [rect_cross hc R hs hr (hp s hs) (hq r hr), mul_one]
  have start {x y z : X} (h : Splits 0 x y z) : z = x := by simpa [eq_comm] using h.1
  have stop {x y z : X} (h : Splits 1 x y z) : z = y := by simpa using h.2
  have h₀ : (0:ℝ) ∈ Set.Icc 0 1 := by simp
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := by simp
  refine ⟨H, (start (hH 0 0 h₀)).trans (start (hp 0 h₀)),
    (start (hH 1 0 h₀)).trans (stop (hp 1 h₁)),
    (stop (hH 1 1 h₁)).trans (stop (hq 1 h₁)),
    (stop (hH 0 1 h₁)).trans (start (hq 0 h₀)),
    fun s hs t ht r hr u hu => ?_⟩
  have h : Rect (p s) (q s) (q r) (p r) 1 ((s-r)^2) := by
    constructor
    · rw [cross s s hs hs]; ring
    · rw [dq s hs r hr, dist_comm d c, R.cd, mul_one]
    · rw [dist_comm, cross r r hr hr]; ring
    · rw [dist_comm, dp s hs r hr, R.ab, mul_one]
    · rw [cross s r hs hr, add_comm]
    · rw [dist_comm, cross r s hr hs]; ring
  rw [rect_cross hc h ht hu (hH s t ht) (hH r u hu), mul_one, add_comm]

end ZilberPink.Spectrum.Curvature

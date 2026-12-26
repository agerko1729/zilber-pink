import ZilberPink.Spectrum.Boundary.Approximation
import Mathlib.Topology.UrysohnsLemma
import ZilberPink.Spectrum.Normalization
import ZilberPink.Spectrum.Duality

/-!
# Selecting two tests with a common denominator on the tensor spectrum

The cutoff and margins are those in OpenAI, *Adelic comparison
for tensors and Hodge filtrations*, §A5. W is the reference width
on the retained legs.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {S : Type*} [CommSemiring S] {R : S → S → Prop}

private theorem unit_pow (h : Bounded R) {a : S} (ha : R 1 a) (n : ℕ) : R 1 (a^n) := by
  simpa only [one_pow] using h.pow ha n

private theorem unit_mul (h : Bounded R) {a b : S} (ha : R 1 a) (hb : R 1 b) : R 1 (a*b) := by
  simpa only [one_mul] using h.mul₂ ha hb

private theorem value_pos (f : spectrum R) {a : S} (ha : R 1 a) : 0 < f.val a := by
  obtain ⟨g, hg, he⟩ := f.property
  rw [← he]
  exact zero_lt_one.trans_le (by simpa using hg _ _ ha)

private theorem log_power_mul (f : spectrum R) {a b : S} (ha : R 1 a) (hb : R 1 b) (i j : ℕ) :
    Real.log (f.val (a^i*b^j)) = (i:ℝ)*Real.log (f.val a) + (j:ℝ)*Real.log (f.val b) := by
  have pa := value_pos f ha
  have pb := value_pos f hb
  obtain ⟨g, _, he⟩ := f.property
  rw [← he] at pa pb ⊢
  rw [map_mul, map_pow, map_pow, Real.log_mul (pow_ne_zero _ pa.ne') (pow_ne_zero _ pb.ne'),
    Real.log_pow, Real.log_pow]

private theorem pair_approx (h : Bounded R)
    {u v : spectrum R → ℝ} (hu : Continuous u) (hv : Continuous v)
    {W : ℝ} (hW : 0 < W) :
    ∃ C D Y : S, ∃ m : ℕ, R 1 C ∧ R 1 D ∧ R 1 Y ∧ 0 < m ∧ ∀ f : spectrum R,
      |W*(Real.log (f.val D) - Real.log (f.val C))/(m:ℝ) - u f| < 1/4 ∧
      |W*(Real.log (f.val Y) - Real.log (f.val C))/(m:ℝ) - v f| < 1/4 := by
  have he : 0 < (1/4:ℝ)/W := by positivity
  obtain ⟨a, b, i, ha, hb, hi, hv₁⟩ := h.log_approx _ (hu.div_const W) _ he
  obtain ⟨c, d, j, hc, hd, hj, hv₂⟩ := h.log_approx _ (hv.div_const W) _ he
  refine ⟨b^j*d^i, a^j*d^i, b^j*c^i, i*j,
    unit_mul h (unit_pow h hb _) (unit_pow h hd _),
    unit_mul h (unit_pow h ha _) (unit_pow h hd _),
    unit_mul h (unit_pow h hb _) (unit_pow h hc _), Nat.mul_pos hi hj, fun f => ?_⟩
  have scale (s t : ℝ) (ht : |s-t/W| < (1/4:ℝ)/W) : |W*s-t| < 1/4 := by
    rw [show W*s-t = (s-t/W)*W by field_simp, abs_mul, abs_of_pos hW]
    exact (lt_div_iff₀ hW).mp ht
  have pi : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  have pj : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  rw [Nat.cast_mul, log_power_mul f hb hd, log_power_mul f ha hd, log_power_mul f hb hc]
  constructor
  · convert scale _ _ (hv₁ f) using 1
    congr 2
    field_simp
    ring
  · convert scale _ _ (hv₂ f) using 1
    congr 2
    field_simp
    ring

/-- Logarithmic margins at normalized spectral points of the retained legs. -/
structure BoundaryTest (f₀ : spectrum R) (U : Set (spectrum R)) (W N M : ℝ) where
  C : S
  D : S
  Y : S
  m : ℕ
  C_one : R 1 C
  D_one : R 1 D
  Y_one : R 1 Y
  m_pos : 0 < m
  reference : f₀.val Y < f₀.val D
  demand : ∀ f : spectrum R, W*(Real.log (f.val D) - Real.log (f.val C)) < (m:ℝ)*(N-1)
  supply : ∀ f : spectrum R, (m:ℝ)*(N-10) < W*(Real.log (f.val Y) - Real.log (f.val C))
  outside : ∀ f ∉ U, Real.log (f.val D) < Real.log (f.val C) ∧
      (m:ℝ)*M < W*(Real.log (f.val Y) - Real.log (f.val C))

theorem Bounded.boundaryTest (h : Bounded R) (f₀ : spectrum R)
    {U : Set (spectrum R)} (hU : IsOpen U) (hf : f₀ ∈ U)
    {W N M : ℝ} (hW : 0 < W) (hN : 2 < N) (hM : N < M) :
    Nonempty (BoundaryTest f₀ U W N M) := by
  letI : CompactSpace (spectrum R) := isCompact_iff_compactSpace.mp h.compact_spectrum
  obtain ⟨t, hz, ho, ht⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    (isClosed_singleton (x := f₀)) (Set.disjoint_singleton_right.mpr (by simpa using hf))
  let u (x : spectrum R) := -1 + t x * (N-1)
  let v (x : spectrum R) := (M+1) - t x * (M+6-N)
  have hu : Continuous u := continuous_const.add (t.continuous.mul continuous_const)
  have hv : Continuous v := continuous_const.sub (t.continuous.mul continuous_const)
  obtain ⟨C, D, Y, m, hc, hd, hy, hm, hxy⟩ := pair_approx h hu hv hW
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  let Δ (f : spectrum R) (A : S) := W*(Real.log (f.val A)-Real.log (f.val C))/(m:ℝ)
  have dx (f : spectrum R) : |Δ f D - u f| < 1/4 := (hxy f).1
  have yx (f : spectrum R) : |Δ f Y - v f| < 1/4 := (hxy f).2
  refine ⟨⟨C, D, Y, m, hc, hd, hy, hm, ?_, ?_, ?_, ?_⟩⟩
  · have h₀ : t f₀ = 1 := ho (Set.mem_singleton f₀)
    have l := (abs_lt.mp (dx f₀)).1
    have r := (abs_lt.mp (yx f₀)).2
    simp only [u, v, h₀, one_mul] at l r
    have e : Δ f₀ Y < Δ f₀ D := by linarith only [l, r]
    have a := (div_lt_div_iff_of_pos_right hp).mp e
    have b := (mul_lt_mul_iff_right₀ hW).mp a
    exact (Real.log_lt_log_iff (value_pos f₀ hy) (value_pos f₀ hd)).mp (by linarith only [b])
  · intro f
    have a := (abs_lt.mp (dx f)).2
    have b := mul_le_mul_of_nonneg_right (ht f).2 (by linarith : 0 ≤ N-1)
    change Δ f D - (-1+t f*(N-1)) < 1/4 at a
    have c : Δ f D < N-1 := by linarith only [a, b]
    simpa only [mul_comm (N-1)] using (div_lt_iff₀ hp).mp c
  · intro f
    have a := (abs_lt.mp (yx f)).1
    have b := mul_le_mul_of_nonneg_right (ht f).2 (by linarith : 0 ≤ M+6-N)
    change -(1/4) < Δ f Y - ((M+1)-t f*(M+6-N)) at a
    have c : N-10 < Δ f Y := by linarith only [a, b]
    simpa only [mul_comm (N-10)] using (lt_div_iff₀ hp).mp c
  · intro f hfu
    have h₀ : t f = 0 := hz hfu
    have l := (abs_lt.mp (dx f)).2
    have r := (abs_lt.mp (yx f)).1
    simp only [u, v, h₀, zero_mul] at l r
    have a : Δ f D < 0 := by linarith only [l]
    have b : M < Δ f Y := by linarith only [r]
    refine ⟨?_, by simpa only [mul_comm M] using (lt_div_iff₀ hp).mp b⟩
    have e := (div_lt_iff₀ hp).mp a
    rw [zero_mul] at e
    exact sub_neg.mp ((mul_neg_iff.mp e).resolve_right (fun he => hW.not_gt he.1)).2

end
end ZilberPink.Spectrum

/-!
## Extracting the retained tensor

The lower estimate must hold at every modular extension. For the
strict comparison of outputs one only needs an upper estimate at
each ordinary spectral point on the retained legs. No lower
estimate is required when the retained width collapses.
-/

namespace ZilberPink.Spectrum.BoundaryTest
open Tensor
noncomputable section
variable {ι τ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Fintype τ] [DecidableEq τ] [Nontrivial τ] [Field K] [NumberField K]
local notation "B" => Tensor ι K
local notation "T" => Tensor τ K
variable {f₀ : spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop)}
    {U : Set (spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop))} {W N M : ℝ} (s : BoundaryTest f₀ U W N M)

/-- One set of tests works for any number and placement of additional sites. -/
theorem extract (hW : 0 < W) (φ : ι → τ) (G : T) (hG : G ≠ 0) (J : ℕ)
    (lower : ∀ f : T →+* ℝ, MonotoneMap blocked f → ∀ g ∈ U,
      let w := width f (Finset.univ.image φ)
      0 < w → (∀ a : B, Real.log (f (place φ a)) = w * Real.log (g.val a)) →
      w * J * (N-1) ≤ W * Real.log (f G)) :
    blocked (place φ s.D ^ J) (G ^ s.m * place φ s.C ^ J) := by
  apply Tensor.blocked_iff.mpr
  intro f hf
  have ord : MonotoneMap (· ≤ ·) f := fun _ _ ha => hf _ _ (blocked_of_le ha)
  obtain ⟨g, hg, he⟩ := normalize_placement φ f ord
  let p : spectrum ((· ≤ ·) : B → B → Prop) := ⟨g, g, hg, rfl⟩
  let w := width f (Finset.univ.image φ)
  have hw : 0 ≤ w := width_nonneg f ord _
  have hlg := log_nonneg f ord G
  have pos {a : B} (ha : 1 ≤ a) : 0 < f (place φ a) :=
    zero_lt_one.trans_le (by simpa only [place_one, map_one] using ord _ _ (place_mono φ ha))
  have cd := pos s.C_one
  have dd := pos s.D_one
  have gd : 0 < f G := zero_lt_one.trans_le (by simpa using ord _ _ (bounded.one hG))
  rw [map_mul, map_pow, map_pow, map_pow]
  apply (Real.log_le_log_iff (pow_pos dd _) (mul_pos (pow_pos gd _) (pow_pos cd _))).mp
  rw [Real.log_mul (pow_ne_zero _ gd.ne') (pow_ne_zero _ cd.ne'), Real.log_pow, Real.log_pow,
      Real.log_pow, he, he]
  change (J:ℝ)*(w*Real.log (g s.D)) ≤ (s.m:ℝ)*Real.log (f G) + J*(w*Real.log (g s.C))
  have hM : 0 ≤ (s.m:ℝ)*Real.log (f G) := mul_nonneg (Nat.cast_nonneg _) hlg
  rcases hw.eq_or_lt with hzero | hpos
  · simpa only [← hzero, zero_mul, mul_zero, add_zero] using hM
  by_cases hp : p ∈ U
  · have hl : w * J * (N-1) ≤ W * Real.log (f G) := lower f hf p hp hpos he
    have hb : W*(Real.log (g s.D) - Real.log (g s.C)) ≤ (s.m:ℝ)*(N-1) := (s.demand p).le
    apply (mul_le_mul_iff_right₀ hW).mp
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) s.m),
      mul_le_mul_of_nonneg_left hb (mul_nonneg hpos.le (Nat.cast_nonneg (α := ℝ) J))]
  have hdc : Real.log (g s.D) ≤ Real.log (g s.C) := (s.outside p hp).1.le
  linarith only [mul_le_mul_of_nonneg_left hdc (mul_nonneg hpos.le (Nat.cast_nonneg (α := ℝ) J)), hM]

omit [NumberField K] in
/-- Zero output needs no logarithmic estimate. -/
theorem compare (hW : 0 < W) (A : B) (n : ℕ) (hn : 0 < n)
    (near : ∀ p ∈ U, A ≠ 0 →
      W * Real.log (p.val A) ≤ n * (W * Real.log (p.val s.C) + (s.m:ℝ)*(N-10)))
    (far : ∀ p ∉ U, A ≠ 0 →
      W * Real.log (p.val A) ≤ n * (W * Real.log (p.val s.C) + (s.m:ℝ)*M))
    (f : B →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) : f A < f (s.Y^n) := by
  let p : spectrum ((· ≤ ·) : B → B → Prop) := ⟨f, f, hf, rfl⟩
  have hp : 0 < f s.Y := zero_lt_one.trans_le (by simpa using hf _ _ s.Y_one)
  rw [map_pow]
  by_cases ha : A = 0
  · rw [ha, map_zero]
    exact pow_pos hp _
  have hA : 0 < f A := zero_lt_one.trans_le (by simpa using hf _ _ (bounded.one ha))
  apply (Real.log_lt_log_iff hA (pow_pos hp _)).mp
  rw [Real.log_pow]
  apply (mul_lt_mul_iff_right₀ hW).mp
  have mono (b : ℝ) (hb : W * Real.log (p.val A) ≤ n * (W * Real.log (p.val s.C) + s.m * b))
      (hz : (s.m:ℝ)*b < W*(Real.log (p.val s.Y)-Real.log (p.val s.C))) :
      W * Real.log (f A) < W * (n * Real.log (f s.Y)) := by
    change W * Real.log (p.val A) < W * (n * Real.log (p.val s.Y))
    linarith only [hb, mul_lt_mul_of_pos_left hz (Nat.cast_pos.mpr hn : 0 < (n:ℝ))]
  by_cases h : p ∈ U
  · exact mono _ (near p h ha) (s.supply p)
  exact mono _ (far p h ha) (s.outside p h).2

end
end ZilberPink.Spectrum.BoundaryTest

/-!
## Strict comparison of weighted products

The linear penalty on each closure can be negative. Its sum
has the required sign on any list of nonnegative total weight.
-/

namespace ZilberPink.Spectrum.BoundaryTest
open Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field K]
local notation "B" => Tensor ι K
variable {f₀ : spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop)}
    {U : Set (spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop))}
    {W N M : ℝ} (s : BoundaryTest f₀ U W N M)
variable {σ : Type*} (A : σ → Tensor ι K) (l : σ → ℕ) (w : σ → ℚ)

private theorem additive_upper {S : Type*} [CommSemiring S] {R : S → S → Prop}
    (b : Bounded R) (A : σ → S) (l : σ → ℕ) (w : σ → ℚ) (p : spectrum R)
    {a g : ℝ} (hg : 0 ≤ g)
    (h : ∀ i, A i ≠ 0 → W * Real.log (p.val (A i)) ≤ (l i:ℝ)*a - g*(w i:ℝ))
    (t : Multiset σ) (ht : 0 ≤ (t.map w).sum) (hz : (t.map A).prod ≠ 0) :
    W * Real.log (p.val (t.map A).prod) ≤ ((t.map l).sum : ℝ)*a := by
  have upper (v : Multiset σ) (hv : (v.map A).prod ≠ 0) :
      W * Real.log (p.val (v.map A).prod) ≤ ((v.map l).sum : ℝ)*a - g*((v.map w).sum:ℝ) := by
    rcases p with ⟨_, f, hf, rfl⟩
    have hp (a : S) (ha : a ≠ 0) : f a ≠ 0 :=
      (zero_lt_one.trans_le (by simpa using hf _ _ (b.one ha)) : 0 < f a).ne'
    change W * Real.log (f (v.map A).prod) ≤ _
    induction v using Multiset.induction_on with
    | empty => simp
    | cons x v ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Nat.cast_add,
        Rat.cast_add] at hv ⊢
      have hx : A x ≠ 0 := fun hh => hv (by rw [hh, zero_mul])
      have hd : (v.map A).prod ≠ 0 := fun hh => hv (by rw [hh, mul_zero])
      rw [map_mul, Real.log_mul (hp _ hx) (hp _ hd)]
      have hs : W * Real.log (f (A x)) ≤ (l x:ℝ)*a - g*(w x:ℝ) := h x hx
      linarith only [hs, ih hd]
  exact (upper t hz).trans (sub_le_self _ (mul_nonneg hg (Rat.cast_nonneg.mpr ht)))

/-- The window and its complement use different estimates. Only
the first requires the lower bound on total weight. -/
theorem strict_products (hW : 0 < W) {J : ℕ} (hJ : 0 < J) (hl : ∀ i, 0 < l i)
    (near : ∀ p ∈ U, ∃ g : ℝ, 0 ≤ g ∧ ∀ i, A i ≠ 0 →
      W * Real.log (p.val (A i)) ≤ (l i : ℝ) * (J * (W * Real.log (p.val s.C) + s.m*(N-10))) -
        g*(w i:ℝ))
    (far : ∀ p ∉ U, ∀ i, A i ≠ 0 →
      W * Real.log (p.val (A i)) ≤ (l i : ℝ) * (J * (W * Real.log (p.val s.C) + s.m*M)))
    (v : Multiset σ) (hv : v ≠ 0) (hw : 0 ≤ (v.map w).sum)
    (f : B →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) :
    f (v.map A).prod < f ((s.Y^J) ^ (v.map l).sum) := by
  have ht : 0 < (v.map l).sum := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hv
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hx
    simpa only [Multiset.map_cons, Multiset.sum_cons] using Nat.add_pos_left (hl x) _
  rw [← pow_mul]
  refine s.compare hW _ _ (Nat.mul_pos hJ ht) ?_ ?_ f hf
  · intro p hp ha
    obtain ⟨g,hg,he⟩ := near p hp
    rw [Nat.cast_mul, mul_comm (J:ℝ), mul_assoc]
    exact additive_upper Tensor.bounded A l w p hg he v hw ha
  · intro p hp ha
    rw [Nat.cast_mul, mul_comm (J:ℝ), mul_assoc]
    refine additive_upper (a := J * (W * Real.log (p.val s.C) + s.m*M))
      (W := W) (R := (· ≤ ·)) (S := B) Tensor.bounded A l w p (le_refl (0:ℝ)) ?_ v hw ha
    intro i hi
    rw [zero_mul, sub_zero]
    exact far p hp i hi

end
end ZilberPink.Spectrum.BoundaryTest

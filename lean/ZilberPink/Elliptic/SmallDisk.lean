import ZilberPink.Elliptic.Resultant
import ZilberPink.FineRootHeight
import ZilberPink.LineApproxPoint
import ZilberPink.RatioLogFormat

/-!
# Arithmetic size of a repeated root

Degree plus logarithmic Mahler measure is additive. Each
irreducible factor contributes at most one copy of a root.
The size available per copy bounds its degree, denominator
and all conjugates.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial Separation
noncomputable section

variable {p : Polynomial ℤ} {β : ℂ}

private theorem degree_pos_of_count (hm : 0 < (poly p).roots.count β) : 0 < p.natDegree :=
  hm.trans_le ((Multiset.count_le_card _ _).trans ((card_roots' _).trans_eq (degree_poly p)))

/-- Among the factors with this root, at least one has size
at most the total size divided by the multiplicity. -/
theorem small_factor_of_count (hp : p ≠ 0) (hm : 0 < (poly p).roots.count β) :
    ∃ f : Polynomial ℤ, Irreducible f ∧ f ∣ p ∧ (poly f).IsRoot β ∧
      ((poly p).roots.count β:ℝ) * size f ≤ size p := by
  revert hp hm
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit p hu =>
    intro _ hm
    exact ((degree_pos_of_count hm).ne' (natDegree_eq_zero_of_isUnit hu)).elim
  | mul q f hq hf ih =>
    intro _ hm
    have he : (poly (f*q)).roots.count β = (poly f).roots.count β + (poly q).roots.count β := by
      rw [poly,Polynomial.map_mul,roots_mul (mul_ne_zero (poly_ne hf.ne_zero) (poly_ne hq)),Multiset.count_add]
    rw [he] at hm
    rw [he,size_mul hf.ne_zero hq]
    by_cases hf₀ : (poly f).roots.count β = 0
    · obtain ⟨g,hg,hd,hr,hb⟩ := ih hq (by omega)
      rw [hf₀,zero_add]
      exact ⟨g,hg,hd.trans (dvd_mul_left ..),hr,hb.trans (le_add_of_nonneg_left (size_nonneg hf.ne_zero))⟩
    have hpos := Nat.pos_of_ne_zero hf₀
    have hmem := Multiset.count_pos.mp hpos
    have hroot := (mem_roots (poly_ne hf.ne_zero)).mp hmem
    have hs := nodup_roots (poly_separable hf (degree_pos_of_count hpos).ne')
    rw [Multiset.count_eq_one_of_mem hs hmem]
    by_cases hq₀ : (poly q).roots.count β = 0
    · simp only [hq₀,add_zero,Nat.cast_one,one_mul]
      exact ⟨f,hf,dvd_mul_right ..,hroot,le_add_of_nonneg_right (size_nonneg hq)⟩
    obtain ⟨g,hg,hd,hr,hb⟩ := ih hq (Nat.pos_of_ne_zero hq₀)
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rcases le_total (size f) (size g) with h | h
    · exact ⟨f,hf,dvd_mul_right ..,hroot,add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans hb)⟩
    exact ⟨g,hg,hd.trans (dvd_mul_left ..),hr,add_le_add h hb⟩

private theorem scaled_height {K : CoeffField} [NumberField K] {x : K} {h : ℕ}
    (hx : HeightLE x h) : RatioLog.Scaled x (2*(h*Module.finrank ℚ K)) := by
  let n := h*Module.finrank ℚ K
  have he : Height.mulHeight₁ x ≤ (2:ℝ)^n := HeightLE.iff_mulHeight.mp hx
  obtain ⟨a,ha,hb,hi⟩ := ProjectiveHeight.exists_denominator x
  have hc := hb.trans he
  have hd : a ≤ 2^n := by exact_mod_cast hc
  refine ⟨a,ha,hd.trans (Nat.pow_le_pow_right (by decide) (by omega)),hi,fun σ => ?_⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,show 2*(h*Module.finrank ℚ K) = n+n by omega,pow_add]
  exact mul_le_mul hc ((HeightBox.norm_embedding_le_mulHeight₁ σ x).trans he) (norm_nonneg _) (by positivity)

/-- The degree is at most d. A positive denominator and the absolute
values of the conjugates it clears are at most 2^d. -/
theorem bounded_irreducible_root (hp : Irreducible p) (hr : (poly p).IsRoot β) :
    ∃ d : ℕ, RatioLog.Bounded β d d ∧ (d:ℝ) ≤ 4 * Module.finrank ℚ Gaussian.field * size p := by
  have hm := Multiset.count_pos.mpr ((mem_roots (poly_ne hp.ne_zero)).mpr hr)
  obtain ⟨d,h,hc,hd⟩ := arithmeticCost_root (m:=1) hp (degree_pos_of_count hm).ne' hr
  obtain ⟨K,hK,_,hz,hdeg,hh⟩ := hc
  let x : K := ⟨β,hz 0⟩
  have hx := scaled_height (hh K le_rfl (fun _ => x) rfl 0)
  let k := 2*d*(1+h)
  have hd' : Module.finrank ℚ K ≤ k := hdeg.trans (by unfold k; nlinarith)
  have hs : 2*(h*Module.finrank ℚ K) ≤ k := by
    unfold k
    nlinarith only [Nat.mul_le_mul_left h hdeg,Nat.zero_le d]
  refine ⟨k,⟨K,hK,x,rfl,hd',hx.mono hs⟩,?_⟩
  simp only [k,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  linarith only [hd]

theorem bounded_repeated_root (hp : p ≠ 0) (hm : 0 < (poly p).roots.count β) :
    ∃ d : ℕ, RatioLog.Bounded β d d ∧
      ((poly p).roots.count β:ℝ) * d ≤ 4 * Module.finrank ℚ Gaussian.field * size p := by
  obtain ⟨f,hf,_,hr,h⟩ := small_factor_of_count hp hm
  obtain ⟨d,hd,hb⟩ := bounded_irreducible_root hf hr
  refine ⟨d,hd,(mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end
end ZilberPink.Precision.LineApprox

/-!
## An algebraic approximation with cost independent of the vanishing order
-/

namespace ZilberPink.Precision.LineApprox.RootCluster

open Real
noncomputable section

/-- Both the polynomial size and its logarithmic smallness on a disk
may be proportional to `H`. The degree and logarithmic size of the
resulting approximant are bounded independently of `H`. -/
theorem bounded_of_small_disk {p : Polynomial ℤ} (hp : p ≠ 0) {t : ℂ} {B H R : ℝ}
    (hB : 0 < B) (hH : 0 < H) (hR : 524288*B^3 < R) (hsize : size p ≤ B*H)
    (h : ∀ z : ℂ, ‖z-t‖ ≤ exp (-(128*R)) → ‖(poly p).eval z‖ ≤ exp (-(R*H))) :
    ∃ (β : ℂ) (d : ℕ), ‖β-t‖ ≤ exp (-(R/(2*B))) ∧ RatioLog.Bounded β d d ∧
      (d:ℝ) ≤ 2048 * Module.finrank ℚ Gaussian.field * B := by
  have hr : 0 < R := lt_trans (by positivity) hR
  have hd := (degree_le_size hp).trans hsize
  have hm : (p.natDegree:ℝ) * (R/(2*B)) + 2*(H/512)*(128*R) ≤ R*H := by
    calc
      _ ≤ (B*H) * (R/(2*B)) + 2*(H/512)*(128*R) := by gcongr
      _ = _ := by field_simp; ring
  have hc : (p.natDegree:ℝ) * size p < (H/512)^2*(R/(2*B)) := by
    calc
      _ ≤ (B*H)*(B*H) := mul_le_mul hd hsize (size_nonneg hp) (by positivity)
      _ = (H/512)^2 * ((524288*B^3)/(2*B)) := by field_simp; ring
      _ < _ := by gcongr
  obtain ⟨β,hβ,he⟩ := multiplicity_of_small_disk hp (by positivity) (by positivity) (by positivity) h hm hc
  have he' : 0 < (poly p).roots.count β := by
    exact_mod_cast (show (0:ℝ) < ((poly p).roots.count β : ℝ) from (by positivity : (0:ℝ) < H/512).trans he)
  obtain ⟨d,hb,hs⟩ := bounded_repeated_root hp he'
  refine ⟨β,d,hβ,hb,le_of_mul_le_mul_left ?_ (show 0 < H/512 by positivity)⟩
  calc
    _ ≤ ((poly p).roots.count β:ℝ) * (d:ℝ) := mul_le_mul_of_nonneg_right he.le (by positivity)
    _ ≤ 4 * Module.finrank ℚ Gaussian.field * size p := hs
    _ ≤ 4 * Module.finrank ℚ Gaussian.field * (B*H) := by gcongr
    _ = _ := by ring

end
end ZilberPink.Precision.LineApprox.RootCluster

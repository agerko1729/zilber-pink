import Mathlib.Analysis.Complex.Basic
import ZilberPink.Spectrum.Curvature.Rectangle

/-!
# Extending a Euclidean square to the plane

At scale n + 1 place each complex number near the center of
the square. Every fixed pair fits inside for all large n and
then has exactly its Euclidean distance in the rescaled metric.
-/

namespace ZilberPink.Spectrum.ModularFamily
open SpectralFamily
open Curvature Filter Set
noncomputable section
variable {X K : Type*} [PseudoMetricSpace X] [Field K] [NumberField K]

private def coord (n : ℕ) (x : ℝ) := 1/2 + x/((n:ℝ)+1)

private theorem eventually_coord (x : ℝ) : ∀ᶠ n in atTop, coord n x ∈ Icc 0 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2*|x|)
  filter_upwards [eventually_ge_atTop m] with n hn
  have h : |x/((n:ℝ)+1)| ≤ 1/2 := by
    have hp : 0 < (n:ℝ)+1 := by positivity
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith only [hm, show (m:ℝ) ≤ n from Nat.cast_le.mpr hn]
  unfold coord
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

theorem plane_of_square {W : Config X → ℝ} (F : ModularFamily K W) (hW : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b) (H : ℝ → ℝ → X)
    (he : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      dist (H s t) (H r u)^2 = (s-r)^2+(t-u)^2) :
    ∃ (V : Config ℂ → ℝ) (_G : ModularFamily K V),
      (∀ C, 0 ≤ V C) ∧ (∀ a b, V (Config.pair a b) = dist a b) := by
  classical
  let o := H (1/2) (1/2)
  let inside (z : ℂ) (n : ℕ) := coord n z.re ∈ Icc 0 1 ∧ coord n z.im ∈ Icc 0 1
  let sample (z : ℂ) (n : ℕ) := if inside z n then H (coord n z.re) (coord n z.im) else o
  have pair (z w : ℂ) (n : ℕ) (hz : inside z n) (hw : inside w n) :
      ((n:ℝ)+1) * dist (sample z n) (sample w n) = dist z w := by
    apply (sq_eq_sq₀ (by positivity) dist_nonneg).mp
    have h (x y : ℝ) : ((n:ℝ)+1)*(coord n x - coord n y) = x-y := by
      rw [coord, coord, add_sub_add_left_eq_sub, ←sub_div, mul_div_cancel₀ _ (by positivity)]
    rw [mul_pow, show sample z n = _ from if_pos hz, show sample w n = _ from if_pos hw,
      he _ hz.1 _ hz.2 _ hw.1 _ hw.2, mul_add, ←mul_pow, ←mul_pow, h, h, dist_eq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  let i (z : ℂ) : Blow o := ⟨sample z, dist z 0, by
    intro n
    by_cases hz : inside z n
    · have h₀ : inside 0 n := by norm_num [inside, coord]
      have hs : sample 0 n = o := by simp [sample, coord, o]
      rw [←hs, pair z 0 n hz h₀]
    rw [show sample z n = o from if_neg hz, dist_self, mul_zero]
    exact dist_nonneg⟩
  obtain ⟨V, G, hV, hp⟩ := blow_family o F hW hd
  refine ⟨V ∘ Config.move i, G.pull i, fun _ => hV _, fun z w => ?_⟩
  rw [Function.comp_apply, Config.move_pair]
  refine tendsto_nhds_unique (hp (i z) (i w)) (tendsto_const_nhds.congr' ?_)
  have hi (v : ℂ) : ∀ᶠ n in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), inside v n :=
    ((eventually_coord v.re).and (eventually_coord v.im)).filter_mono (Ultrafilter.of_le _)
  filter_upwards [hi z, hi w] with n hz hw
  exact (pair z w n hz hw).symm

end
end ZilberPink.Spectrum.ModularFamily

/-!
## Four terminals of a square

The six distances are those of a Euclidean unit square. The
spectral point has normalized width, so one positive scale
factor is allowed for the whole distance matrix.
-/

namespace ZilberPink.Spectrum
open Tensor Curvature
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

def corner : Fin 4 → ℂ := ![0, 1, 1+Complex.I, Complex.I]

/-- Realization of the square by a single modular spectral point. -/
def SquareTest : Prop :=
  ∃ (f : Tensor (Fin 4) K →+* ℝ) (r : ℝ), MonotoneMap blocked f ∧ 0 < r ∧
    ∀ i j, r * wireDist f i j = dist (corner i) (corner j)

/-- A full Euclidean plane of compatible modular evaluations. -/
def HasPlane : Prop :=
  ∃ (W : Config ℂ → ℝ) (_ : ModularFamily K W),
    (∀ C, 0 ≤ W C) ∧ ∀ x y, W (Config.pair x y) = dist x y

theorem plane_square (h : HasPlane K) : SquareTest K := by
  obtain ⟨W, F, hW, hd⟩ := h
  let C := Config.of corner
  have h₀ := F.pair_le C (hW C) (0:Fin 4) (1:Fin 4)
  rw [hd] at h₀
  change dist (0:ℂ) 1 ≤ W C at h₀
  exact ⟨F.eval C, W C, F.mono C, (dist_pos.mpr zero_ne_one).trans_le h₀,
    fun a b => (F.pair_width C a b).symm.trans (hd _ _)⟩

private theorem corners_injective : Function.Injective corner := by
  intro i j h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [corner] at hx <;> norm_num [corner] at hy)

theorem square_model (h : SquareTest K) :
    ∃ (Y : Type) (_ : MetricSpace Y) (W : Config Y → ℝ) (_ : ModularFamily K W)
      (i : Fin 4 → Y), (∀ C, 0 ≤ W C) ∧ (∀ a b, W (Config.pair a b) = dist a b) ∧
      CAT0 Y ∧ ∀ a b, dist (i a) (i b) = dist (corner a) (corner b) := by
  obtain ⟨f, r, hf, hr, hg⟩ := h
  obtain ⟨W, F, hW, hd, _⟩ := realize_family (mode := .modular) f hf id
  let A := SpectralFamily.scale F r
  letI := MetricSpace.induced corner corners_injective inferInstance
  have he (a b : Fin 4) : r * W (Config.pair a b) = dist a b := by
    rw [hd]
    exact hg a b
  obtain ⟨Y, m, _, V, G, i, hV, hg', hi, _, hc⟩ :=
    A.hadamard_extension (fun C => mul_nonneg hr.le (hW C).1) he
  letI := m
  exact ⟨Y, m, V, G, i, hV, hg', hc, hi.dist_eq⟩

end
end ZilberPink.Spectrum

/-!
## Approximation of the four distances along the sides and two diagonals

Transporting a shared label to one point bounds the scale by a
sum of scaled distances. With bounded scales the spectral distance
matrices form a compact set.
-/

namespace ZilberPink.Spectrum
open Tensor Set
noncomputable section

theorem Tensor.one_le_sum_wireDist {K : Type*} [Field K] {τ : Type} [Fintype τ] [DecidableEq τ]
    (f : Tensor τ K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) (o : τ) :
    1 ≤ ∑ i, wireDist f i o := by
  letI : Nonempty τ := ⟨o⟩
  have he := place_nat (fun _ : τ => o) f hf (by norm_num : 0 < 2)
  rw [Finset.image_const Finset.univ_nonempty, width_singleton, zero_mul] at he
  have ht := le_of_abs_le (log_transport f hf (Raw.diagonal 2 : Raw τ K) id (fun _ => o))
  rw [diagonal, he, place_id, map_natCast, sub_zero] at ht
  have hcard (i : τ) : Fintype.card ((Raw.diagonal 2 : Raw τ K).site i) = 2 := Fintype.card_fin 2
  simp only [id_eq, hcard, Nat.cast_ofNat, ←Finset.sum_mul] at ht
  exact le_of_mul_le_mul_right ((one_mul _).le.trans ht) (Real.log_pos (by norm_num))

variable (K : Type*) [Field K] [NumberField K]

theorem square_of_approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ (f : Tensor (Fin 4) K →+* ℝ) (r : ℝ),
      MonotoneMap blocked f ∧ 0 ≤ r ∧ ∀ i j, |r*wireDist f i j-dist (corner i) (corner j)| < ε) :
    SquareTest K := by
  let T := Tensor (Fin 4) K
  let d := fun i j => dist (corner i) (corner j)
  let A := spectrum (blocked : T → T → Prop) ×ˢ Icc 0 (∑ i, (d i 0 + 1))
  let D (v : (T → ℝ) × ℝ) (i j : Fin 4) := v.2 * (Real.log (max 1 (v.1 (wire i j))) / Real.log 2)
  have hc : Continuous D := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hg : Continuous (fun v : (T → ℝ) × ℝ => max 1 (v.1 (wire i j))) :=
      continuous_const.max ((continuous_apply _).comp continuous_fst)
    exact continuous_snd.mul ((hg.log (fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')).div_const _)
  have hd (f : T →+* ℝ) (hf : MonotoneMap blocked f) (r : ℝ) (i j : Fin 4) :
      D (⇑f, r) i j = r*wireDist f i j := by
    dsimp only [D, wireDist]
    rw [bounded_blocked.log_max_eq ⟨f, hf, rfl⟩]
  have ha : IsCompact A := bounded_blocked.compact_spectrum.prod isCompact_Icc
  have hm : d ∈ D '' A := by
    rw [←(ha.image hc).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f, r, hf, hr, he⟩ := h (min ε 1) (lt_min hε zero_lt_one)
    have hb : r ≤ ∑ i, (d i 0 + 1) := calc
      r = r * 1 := (mul_one r).symm
      _ ≤ r * ∑ i, wireDist f i 0 :=
        mul_le_mul_of_nonneg_left (one_le_sum_wireDist f (fun _ _ hx => hf _ _ (blocked_of_le hx)) 0) hr
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        exact sub_le_iff_le_add'.mp ((le_of_abs_le (he i 0).le).trans (min_le_right _ _))
    refine ⟨D (⇑f, r), ⟨(⇑f, r), ⟨⟨f, hf, rfl⟩, hr, hb⟩, rfl⟩, ?_⟩
    rw [dist_comm, dist_pi_lt_iff hε]
    intro i
    rw [dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq, hd f hf]
    exact (he i j).trans_le (min_le_left _ _)
  obtain ⟨⟨v, r⟩, ⟨⟨f, hf, rfl⟩, hr, _⟩, he⟩ := hm
  have hh i j := (hd f hf r i j).symm.trans (congrFun (congrFun he i) j)
  refine ⟨f, r, hf, lt_of_le_of_ne hr ?_, hh⟩
  intro h₀
  have h₁ := hh 0 1
  change r * _ = dist (0:ℂ) 1 at h₁
  rw [←h₀, zero_mul] at h₁
  exact (dist_pos.mpr zero_ne_one).ne h₁

end
end ZilberPink.Spectrum

/-! ## Transfer of approximate squares over the rationals -/

namespace ZilberPink.Spectrum
open Tensor Curvature
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

open scoped NumberField in
/-- Approximate square distances over the rationals suffice under
the unrestricted modular test on integral representatives. -/
theorem square_of_rational (h : ∀ ε : ℝ, 0 < ε →
    ∃ (f : Tensor (Fin 4) ℚ →+* ℝ) (r : ℝ),
      (∀ A B : Raw (Fin 4) ℚ, (∀ x, ∃ a : 𝓞 ℚ, A.val x = (a:ℚ)) →
        (∀ x, ∃ a : 𝓞 ℚ, B.val x = (a:ℚ)) → A.ModularCopies B → f (ofRaw A) ≤ f (ofRaw B)) ∧
      0 ≤ r ∧ ∀ i j, |r * wireDist f i j - dist (corner i) (corner j)| < ε) :
    SquareTest K := by
  apply square_of_approx K
  intro ε hε
  obtain ⟨f, r, hf, hr, hd⟩ := h ε hε
  obtain ⟨g, hg, he⟩ := extend_modular K f hf
  refine ⟨g, r, hg, hr, fun i j => ?_⟩
  have hw : extend K (wire i j) = wire i j := by
    rw [← place_binary, extend_place, map_ofNat, place_binary]
  have hu := DFunLike.congr_fun he (wire i j)
  rw [RingHom.comp_apply, hw] at hu
  simpa only [wireDist, hu] using hd i j

end
end ZilberPink.Spectrum

/-!
## Reduction of plane existence to the distances of four terminals

Compare OpenAI, *Arithmetic tensor geometry*, Proposition 5.7.
The converse uses the CAT(0) extension. It fills the square by
interpolation and expands neighborhoods of its center. The
four-terminal test itself remains to be proved.
-/

namespace ZilberPink.Spectrum
open Tensor Curvature
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

theorem plane_iff_square : HasPlane K ↔ SquareTest K := by
  refine ⟨plane_square K, fun h => ?_⟩
  obtain ⟨Y, m, W, F, i, hW, hd, hc, hi⟩ := square_model K h
  letI := m
  have hr : Rect (i 0) (i 1) (i 2) (i 3) 1 1 := by
    constructor <;> rw [hi] <;>
      norm_num [show corner 0 = 0 from rfl, show corner 1 = 1 from rfl,
        show corner 2 = 1+Complex.I from rfl, show corner 3 = Complex.I from rfl,
        dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  obtain ⟨H, _, _, _, _, he⟩ := fill_square hc hr
  exact F.plane_of_square hW hd H he

theorem minimal_plane_of_square (h : SquareTest K) :
    ∃ (V : Config ℂ → ℝ) (G : ModularFamily K V), (∀ C, 0 ≤ V C) ∧
      (∀ a b, V (Config.pair a b) = dist a b) ∧ G.IsMinimal ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x := by
  obtain ⟨W, F, hW, hd⟩ := (plane_iff_square K).mpr h
  obtain ⟨V, G, hV, he, _, hm, hh⟩ := F.minimal_on_normed hW hd
  exact ⟨V, G, hV, he, hm, hh⟩

end
end ZilberPink.Spectrum

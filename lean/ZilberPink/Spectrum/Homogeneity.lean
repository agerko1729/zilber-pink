import ZilberPink.Spectrum.FamilyExtension
import ZilberPink.Spectrum.Convexity
import Mathlib.Tactic.Module
import ZilberPink.Spectrum.Line

/-!
# Convexity for a compatible family of prices

Use one configuration containing all three lists to interpolate
simultaneously on every leg. On a normed space the coincident
list has price zero, so shrinking gives a bound proportional
to the scale.
-/

namespace ZilberPink.Spectrum.SpectralFamily
open Tensor
noncomputable section
variable {mode : OrderKind}
variable {X K : Type*} [Field K] [NumberField K] {W : Config X → ℝ} (F : SpectralFamily K mode W)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem joint_convex (hW : ∀ C, 0 ≤ W C) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : Tensor ι K) (g h z : ι → X)
    (h₁ : ∀ i, W (Config.pair (g i) (z i)) = t * W (Config.pair (g i) (h i)))
    (h₂ : ∀ i, W (Config.pair (z i) (h i)) = (1-t) * W (Config.pair (g i) (h i))) :
    F.prices (Config.of z) x ≤ (1-t) * F.prices (Config.of g) x + t * F.prices (Config.of h) x := by
  let i := Classical.arbitrary ι
  letI : Nontrivial (ι ⊕ (ι ⊕ ι)) := ⟨⟨.inl i, .inr (.inl i), by simp⟩⟩
  let C := Config.of (Sum.elim g (Sum.elim h z))
  let u : ι → C.leg := Sum.inl
  let v : ι → C.leg := fun i => .inr (.inl i)
  let w : ι → C.leg := fun i => .inr (.inr i)
  have hu := F.compatible (Config.of g) C u rfl x
  have hv := F.compatible (Config.of h) C v rfl x
  have hw := F.compatible (Config.of z) C w rfl x
  unfold prices
  rw [hu, hv, hw]
  by_cases hc : W C = 0
  · simp [hc]
  have eq_dist (a b c d : C.leg) (s : ℝ)
      (hs : W (Config.pair (C.point a) (C.point b)) = s * W (Config.pair (C.point c) (C.point d))) :
      wireDist (F.eval C) a b = s * wireDist (F.eval C) c d := by
    rw [F.pair_width C, F.pair_width C, mul_left_comm s] at hs
    exact mul_left_cancel₀ hc hs
  have hj := Tensor.joint_convex (F.eval C) (fun _ _ h => F.mono C _ _ (mode.of_le h)) t ht ht' x u v w
    (fun i => eq_dist _ _ _ _ t (h₁ i)) (fun i => eq_dist _ _ _ _ (1-t) (h₂ i))
  rw [mul_left_comm (1-t), mul_left_comm t, ← mul_add]
  exact mul_le_mul_of_nonneg_left hj (hW C)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
include hW hd

theorem convex (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (x : Tensor ι K) (g h : ι → X) :
    F.prices (Config.of (fun i => (1-t) • g i + t • h i)) x ≤
      (1-t) * F.prices (Config.of g) x + t * F.prices (Config.of h) x := by
  apply F.joint_convex hW t ht ht'
  · intro i
    simp only [hd, dist_eq_norm]
    rw [show g i - ((1-t) • g i + t • h i) = t • (g i - h i) by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  intro i
  simp only [hd, dist_eq_norm]
  rw [show (1-t) • g i + t • h i - h i = (1-t) • (g i - h i) by module,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht')]

omit hW [NormedSpace ℝ X] in
theorem coincident (a : X) (x : Tensor ι K) :
    F.prices (Config.of (fun _ : ι => a)) x = 0 := by
  unfold prices
  rw [F.compatible _ (Config.pair a a) (fun _ => false) rfl, hd, dist_self, zero_mul]

theorem shrink (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (C : Config X) (x : Tensor C.leg K) :
    F.prices (C.move (t • ·)) x ≤ t * F.prices C x := by
  have h := F.convex hW hd t ht ht' x (fun _ => 0) C.point
  rw [F.coincident hd, mul_zero, zero_add] at h
  refine le_trans ?_ h
  exact le_of_eq (congrArg (fun z : C.leg → X => F.prices (Config.of z) x)
    (funext fun i => by simp))

/-- The cost of moving every leg to a common position bounds the
price uniformly along simultaneous translates. -/
theorem translate (C : Config X) (x : Tensor C.leg K) (a : X) :
    F.prices (C.move (· + a)) x = F.prices C x := by
  refine Quotient.inductionOn x fun A => ?_
  let P (b : X) := F.prices (Config.of (fun i => C.point i + b)) (ofRaw A)
  have hb : BddAbove (Set.range P) := by
    refine ⟨∑ i, ‖C.point i‖ * Real.log (Fintype.card (A.site i)), ?_⟩
    rintro _ ⟨b, rfl⟩
    have h := F.transport hW A (fun i => C.point i + b) (fun _ => b)
    rw [F.coincident hd, sub_zero] at h
    simp only [hd, dist_eq_norm, add_sub_cancel_right] at h
    exact (le_abs_self _).trans h
  let M := sSup (Set.range P)
  have hu (b : X) : P b ≤ M := le_csSup hb (Set.mem_range_self _)
  have he (b : X) : P b = M := by
    have hl : M ≤ (P b + M) / 2 := by
      refine csSup_le (Set.range_nonempty P) ?_
      rintro _ ⟨c, rfl⟩
      let d := c+c-b
      have h := F.convex hW hd (1/2) (by norm_num) (by norm_num)
        (ofRaw A) (fun i => C.point i + b) (fun i => C.point i + d)
      have hh : P c ≤ (1-1/2) * P b + (1/2) * P d := by
        refine le_trans ?_ h
        exact le_of_eq (congrArg (fun z : C.leg → X => F.prices (Config.of z) (ofRaw A))
          (funext fun i => by unfold d; module))
      linarith only [hh, hu d]
    linarith only [hl, hu b]
  trans P 0
  · exact (he a).trans (he 0).symm
  exact congrArg (fun z : C.leg → X => F.prices (Config.of z) (ofRaw A))
    (funext fun i => add_zero (C.point i))

end
end ZilberPink.Spectrum.SpectralFamily

/-!
## Minimality allowing the widths to vary

Fix only the distances. Domination at the diagonal of size two
bounds the widths of all competing families. It is enough to
take a compact box in the space of weights, even on an
unbounded normed space.
-/

namespace ZilberPink.Spectrum.ModularFamily
open SpectralFamily
open Set Tensor
noncomputable section
variable {X K : Type*} [Field K] [NumberField K] {W V : Config X → ℝ}

theorem widths_le {F : ModularFamily K W} {G : ModularFamily K V} (h : G.prices ≤ F.prices) :
    V ≤ W := by
  intro C
  have hu := h C 2
  rw [prices, prices, map_ofNat, map_ofNat] at hu
  exact le_of_mul_le_mul_right hu (Real.log_pos (by norm_num))

section
variable [PseudoMetricSpace X]

/-- Minimal among all modular systems at the given distances. -/
def IsMinimal (F : ModularFamily K W) : Prop :=
  ∀ (V : Config X → ℝ) (G : ModularFamily K V), (∀ C, 0 ≤ V C) →
    (∀ a b, V (Config.pair a b) = dist a b) → G.prices ≤ F.prices → G.prices = F.prices

open private compact_minimal closed_below from ZilberPink.Spectrum.Families in
theorem minimal_metric (F : ModularFamily K W) (hW : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b) :
    ∃ (V : Config X → ℝ) (G : ModularFamily K V), (∀ C, 0 ≤ V C) ∧
      (∀ a b, V (Config.pair a b) = dist a b) ∧ G.prices ≤ F.prices ∧ G.IsMinimal := by
  let A := {v : Config X → ℝ | ∀ C, v C ∈ Icc 0 (W C)}
  have hA : IsCompact A := isCompact_pi_infinite fun _ => isCompact_Icc
  let B := {v : Config X → ℝ | ∀ a b, v (Config.pair a b) = dist a b}
  have hB : IsClosed B := by
    simp only [B, setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) continuous_const
  have hf : F.prices ∈ pricesOver K (A ∩ B) := ⟨W, ⟨fun C => ⟨hW C, le_rfl⟩, hd⟩, F, rfl⟩
  obtain ⟨y, hy, ⟨V, ⟨hv, hh⟩, G, rfl⟩, hm⟩ :=
    compact_minimal closed_below (compact_over (hA.inter_right hB)) hf
  refine ⟨V, G, fun C => (hv C).1, hh, hy, ?_⟩
  intro U H hu he h
  exact le_antisymm h (hm ⟨U, ⟨fun C => ⟨hu C, widths_le (h.trans hy) C⟩, he⟩, H, rfl⟩ h)

end

variable [NormedAddCommGroup X] [NormedSpace ℝ X] (F : ModularFamily K W)
  (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
include hW hd

private theorem scale_metric (hm : F.IsMinimal) (s : ℝ) (hp : 0 < s) (hl : s ≤ 1) :
    ∀ C x, F.prices (C.move (s • ·)) x = s * F.prices C x := by
  let V (C : Config X) := s⁻¹ * W (C.move (s • ·))
  let G : ModularFamily K V := {
    eval := fun C => F.eval (C.move (s • ·))
    mono := fun C => F.mono (C.move (s • ·))
    compatible := by
      intro C D p he x
      have h : (C.move (s • ·)).point = (D.move (s • ·)).point ∘ p := by
        change (s • ·) ∘ C.point = ((s • ·) ∘ D.point) ∘ p
        rw [he, Function.comp_assoc]
      unfold V
      rw [mul_assoc, mul_assoc]
      exact congrArg (s⁻¹ * ·) (F.compatible (C.move (s • ·)) (D.move (s • ·)) p h x) }
  have he (C) (x : Tensor C.leg K) : s * G.prices C x = F.prices (C.move (s • ·)) x := by
    unfold prices V
    rw [mul_assoc, mul_inv_cancel_left₀ hp.ne']
  have hv (a b : X) : V (Config.pair a b) = dist a b := by
    have hh : (Config.pair a b).move (s • ·) = Config.pair (s • a) (s • b) := by
      apply congrArg Config.of
      funext i
      cases i <;> rfl
    unfold V
    rw [hh, hd, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hp,
      inv_mul_cancel_left₀ hp.ne']
  have hg : G.prices ≤ F.prices := fun C x => le_of_mul_le_mul_left
    ((he C x).le.trans (F.shrink hW hd s hp.le hl C x)) hp
  have hu := hm V G (fun C => mul_nonneg (inv_nonneg.mpr hp.le) (hW _)) hv hg
  exact fun C x => (he C x).symm.trans (by rw [hu])

theorem homogeneous_of_minimal (hm : F.IsMinimal) (t : ℝ) (ht : 0 ≤ t)
    (C : Config X) (x : Tensor C.leg K) :
    F.prices (C.move (t • ·)) x = t * F.prices C x := by
  have hs := F.scale_metric hW hd hm
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]
    trans F.prices (Config.of (fun _ : C.leg => (0:X))) x
    · exact congrArg (fun z : C.leg → X => F.prices (Config.of z) x)
        (funext fun i => zero_smul ℝ (C.point i))
    exact F.coincident hd _ _
  rcases le_total t 1 with hl | hl
  · exact hs t ht hl C x
  have he := hs t⁻¹ (inv_pos.mpr ht) (inv_le_one_of_one_le₀ hl) (C.move (t • ·)) x
  have hv : F.prices ((C.move (t • ·)).move (t⁻¹ • ·)) x = F.prices C x :=
    congrArg (fun z : C.leg → X => F.prices (Config.of z) x)
      (funext fun i => inv_smul_smul₀ ht.ne' (C.point i))
  rw [hv] at he
  rw [he, mul_inv_cancel_left₀ ht.ne']

/-- Given one family, there is a minimal homogeneous one at the same
distances. No homogeneity of the input widths is needed. -/
theorem minimal_on_normed :
    ∃ (V : Config X → ℝ) (G : ModularFamily K V), (∀ C, 0 ≤ V C) ∧
      (∀ a b, V (Config.pair a b) = dist a b) ∧ G.prices ≤ F.prices ∧ G.IsMinimal ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x := by
  obtain ⟨V, G, hV, he, hg, hm⟩ := F.minimal_metric hW hd
  exact ⟨V, G, hV, he, hg, hm, G.homogeneous_of_minimal hV he hm⟩

end
end ZilberPink.Spectrum.ModularFamily

/-!
## Widths on the real line

Compatibility permits moving each leg to a representative of its
position on the same list. On those representatives the path in
increasing order has length equal to the diameter.
-/

namespace ZilberPink.Spectrum.ModularFamily
open SpectralFamily
open Tensor
variable {K : Type*} [Field K] [NumberField K] {W : Config ℝ → ℝ}

theorem widths_line (F : ModularFamily K W) (hW : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b) : W = Config.span := by
  funext C
  let i := Function.invFun C.point
  have hi (x : ℝ) (hx : x ∈ C.positions) : C.point (i x) = x := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
    exact Function.invFun_eq ⟨j, hj⟩
  have he (x : ℝ) (hx : x ∈ C.positions) (y : ℝ) (hy : y ∈ C.positions) :
      W C * wireDist (F.eval C) (i x) (i y) = |x-y| := by
    rw [← F.pair_width, hd, hi x hx, hi y hy, Real.dist_eq]
  rcases (hW C).eq_or_lt with hc | hc
  · have h := he _ (C.positions.max'_mem C.occupied) _ (C.positions.min'_mem C.occupied)
    rw [← hc, zero_mul] at h
    exact hc.symm.trans (abs_eq_zero.mp h.symm).symm
  have hm : MonotoneMap (· ≤ ·) (F.eval C) := fun _ _ h => F.mono C _ _ (blocked_of_le h)
  have hu := width_line (F.eval C) hm i (W C)⁻¹ C.positions C.occupied
    (fun x hx y hy => by rw [← he x hx y hy, inv_mul_cancel_left₀ hc.ne'])
  have hp : C.point = C.point ∘ (i ∘ C.point) :=
    funext fun j => (hi _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).symm
  have h := F.compatible C C (i ∘ C.point) hp (↑(2 : ℕ))
  rw [map_natCast, place_nat _ _ hm (by decide : 0 < 2), ← Finset.image_image, ← mul_assoc] at h
  have ht : W C = W C * width (F.eval C) (C.positions.image i) :=
    mul_right_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < (2 : ℕ))).ne' h
  rw [hu, mul_inv_cancel_left₀ hc.ne'] at ht
  exact ht

end ZilberPink.Spectrum.ModularFamily

/-! ## A minimal homogeneous family on the real line -/

namespace ZilberPink.Spectrum
open Tensor
noncomputable section

theorem Config.span_nonneg (C : Config ℝ) : 0 ≤ C.span :=
  sub_nonneg.mpr (C.positions.min'_le _ (C.positions.max'_mem C.occupied))

theorem Config.span_pair (a b : ℝ) : (pair a b).span = dist a b := by
  have he : (pair a b).positions = {a, b} := by
    ext i
    simp [positions, pair, of, eq_comm, or_comm]
  simp only [span, he, Finset.max'_pair, Finset.min'_pair, Real.dist_eq, max_sub_min_eq_abs]
  exact abs_sub_comm b a

variable (K : Type*) [Field K] [NumberField K]

/-- The competitors need only preserve the distances of the line. -/
theorem exists_minimal_modular_line :
    ∃ G : ModularFamily K Config.span, G.IsMinimal ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x := by
  obtain ⟨F⟩ := exists_modular_line K
  obtain ⟨V, G, hV, hd, _, hm, hh⟩ := F.minimal_on_normed Config.span_nonneg Config.span_pair
  have he := G.widths_line hV hd
  subst V
  exact ⟨G, hm, hh⟩

end
end ZilberPink.Spectrum

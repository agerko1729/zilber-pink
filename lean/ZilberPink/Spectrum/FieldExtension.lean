import ZilberPink.Spectrum.Local.Arrays
import ZilberPink.Spectrum.WireCriterion

/-!
# Scalar extension of blocked comparisons

Transport the finite alphabet of integral block entries along a field
embedding. Every archimedean test upstairs restricts to a test downstairs.
The same blocks, number of terms, precision and size bounds work.

OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
§A2 uses the unrestricted rational comparison. Here the input
relation over the rationals can itself be blocked.
-/

namespace ZilberPink.Spectrum
open scoped NumberField
noncomputable section
variable {ι : Type} {F K : Type*} [Field F] [Field K] (f : F →+* K)

namespace Raw

local notation "φ" => NumberField.RingOfIntegers.mapRingHom f

variable {e w n r : ℕ} {z : F} {A B : Raw ι F}

theorem DyadicBound.mapField (h : DyadicBound e n z) : DyadicBound e n (f z) := by
  obtain ⟨⟨a, ha⟩, hb⟩ := h
  refine ⟨⟨φ a, ?_⟩, fun σ => hb (σ.comp f)⟩
  change _ = f (a : F)
  rw [← ha, map_mul, map_pow, map_ofNat]

theorem Accurate.mapField (h : Accurate w n z) : Accurate w n (f z) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨φ a, fun σ => ?_⟩
  change ‖σ (f z - 2^(w*n) * f (a : F))‖ ≤ _
  simpa only [RingHom.comp_apply, map_sub, map_mul, map_pow, map_ofNat] using ha (σ.comp f)

private def mapEntries (L : Maps A B n) : Maps (A.mapField f) (B.mapField f) n :=
  fun i x y => φ (L i x y)

private theorem map_factors [DecidableEq (𝓞 K)] {s : List (List (Fin n))} {d : ℕ}
    {S : Finset (𝓞 F)} {L : Maps A B n} (h : Factors s d S L) :
    Factors s d (S.image φ) (mapEntries f L) := by
  obtain ⟨P, hs, hd, M, hM, rfl⟩ := h
  refine ⟨P, hs, hd, fun j => mapEntries f (M j),
    fun j i x y => Finset.mem_image_of_mem _ (hM j i x y), ?_⟩
  funext i x y
  exact map_prod φ _ _

variable [Fintype ι] [DecidableEq ι]

private theorem map_response (L : Maps A B n) (x : (A.power n).Index) :
    response (mapEntries f L) x = f (response L x) := by
  change (∑ y : (B.power n).Index, (∏ i, f (L i (x i) (y i) : F)) *
    ((B.mapField f).power n).val y) = f (∑ y, (∏ i, (L i (x i) (y i) : F)) * (B.power n).val y)
  simp only [mapField_power_val, map_sum, map_mul, map_prod]

private theorem map_output (a : Fin r → F) (L : Fin r → Maps A B n) (x : (A.power n).Index) :
    output (f ∘ a) (fun j => mapEntries f (L j)) x = f (output a L x) := by
  simp only [output, map_response, Function.comp_apply, map_sum, map_mul]

theorem Blocked.mapField (h : A.Blocked B) : (A.mapField f).Blocked (B.mapField f) := by
  classical
  intro u hu w b
  obtain ⟨d, e, N, S, hS⟩ := h u hu w b
  refine ⟨d, e, N, S.image φ, fun n hn s hs hb => ?_⟩
  obtain ⟨r, a, L, hr, ha, hL, hz⟩ := hS n hn s hs hb
  refine ⟨r, f ∘ a, fun j => mapEntries f (L j), hr, fun j => (ha j).mapField f,
    fun j => map_factors f (hL j), fun x => ?_⟩
  rw [mapField_power_val, map_output, ← map_sub]
  exact (hz x).mapField f

theorem blocked_extend_of_blocked (K : Type*) [Field K] [NumberField K]
    (A B : Raw ι ℚ) (h : A.Blocked B) : (A.extend K).Blocked (B.extend K) :=
  h.mapField (Rat.castHom K)

end Raw

namespace Tensor

variable [Fintype ι] [DecidableEq ι] (K : Type*) [Field K] [NumberField K]

theorem blocked_extend_of_blocked [Nontrivial ι]
    (a b : Tensor ι ℚ) (h : blocked a b) : blocked (extend K a) (extend K b) := by
  revert h
  exact Quotient.inductionOn₂ a b (Raw.blocked_extend_of_blocked K)

theorem monotone_comp_extend [Nontrivial ι] (g : Tensor ι K →+* ℝ) (h : MonotoneMap blocked g) :
    MonotoneMap blocked (g.comp (extend K)) :=
  fun a b hab => h _ _ (blocked_extend_of_blocked K a b hab)

theorem extend_shared (S : Finset ι) :
    extend K (ofRaw (Raw.shared S)) = ofRaw (Raw.shared S) := by
  classical
  apply eq_iff.mpr
  refine Raw.same_of_val (fun _ => Equiv.refl _) fun x => ?_
  change (Rat.castHom K) (∑ a, if Raw.label S a = x then 1 else 0) = _
  simp only [map_sum, apply_ite (Rat.castHom K), map_one, map_zero]
  rfl

theorem width_comp_extend (g : Tensor ι K →+* ℝ) (S : Finset ι) :
    width (g.comp (extend K)) S = width g S := by
  rw [width, width, RingHom.comp_apply, extend_shared]

end Tensor

variable [NumberField K] {X : Type*} {W : Config X → ℝ}

/-- Restrict evaluations by precomposition, retaining the weight function
even on configurations of weight zero. -/
def ModularFamily.restrictRat (G : ModularFamily K W) : ModularFamily ℚ W where
  eval C := (G.eval C).comp (Tensor.extend K)
  mono C := Tensor.monotone_comp_extend K (G.eval C) (G.mono C)
  compatible C D p hp x := by
    simp only [RingHom.comp_apply, Tensor.extend_place]
    exact G.compatible C D p hp _

theorem ModularFamily.restrictRat_eval (G : ModularFamily K W) (C : Config X)
    (x : Tensor C.leg ℚ) : G.restrictRat.eval C x = G.eval C (Tensor.extend K x) := rfl

theorem HasPlane.restrictRat (h : HasPlane K) : HasPlane ℚ := by
  obtain ⟨W, G, hW, hd⟩ := h
  exact ⟨W, G.restrictRat, hW, hd⟩

end
end ZilberPink.Spectrum

/-!
## Descent of blocked comparisons

First join the prescribed seeds into large groups. Expanding each
local matrix in integral basis coordinates then costs one basis
choice per leg per block. The number of blocks is small enough
to absorb all the choices in the allowed exponential rate.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
open private integralCoord integralCoord_val rationalMaps basisProduct split_cast
  from ZilberPink.Spectrum.RationalExtension
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [NumberField K]
  (I : IntegerCoordinates K) {A B : Raw ι ℚ} {n : ℕ}

private abbrev Choice (P : Blocks n) := Fin P.q → ι → Fin I.d

private def basisWeight (P : Blocks n) (t : Choice (ι := ι) I P) : 𝓞 K :=
  ∏ j, basisProduct I (t j)

private def descend (P : Blocks n) (M : ∀ j, Maps (A.extend K) (B.extend K) (P.length j))
    (t : Choice (ι := ι) I P) : Maps A B n :=
  assemble P fun j => rationalMaps I (t j) (M j)

private theorem split_block (P : Blocks n) (M : ∀ j, Maps (A.extend K) (B.extend K) (P.length j))
    (a : K) (x : (A.power n).Index) :
    I.split (a * response (assemble P M) x) =
      ∑ t, I.split (a * (basisWeight I P t : K)) * response (descend I P M t) x := by
  let q (t : Choice (ι := ι) I P) (y : (B.power n).Index) :=
    ∏ i, (descend I P M t i (x i) (y i) : ℚ)
  have expand (y : (B.power n).Index) : ∏ i, (assemble P M i (x i) (y i) : K) =
      ∑ t, (q t y : K) * (basisWeight I P t : K) := by
    let z (j : Fin P.q) (i : ι) := M j i (fun k => x i (P.pos ⟨j, k⟩)) (fun k => y i (P.pos ⟨j, k⟩))
    trans ∏ j, ∏ i, ∑ b, (I.coord b (z j i : K) : K) * (I.vec b : K)
    · simp only [assemble, map_prod]
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => I.decomp _
    simp only [Fintype.prod_sum, Finset.prod_mul_distrib, q, basisWeight, basisProduct, descend, assemble,
      rationalMaps, map_prod, integralCoord_val, Rat.cast_prod]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_comm]
  have split_mul (z : K) (u : ℚ) : I.split (z * (u : K)) = I.split z * u := by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  change I.split (a * ∑ y : (B.power n).Index,
    (∏ i, (assemble P M i (x i) (y i) : K)) * ((B.extend K).power n).val y) =
    ∑ t, I.split (a * (basisWeight I P t : K)) * ∑ y, q t y * (B.power n).val y
  simp only [extend_power_val, expand, Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← split_mul, Rat.cast_mul]
  congr 1
  ring

omit [DecidableEq ι] in
private theorem basisWeight_bound :
    ∃ E : ℕ, ∀ {n} (P : Blocks n) (t : Choice (ι := ι) I P), DyadicBound E n (basisWeight I P t : K) := by
  obtain ⟨L, hL⟩ := Finite.exists_le (fun z : (K →+* ℂ) × (ι → Fin I.d) => ‖z.1 (basisProduct I z.2 : K)‖)
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt L (show (1:ℝ) < 2 by norm_num)
  refine ⟨E, fun {n} P t => ⟨⟨2^(E*n) * basisWeight I P t, ?_⟩, fun σ => ?_⟩⟩
  · change _ = (algebraMap (𝓞 K) K) _
    rw [map_mul, map_pow, map_ofNat]
  simp only [basisWeight, map_prod, norm_prod, pow_mul]
  calc
    _ ≤ ∏ _ : Fin P.q, (2:ℝ)^E :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => (hL (σ,t j)).trans hE.le)
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_fin]
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) P.count_le

private theorem assignment_bound {v : ℝ} (hv : 1 ≤ v) {m : ℕ}
    (hm : (Fintype.card (ι → Fin I.d) : ℝ) ≤ v^m)
    (P Q : Blocks n) (hl : ∀ j, m ≤ P.length j) (hq : Q.coarsens P.seeds) :
    (Fintype.card (Choice (ι := ι) I Q) : ℝ) ≤ v^n := by
  have hs : Function.Surjective (P.parent Q) := by
    intro j
    let x := Q.pos ⟨j, ⟨0, Q.nonempty j⟩⟩
    refine ⟨(P.pos.symm x).1, ?_⟩
    rw [P.parent_eq Q hq, show Q.pos.symm x = _ from Q.pos.symm_apply_apply _]
  have hc : Q.q ≤ P.q := by simpa using Fintype.card_le_of_surjective _ hs
  have ht : ∑ j, P.length j = n := by simpa [Fintype.card_sigma] using Fintype.card_congr P.pos
  have hh : m * P.q ≤ n := by
    simpa [ht, mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hl j)
  unfold Choice
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hm _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hv ((Nat.mul_le_mul_left m hc).trans hh)

variable (K)

/-- For rational inputs, allowing block maps over a number field
does not enlarge the blocked preorder. -/
theorem blocked_of_blocked_extend (A B : Raw ι ℚ) (h : (A.extend K).Blocked (B.extend K)) :
    A.Blocked B := by
  classical
  let I := IntegerCoordinates.standard K
  intro u hu w b
  let v := Real.sqrt u
  have hv : 1 < v := by simpa [v] using Real.sqrt_lt_sqrt zero_le_one hu
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Fintype.card (ι → Fin I.d) : ℝ) hv
  let m := max (b+1) k
  have hm : 0 < m := by unfold m; omega
  have hb : b ≤ m := by unfold m; omega
  have hk' := hk.le.trans (pow_le_pow_right₀ hv.le (show k ≤ m from le_max_right _ _))
  obtain ⟨W, hW⟩ := I.transfer_accurate w
  obtain ⟨d, e, N, F, hB⟩ := h v hv W (3*m)
  obtain ⟨D, hD⟩ := basisWeight_bound (ι := ι) I
  obtain ⟨E, hE⟩ := project_dyadic I.split I.split_integral (e+D)
  let G := Finset.univ.biUnion fun l => F.image (integralCoord I l)
  refine ⟨d, E, max N m, G, fun n hn s hs hl => ?_⟩
  have hn' : 0 < n := by omega
  obtain ⟨P, hP, hg⟩ := Blocks.intervals hm (by omega) s hs (fun t ht => (hl t ht).trans hb)
  obtain ⟨r, a, L, hr, ha, hL, herr⟩ := hB n (by omega) P.seeds P.seeds_partition (P.seeds_size fun i => (hg i).2)
  unfold Factors at hL
  choose Q hQ hlen M hM he using hL
  let S := Σ j : Fin r, Choice (ι := ι) I (Q j)
  let c (z : S) := I.split (a z.1 * (basisWeight I (Q z.1) z.2 : K))
  let R (z : S) := descend I (Q z.1) (M z.1) z.2
  let f := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, c ∘ f, R ∘ f, ?_, ?_, ?_, ?_⟩
  · have hcard (j) := assignment_bound I hv.le hk' P (Q j) (fun i => (hg i).1) (hQ j)
    simp only [S, Fintype.card_sigma, Nat.cast_sum]
    refine (Finset.sum_le_sum (fun j _ => hcard j)).trans ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Real.mul_self_sqrt (zero_lt_one.trans hu).le, mul_pow]
    exact mul_le_mul_of_nonneg_right hr (by positivity)
  · intro j
    exact hE hn' ((ha (f j).1).mul (hD _ (f j).2))
  · intro j
    let z := f j
    refine ⟨Q z.1, P.coarsens_trans _ hP (hQ z.1), hlen z.1, _, ?_, rfl⟩
    intro k i x y
    exact Finset.mem_biUnion.mpr ⟨z.2 k i, Finset.mem_univ _, Finset.mem_image_of_mem _ (hM z.1 k i x y)⟩
  intro x
  have ho : output (c ∘ f) (R ∘ f) x = ∑ z, c z * response (R z) x :=
    f.sum_comp (fun z => c z * response (R z) x)
  rw [ho, Fintype.sum_sigma]
  have hx := hW hn' (herr x)
  rw [map_sub, extend_power_val, split_cast, output, map_sum] at hx
  simp only [he, split_block I] at hx
  exact hx

end
end ZilberPink.Spectrum.Raw

/-!
## Extending blocked families from the rationals

Descent of the comparison allows each spectral point to extend.
Normalize placements on common lists to obtain compatible extensions.
At a list of width zero, compatibility leaves the point free, so
the original evaluation can be extended independently.
-/

namespace ZilberPink.Spectrum
open Tensor
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

namespace Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem blocked_of_blocked_extend {x y : Tensor ι ℚ} (h : blocked (extend K x) (extend K y)) :
    blocked x y := by
  revert h
  exact Quotient.inductionOn₂ x y (Raw.blocked_of_blocked_extend K)

theorem blocked_extend_iff (x y : Tensor ι ℚ) :
    blocked (extend K x) (extend K y) ↔ blocked x y :=
  ⟨blocked_of_blocked_extend K, blocked_extend_of_blocked K x y⟩

theorem extend_blocked (f : Tensor ι ℚ →+* ℝ) (hf : MonotoneMap blocked f) :
    ∃ g : Tensor ι K →+* ℝ, MonotoneMap blocked g ∧ g.comp (extend K) = f :=
  bounded_blocked.extend bounded_blocked (extend K) f hf
    (fun _ _ h => blocked_of_blocked_extend K h)

end Tensor

variable {X : Type*} {W : Config X → ℝ} (F : ModularFamily ℚ W)


namespace ModularFamily
open SpectralFamily

private theorem same_evaluations (G : ModularFamily K W)
    (hG : ∀ C x, G.prices C (Tensor.extend K x) = F.prices C x) :
    ∃ H : ModularFamily K W, H.prices = G.prices ∧
      ∀ C x, H.eval C (Tensor.extend K x) = F.eval C x := by
  choose g hg he using fun C => Tensor.extend_blocked K (F.eval C) (F.mono C)
  let f C := if W C = 0 then g C else G.eval C
  have hm C : MonotoneMap blocked (f C) := by
    unfold f
    split <;> first | exact hg C | exact G.mono C
  have hp C x : W C * Real.log (f C x) = G.prices C x := by
    by_cases h : W C = 0 <;> simp [f, h, prices]
  refine ⟨⟨f, hm, fun C D p h x => by rw [hp, hp]; exact G.compatible C D p h x⟩,
    funext fun C => funext (hp C), fun C x => ?_⟩
  change f C (Tensor.extend K x) = F.eval C x
  by_cases h : W C = 0
  · rw [show f C = g C from if_pos h, ← he]; rfl
  by_cases hx : x = 0
  · simp [hx]
  have hu := hm C _ _ (blocked_of_le (extend_mono K (bounded.one hx)))
  have hv := F.mono C _ _ (bounded_blocked.one hx)
  simp only [map_one] at hu hv
  have hl := mul_left_cancel₀ h ((hp C _).trans (hG C x))
  exact Real.log_injOn_pos (zero_lt_one.trans_le hu) (zero_lt_one.trans_le hv) hl

/-- Keep all widths and rational evaluations, even on lists of width zero. -/
theorem extend_blocked :
    ∃ G : ModularFamily K W, ∀ C x, G.eval C (Tensor.extend K x) = F.eval C x := by
  obtain ⟨G, hG⟩ := ModularFamily.extend_local_prices K F (fun C => by
    obtain ⟨g, hg, he⟩ := Tensor.extend_blocked K (F.eval C) (F.mono C)
    exact ⟨g, hg, fun _ => by rw [← he]; rfl⟩)
  obtain ⟨H, _, hH⟩ := same_evaluations K F G hG
  exact ⟨H, hH⟩

/-- A minimal metric family has a minimal extension. Restricting a smaller
system to rational tensors fixes its rational prices and hence its widths. -/
theorem extend_minimal [PseudoMetricSpace X] (hW : ∀ C, 0 ≤ W C)
    (hd : ∀ x y, W (Config.pair x y) = dist x y) (hm : F.IsMinimal) :
    ∃ G : ModularFamily K W, G.IsMinimal ∧ ∀ C x, G.eval C (Tensor.extend K x) = F.eval C x := by
  obtain ⟨G, hG⟩ := extend_blocked K F
  obtain ⟨V, H, hV, hd', hHG, hH⟩ := G.minimal_metric hW hd
  have he : H.restrictRat.prices = F.prices := hm V H.restrictRat hV hd' (by
    intro C x
    exact (hHG C (Tensor.extend K x)).trans_eq (by rw [prices, hG]; rfl))
  have hw := le_antisymm (widths_le he.le) (widths_le he.ge)
  subst V
  obtain ⟨J, hJ, hj⟩ := same_evaluations K F H (fun C x => congrFun (congrFun he C) x)
  refine ⟨J, ?_, hj⟩
  unfold IsMinimal at hH ⊢
  rw [hJ]
  exact hH

end ModularFamily

theorem plane_of_rational (h : HasPlane ℚ) : HasPlane K := by
  obtain ⟨W, F, hW, hd⟩ := h
  obtain ⟨G, _⟩ := ModularFamily.extend_blocked K F
  exact ⟨W, G, hW, hd⟩

theorem plane_iff_rational : HasPlane K ↔ HasPlane ℚ :=
  ⟨HasPlane.restrictRat, plane_of_rational K⟩

/-- The same rational comparison tests every number field. -/
theorem plane_iff_rational_obstruction :
    HasPlane K ↔ ¬ Tensor.blocked (across ℚ) (around ℚ) :=
  (plane_iff_rational K).trans (plane_iff_comparison_fails ℚ)

end
end ZilberPink.Spectrum

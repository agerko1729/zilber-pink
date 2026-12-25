import ZilberPink.Spectrum.RationalMaps
import ZilberPink.Spectrum.Coordinates
import ZilberPink.Spectrum.Extension
import ZilberPink.Spectrum.DirectSum

/-!
# Rational descent from a blocked comparison

Each term splits into at most one term per assignment of an
integral basis vector to each leg. This overhead is independent
of the length and the projected local matrices remain integral.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
open private seeds from ZilberPink.Spectrum.Labels
noncomputable section
variable {ι : Type} {K : Type*} [Field K] [NumberField K]
  (I : IntegerCoordinates K) {A B : Raw ι ℚ} {n r : ℕ}

private def integralCoord (j : Fin I.d) (x : 𝓞 K) : 𝓞 ℚ := (I.coord_integral j x).choose

private theorem integralCoord_val (j : Fin I.d) (x : 𝓞 K) :
    (integralCoord I j x : ℚ) = I.coord j (x : K) := by
  change (algebraMap (𝓞 ℚ) ℚ) (↑(I.coord_integral j x).choose) = _
  rw [map_intCast]
  exact (I.coord_integral j x).choose_spec.symm

private def rationalMaps (t : ι → Fin I.d) (L : Maps (A.extend K) (B.extend K) n) :
    Maps A B n := fun i x y => integralCoord I (t i) (L i x y)

private theorem split_cast (b : ℚ) : I.split (b : K) = b := by
  rw [← mul_one (b : K), ← Rat.smul_def, map_smul, I.split_one, smul_eq_mul, mul_one]

variable [Fintype ι] [DecidableEq ι]

private def basisProduct (t : ι → Fin I.d) : 𝓞 K := ∏ i, I.vec (t i)

private theorem split_output (a : Fin r → K) (L : Fin r → Maps (A.extend K) (B.extend K) n)
    (x : (A.power n).Index) :
    I.split (((A.extend K).power n).val x - output a L x) = (A.power n).val x -
      ∑ p : Fin r × (ι → Fin I.d),
        I.split (a p.1 * (basisProduct I p.2 : K)) * response (rationalMaps I p.2 (L p.1)) x := by
  rw [map_sub, extend_power_val, split_cast, output, map_sum, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold response
  rw [project_eval I.split I.vec I.coord I.decomp B]
  have h (t : ι → Fin I.d) : (basisProduct I t : K) = ∏ i, (I.vec (t i) : K) :=
    map_prod (algebraMap (𝓞 K) K) _ _
  simp only [h, rationalMaps, integralCoord_val]

omit [Fintype ι] [DecidableEq ι] in
private theorem map_dyadic (F : Finset (𝓞 K)) :
    ∃ D : ℕ, ∀ {n d s} {L : Maps (A.extend K) (B.extend K) n},
      Factors s d F L → ∀ i x y, DyadicBound D n (L i x y : K) := by
  obtain ⟨D, hD⟩ := map_bound F
  refine ⟨D, fun {n d s L} h i x y => ⟨⟨2^(D*n) * L i x y, ?_⟩, fun σ => hD h σ i x y⟩⟩
  change _ = (algebraMap (𝓞 K) K) _
  rw [map_mul, map_pow, map_ofNat]

variable (K)

theorem modular_of_blocked_extend (A B : Raw ι ℚ) (h : (A.extend K).Blocked (B.extend K)) :
    A.Modular B := by
  classical
  let I := IntegerCoordinates.standard K
  let T := ι → Fin I.d
  let P := Finset.univ.image (basisProduct (ι := ι) I)
  intro u hu w
  obtain ⟨v, hv, hvu⟩ := exists_between hu
  have hp : 0 < v := zero_lt_one.trans hv
  have hq := (one_lt_div hp).mpr hvu
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Fintype.card T : ℝ) hq
  obtain ⟨W, hW⟩ := I.transfer_accurate w
  obtain ⟨d, e, N, F, hB⟩ := h v hv W 1
  obtain ⟨D, hD⟩ := map_dyadic (A := A) (B := B) F
  obtain ⟨E, hE⟩ := I.transfer_dyadic (e+D) P
  refine ⟨E, N+m+1, fun n hn => ?_⟩
  have hn' : 0 < n := by omega
  obtain ⟨s, hs, hl⟩ := seeds n
  obtain ⟨r, a, L, hr, ha, hL, herr⟩ := hB n (by omega) s hs hl
  let U := Fin r × T
  let b (p : U) := I.split (a p.1 * (basisProduct I p.2 : K))
  let M (p : U) := rationalMaps I p.2 (L p.1)
  let f := (Fintype.equivFin U).symm
  refine ⟨Fintype.card U, b ∘ f, M ∘ f, ?_, ?_, ?_, ?_⟩
  · have hb := hm.le.trans (pow_le_pow_right₀ hq.le (show m ≤ n by omega))
    rw [div_pow, le_div_iff₀ (pow_pos hp n)] at hb
    simp only [U, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans hb
  · intro j
    have hh := (ha (f j).1).weaken (Nat.mul_le_mul_right n (Nat.le_add_right e D))
    exact (hE hn' hh).1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · intro j i x y
    have hh := (hD (hL (f j).1) i x y).weaken (Nat.mul_le_mul_right n (Nat.le_add_left D e))
    change DyadicBound E n (integralCoord I ((f j).2 i) (L (f j).1 i x y) : ℚ)
    rw [integralCoord_val]
    exact (hE hn' hh).2 _
  intro x
  have he : output (b ∘ f) (M ∘ f) x = ∑ p, b p * response (M p) x :=
    f.sum_comp (fun p => b p * response (M p) x)
  rw [he]
  have hx := hW hn' (herr x)
  rw [split_output I] at hx
  exact hx

end
end ZilberPink.Spectrum.Raw

/-!
## Extending rational modular points to a number field

It suffices to test rational points on integral representatives,
using dyadic restriction maps on direct copies.
-/

namespace ZilberPink.Spectrum.Tensor
open scoped NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  (K : Type*) [Field K] [NumberField K]
local notation "Q" => Tensor ι ℚ

private theorem bounded_pullback :
    Bounded (fun a b : Q => blocked (extend K a) (extend K b)) := by
  let g := extend (ι := ι) K
  have small {a b : Q} (h : a ≤ b) : blocked (g a) (g b) :=
    blocked_of_le (extend_mono K h)
  refine ⟨fun _ => small le_rfl, fun h k => bounded_blocked.trans h k, ?_, ?_,
    fun _ => small (bounded.zero _), fun h => small (bounded.one h), fun a => ?_⟩
  · intro a b h c
    rw [map_add, map_add]
    exact bounded_blocked.add h _
  · intro a b h c
    rw [map_mul, map_mul]
    exact bounded_blocked.mul h _
  obtain ⟨n, hn⟩ := bounded.bound a
  exact ⟨n, small hn⟩

theorem extend_modular (f : Q →+* ℝ)
    (hf : ∀ A B : Raw ι ℚ, (∀ x, ∃ a : 𝓞 ℚ, A.val x = (a:ℚ)) →
      (∀ x, ∃ a : 𝓞 ℚ, B.val x = (a:ℚ)) → A.ModularCopies B → f (ofRaw A) ≤ f (ofRaw B)) :
    ∃ g : Tensor ι K →+* ℝ, MonotoneMap blocked g ∧ g.comp (extend K) = f := by
  refine (bounded_pullback K).extend bounded_blocked (extend K) f ?_ (fun _ _ h => h)
  intro a b h
  obtain ⟨A, rfl, hA⟩ := integral_rep a
  obtain ⟨B, rfl, hB⟩ := integral_rep b
  exact hf _ _ hA hB (Raw.modular_of_blocked_extend K A B h).to_copies

end
end ZilberPink.Spectrum.Tensor

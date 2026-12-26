import ZilberPink.Spectrum.Families
import ZilberPink.Spectrum.RationalExtension
import ZilberPink.Spectrum.Transport

/-! # Placement commutes with extension of rational scalars -/

namespace ZilberPink.Spectrum.Tensor
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

theorem extend_place (K : Type*) [Field K] [CharZero K] (φ : ι → τ) (x : Tensor ι ℚ) :
    extend K (place φ x) = place φ (extend K x) :=
  Quotient.inductionOn x fun _ => rfl

end ZilberPink.Spectrum.Tensor

/-!
## Extending compatible rational evaluations

Use a common list for each finite collection of configurations.
Assigning the same index to every occurrence of a position makes
all the placement maps commute. The binary diagonal fixes each
normalized evaluation's scale, including when it is zero.
-/

namespace ZilberPink.Spectrum
open Tensor
open scoped NumberField
noncomputable section
variable {X : Type*}

private theorem common_sites (a : Finset (Config X)) (ha : a.Nonempty) :
    ∃ (D : Config X) (i : X → D.leg), ∀ C ∈ a, C.point = D.point ∘ (i ∘ C.point) := by
  classical
  let s := a.biUnion fun C => Finset.univ.image C.point
  obtain ⟨C, _⟩ := ha
  let x := C.point (Classical.arbitrary C.leg)
  let e := Fintype.equivFin ↥s
  let Y := Fin (Fintype.card ↥s) ⊕ Bool
  letI : Nontrivial Y := ⟨⟨.inr false, .inr true, by simp [Y]⟩⟩
  let D : Config X := ⟨Y, Sum.elim (fun j => (e.symm j).val) (fun _ => x)⟩
  let i : X → Y := fun y => if hy : y ∈ s then .inl (e ⟨y, hy⟩) else .inr false
  refine ⟨D, i, fun A hA => funext fun j => ?_⟩
  have hj : A.point j ∈ s := Finset.mem_biUnion.mpr
    ⟨A, hA, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  simp [D, i, hj]

variable (K : Type*) [Field K] [NumberField K] {W : Config X → ℝ} (F : ModularFamily ℚ W)

private theorem extend_local (a : Finset (Config X))
    (hf : ∀ D : Config X, ∃ f : Tensor D.leg K →+* ℝ, MonotoneMap blocked f ∧
      ∀ x, W D * Real.log (f (extend K x)) = W D * Real.log (F.eval D x)) :
    ∃ g : ∀ C : Config X, Tensor C.leg K →+* ℝ, (∀ C, MonotoneMap blocked (g C)) ∧
      (∀ C ∈ a, ∀ D ∈ a, ∀ p : C.leg → D.leg, C.point = D.point ∘ p → ∀ x,
        W C * Real.log (g C x) = W D * Real.log (g D (place p x))) ∧
      ∀ C ∈ a, ∀ x, W C * Real.log (g C (extend K x)) = W C * Real.log (F.eval C x) := by
  classical
  rcases a.eq_empty_or_nonempty with rfl | ha
  · choose g hg _ using hf
    exact ⟨g, hg, by simp, by simp⟩
  obtain ⟨D, i, hi⟩ := common_sites a ha
  obtain ⟨f, hm, hval⟩ := hf D
  choose g hg hv using fun C : Config X => normalize_modular_placement (i ∘ C.point) f hm
  have ht C (hC : C ∈ a) x :
      W C * Real.log (F.eval C x) =
        W D * width f (Finset.univ.image (i ∘ C.point)) * Real.log (g C (extend K x)) := by
    rw [F.compatible C D _ (hi C hC), ← hval, extend_place, hv, mul_assoc]
  have hw C (hC : C ∈ a) : W C = W D * width f (Finset.univ.image (i ∘ C.point)) := by
    have he := ht C hC 2
    simp only [map_ofNat] at he
    exact mul_right_cancel₀ (Real.log_pos one_lt_two).ne' he
  refine ⟨g, hg, fun A hA B hB p hp x => ?_, fun C hC x => ?_⟩
  · rw [hw A hA, hw B hB, mul_assoc, mul_assoc, ← hv, ← hv, place_comp, hp, Function.comp_assoc]
  rw [ht C hC, ← hw C hC]

/-- Combine compatible extensions on all finite lists of points. -/
theorem ModularFamily.extend_local_prices
    (hd : ∀ D : Config X, ∃ f : Tensor D.leg K →+* ℝ, MonotoneMap blocked f ∧
      ∀ x, W D * Real.log (f (Tensor.extend K x)) = W D * Real.log (F.eval D x)) :
    ∃ G : ModularFamily K W, ∀ C x, G.prices C (Tensor.extend K x) = F.prices C x := by
  let S := fun C : Config X => Tensor C.leg K
  let R := fun C : Config X => (blocked : S C → S C → Prop)
  let E := fun (C D : Config X) (x : S C) (y : S D) =>
    ∃ p : C.leg → D.leg, C.point = D.point ∘ p ∧ place p x = y
  let P := fun (C : Config X) (x : S C) (r : ℝ) =>
    ∃ t, Tensor.extend K t = x ∧ W C * Real.log (F.eval C t) = r
  obtain ⟨g, hg, hE, hP⟩ := compact_family_prescribed S R (fun _ => bounded_blocked) W E P (by
    intro a
    obtain ⟨g, hg, he, hp⟩ := extend_local K F a hd
    refine ⟨g, hg, ?_, ?_⟩
    · rintro C hC D hD x y ⟨p, h, rfl⟩
      exact he C hC D hD p h x
    rintro C hC x r ⟨t, rfl, rfl⟩
    exact hp C hC t)
  exact ⟨⟨g, hg, fun C D p h x => hE C D _ _ ⟨p, h, rfl⟩⟩, fun C x => hP C _ _ ⟨x, rfl, rfl⟩⟩

/-- Extend the weighted logarithms to a number field. The rational
comparison by modular copies is required only where the weight is nonzero. -/
theorem ModularFamily.extend
    (hf : ∀ C, W C ≠ 0 → ∀ A B : Raw C.leg ℚ, (∀ x, ∃ a : 𝓞 ℚ, A.val x = (a : ℚ)) →
      (∀ x, ∃ a : 𝓞 ℚ, B.val x = (a : ℚ)) → A.ModularCopies B →
      F.eval C (ofRaw A) ≤ F.eval C (ofRaw B)) :
    ∃ G : ModularFamily K W,
      ∀ C x, W C * Real.log (G.eval C (Tensor.extend K x)) = W C * Real.log (F.eval C x) := by
  have hd (C : Config X) : ∃ f : Tensor C.leg K →+* ℝ, MonotoneMap blocked f ∧
      ∀ x, W C * Real.log (f (Tensor.extend K x)) = W C * Real.log (F.eval C x) := by
    by_cases hc : W C = 0
    · obtain ⟨f, hm⟩ := exists_modular (ι := C.leg) (K := K)
      exact ⟨f, hm, fun _ => by rw [hc, zero_mul, zero_mul]⟩
    obtain ⟨f, hm, he⟩ := extend_modular K (F.eval C) (hf C hc)
    exact ⟨f, hm, fun _ => by rw [← he]; rfl⟩
  exact ModularFamily.extend_local_prices K F hd

end
end ZilberPink.Spectrum

/-! ## Moving the positions of a compatible spectral family -/

namespace ZilberPink.Spectrum
open Tensor
noncomputable section
variable {mode : OrderKind}
variable {X : Type*} {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

abbrev Config.of (x : ι → X) : Config X := ⟨ι, x⟩

abbrev Config.pair (a b : X) := Config.of (fun i : Bool => if i then b else a)

namespace SpectralFamily
variable {K : Type*} [Field K] [NumberField K] {W : Config X → ℝ} (F : SpectralFamily K mode W)

/-- The global two-point width equals the scaled local wire distance. -/
theorem pair_width (C : Config X) (p q : C.leg) :
    W (Config.pair (C.point p) (C.point q)) = W C * wireDist (F.eval C) p q := by
  let B := Config.pair (C.point p) (C.point q)
  let φ := fun i : Bool => if i then q else p
  have h : B.point = C.point ∘ φ := funext fun i => by cases i <;> rfl
  have he := F.compatible B C φ h 2
  rw [map_ofNat, place_binary] at he
  rw [wireDist, ← mul_div_assoc, eq_div_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  exact he

theorem transport (hW : ∀ C, 0 ≤ W C) (A : Raw ι K) (f g : ι → X) :
    |F.prices (Config.of f) (ofRaw A) - F.prices (Config.of g) (ofRaw A)| ≤
      ∑ i, W (Config.pair (f i) (g i)) * Real.log (Fintype.card (A.site i)) := by
  letI : Nontrivial (ι ⊕ ι) := ⟨⟨.inl (Classical.arbitrary ι), .inr (Classical.arbitrary ι), by simp⟩⟩
  let C := Config.of (Sum.elim f g)
  let u : ι → C.leg := Sum.inl
  let v : ι → C.leg := Sum.inr
  have hu := F.compatible (Config.of f) C u rfl (ofRaw A)
  have hv := F.compatible (Config.of g) C v rfl (ofRaw A)
  have h := log_transport (F.eval C) (fun _ _ h => F.mono C _ _ (mode.of_le h)) A u v
  unfold prices
  rw [hu, hv, ← mul_sub, abs_mul, abs_of_nonneg (hW C)]
  refine (mul_le_mul_of_nonneg_left h (hW C)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← F.pair_width]
  rfl

end SpectralFamily
end
end ZilberPink.Spectrum

/-! ## Maximum width of a normalized spectral point -/

namespace ZilberPink.Spectrum
open Tensor
noncomputable section
variable {mode : OrderKind}
variable {ι : Type} {X K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field K]

theorem Tensor.width_univ (f : Tensor ι K →+* ℝ) (hm : MonotoneMap (· ≤ ·) f) :
    width f Finset.univ = 1 := by
  have h := place_nat id f hm (by norm_num : 0 < 2)
  rw [place_id, map_natCast, Finset.image_id] at h
  norm_num only [Nat.cast_ofNat] at h
  exact mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne' (h.symm.trans (one_mul _).symm)

theorem SpectralFamily.pair_le [NumberField K] {W : Config X → ℝ} (F : SpectralFamily K mode W)
    (C : Config X) (hC : 0 ≤ W C) (i j : C.leg) :
    W (Config.pair (C.point i) (C.point j)) ≤ W C := by
  have hm : MonotoneMap (· ≤ ·) (F.eval C) := fun _ _ h => F.mono C _ _ (mode.of_le h)
  have h := dist_le_width _ hm (Finset.mem_univ i) (Finset.mem_univ j)
  rw [width_univ _ hm] at h
  rw [F.pair_width]
  simpa using mul_le_mul_of_nonneg_left h hC

end
end ZilberPink.Spectrum

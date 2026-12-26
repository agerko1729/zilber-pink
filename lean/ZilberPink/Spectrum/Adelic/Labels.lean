import ZilberPink.Spectrum.Adelic.Rules

/-!
# Grouping shared labels and direct sums on a chart

The chart may group several legs at one position. Grouping
a diagonal gives the diagonal on the occupied positions
with zero padding. Thus the binomial argument of §A8 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
applies with the exponent of the occupied positions.
-/

namespace ZilberPink.Spectrum.Adelic.Chart
open Tensor Local Parity
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
  {W : Config ℂ → ℝ} {F : ModularFamily K W} (c : Chart F) {τ : ℝ} (ht : 0 < τ)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (f : ι → c.frame.leg)
  (v : Places K)
include ht

omit [Scaling K] in
theorem direct_exponent :
    Parity.exponent c.eval (c.q τ) v (Finset.univ.image f) * (c.w+τ) =
      W (Config.of (fun u : Bool × ι => c.frame.point (f u.2))) + overhead v (τ/2) := by
  let g : Bool × ι → c.frame.leg := fun u => f u.2
  have he : Finset.univ.image g = Finset.univ.image f := by
    ext j
    simp [g]
  have hp := Code.shared_price F g c.frame.point
  rw [he,c.price] at hp
  have hw : c.w * width c.eval (Finset.univ.image f) =
      W (Config.of (fun u : Bool × ι => c.frame.point (f u.2))) := by
    rw [width, ← mul_div_assoc, hp, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
    rfl
  rw [Parity.exponent, add_mul, mul_right_comm, c.width_mul τ ht, hw]
  congr 1
  cases v <;> simp only [overhead,zero_mul]
  rw [div_mul_eq_mul_div, c.q_mul τ ht]

variable (ψ : c.sample τ) (hψ : SharpLabels c.eval (c.q τ) ψ)
include hψ

open private Local.diag_val from ZilberPink.Spectrum.Local.Alphabets in
private theorem merged_label (d : ℕ) (hd : 0 < d) :
    (ψ v).eval (Raw.merge f (.diagonal d)) = (d:ℝ)^Parity.exponent c.eval (c.q τ) v (Finset.univ.image f) := by
  let S := Finset.univ.image f
  let p : ι → ↥S := fun i => ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hp : Function.Surjective p := by
    rintro ⟨j,hj⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i,rfl⟩
  let A := Scaffold.label K d S
  let B := Raw.merge f (Raw.diagonal d : Raw ι K)
  let e (j) : A.site j ↪ B.site j :=
    ⟨fun x i => x ⟨p i,i.property⟩,by
      intro x y h
      funext u
      obtain ⟨u,hu⟩ := u
      obtain ⟨i,rfl⟩ := hp u
      exact congrFun h ⟨i,hu⟩⟩
  let k := Classical.arbitrary ι
  rw [← hψ v S ⟨f k,(p k).property⟩ d hd]
  symm
  apply character_pad A B e c.eval c.mono _ (extracts_places v) (c.q_pos τ ht) (c.q_lt τ ht).le (ψ v)
  · intro x
    let y := Raw.mergeIndex Subtype.val (Raw.diagonal d : Raw ↥S K) x
    change (Raw.diagonal d : Raw ↥S K).val y = (Raw.diagonal d : Raw ι K).val (y ∘ p)
    rw [Local.diag_val (p k),Local.diag_val k]
    exact if_congr ⟨fun h i => h (p i),fun h j => by obtain ⟨i,rfl⟩ := hp j; exact h i⟩ rfl rfl
  intro x hx
  let y := Raw.mergeIndex f (Raw.diagonal d : Raw ι K) x
  change (Raw.diagonal d : Raw ι K).val y ≠ 0 at hx
  rw [Local.diag_val k] at hx
  have hy : ∀ i, y i = y k := by by_contra h; exact hx (if_neg h)
  refine ⟨fun _ _ => y k,funext fun j => funext fun i => ?_⟩
  exact (hy i).symm.trans (Raw.mergeIndex_at f _ x i)

theorem value_label (d : ℕ) (hd : 0 < d) :
    c.value τ ψ v (Raw.merge f (.diagonal d)) =
      (d:ℝ)^(W (Config.of (fun u : Bool × ι => c.frame.point (f u.2))) + overhead v (τ/2)) := by
  rw [value, merged_label c ht f v ψ hψ d hd, ← Real.rpow_mul (Nat.cast_nonneg _), direct_exponent c ht f v]

open private Local.pad_merged Local.power_merged from ZilberPink.Spectrum.Local.Alphabets in
open private Local.times_merged Local.add_merged Local.mask_merged Local.direct_max_price
  from ZilberPink.Spectrum.Local.Alphabets in
theorem value_direct (A B : Raw ι K) :
    let w := W (Config.of (fun u : Bool × ι => c.frame.point (f u.2))) + overhead v (τ/2)
    let Ψ := fun T => c.value τ ψ v (Raw.merge f T)
    if w = 0 then Ψ (A.plus B) = max (Ψ A) (Ψ B)
    else Ψ (A.plus B)^w⁻¹ = Ψ A^w⁻¹ + Ψ B^w⁻¹ := by
  let p := fun T => (ψ v).eval (Raw.merge f T)
  let u := Parity.exponent c.eval (c.q τ) v (Finset.univ.image f)
  have hq := c.q_pos τ ht
  have hq' := (c.q_lt τ ht).le
  have h := valid_weighted c.eval c.mono (Scaled.placesNorm v) hq hq'
  have hn (T) : 0 ≤ p T := ((ψ v).bounds h _).1
  have hd (d) (h : 0 < d) : p (.diagonal d) = (d:ℝ)^u := merged_label c ht f v ψ hψ d h
  have hmul := Local.times_merged c.eval c.mono hq hq' v (ψ v) f
  have hadd := Local.add_merged c.eval c.mono hq hq' v (ψ v) f
  have hmask := Local.mask_merged c.eval c.mono hq hq' v (ψ v) f
  have hpad := Local.pad_merged c.eval c.mono hq hq' v (ψ v) f
  have hw := add_pos c.pos ht
  rw [← direct_exponent c ht f v]
  let w := u * (c.w+τ)
  let Ψ := fun T => p T ^ (c.w+τ)
  change if w = 0 then Ψ (A.plus B) = max (Ψ A) (Ψ B)
    else Ψ (A.plus B)^w⁻¹ = Ψ A^w⁻¹ + Ψ B^w⁻¹
  split_ifs with hz
  · have hu := (mul_eq_zero.mp hz).resolve_right hw.ne'
    have hk := Local.direct_max_price p hn hmul (Local.power_merged c.eval c.mono hq hq' v (ψ v) f)
      hadd hmask hpad (fun d h => by rw [hd d h,hu,Real.rpow_zero]) A B
    unfold Ψ
    rw [hk,Real.rpow_max (hn A) (hn B) hw.le]
  have hu : 0 < u := lt_of_le_of_ne (exponent_nonneg c.eval c.mono _ v _ hq.le hq')
    (fun h => hz (mul_eq_zero.mpr (.inl h.symm)))
  have he (T) : Ψ T ^ w⁻¹ = p T ^ u⁻¹ := by
    unfold Ψ w
    rw [← Real.rpow_mul (hn T), mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hw.ne',one_mul]
  rw [he,he,he]
  exact direct_price p hn hmul hadd hmask hpad hu hd A B

end
end ZilberPink.Spectrum.Adelic.Chart

/-!
## Shared labels and direct sums on the whole plane

At the selected positions the scale is their spectral width
plus half the norm exponent at infinity. These rules of §§A8–A9
of OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
are closed in the topology of pointwise convergence.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

/-- Repeat positions to allow a singleton support in a configuration. -/
def labelWidth (W : Config ℂ → ℝ) (τ : ℝ) (C : Config ℂ) (v : Places K)
    (S : Finset C.leg) [Nonempty ↥S] : ℝ :=
  W (Config.of (fun u : Bool × ↥S => C.point u.2)) + Parity.overhead v (τ/2)

private theorem direct_closed {P Q R : Book K → ℝ} (hp : Continuous P) (hq : Continuous Q)
    (hr : Continuous R) {w : ℝ} (hw : 0 ≤ w) :
    IsClosed {U | if w = 0 then P U = max (Q U) (R U)
      else P U ^ w⁻¹ = Q U ^ w⁻¹ + R U ^ w⁻¹} := by
  by_cases he : w = 0
  · simp only [if_pos he]
    exact isClosed_eq hp (hq.max hr)
  simp only [if_neg he]
  have h := Real.continuous_rpow_const (inv_nonneg.mpr hw)
  exact isClosed_eq (h.comp hp) ((h.comp hq).add (h.comp hr))

namespace Evaluation
variable [Scaling K] {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (z : Evaluation F τ) (ht : 0 < τ) (C : Config ℂ) (v : Places K)
    (S : Finset C.leg) [Nonempty ↥S]
include ht

private theorem local_value {u : Point F τ} (hu : u ∈ localPoints F τ (sites C)) :
    ∃ (c : Chart F) (ψ : c.sample τ) (f : ↥S → c.frame.leg),
      Parity.SharpLabels c.eval (c.q τ) ψ ∧
      labelWidth W τ C v S =
        W (Config.of (fun i : Bool × ↥S => c.frame.point (f i.2))) + Parity.overhead v (τ/2) ∧
      ∀ T : Raw ↥S K, u.val C v (Raw.merge Subtype.val T) = c.value τ ψ v (Raw.merge f T) := by
  obtain ⟨c,ψ,hc,hψ,hr⟩ := hu
  obtain ⟨g,hg⟩ := hc.factors F (inside_sites C)
  refine ⟨c,ψ,g ∘ Subtype.val,hψ,?_,fun T => ?_⟩
  · unfold labelWidth
    rw [hg]
    rfl
  rw [hr C _ hg]
  exact c.value_relabel ht ψ v (Raw.Relabel.merge_comp Subtype.val g T)

theorem label (d : ℕ) (hd : 0 < d) :
    z.val.val C v (Scaffold.label K d S) = (d:ℝ)^labelWidth W τ C v S := by
  refine inherit F τ (isClosed_eq (continuous_coordinate C v (Scaffold.label K d S)) continuous_const)
    (sites C) ?_ z
  intro u hu
  obtain ⟨c,ψ,f,hψ,he,h⟩ := local_value ht C v S hu
  change u.val C v (Raw.merge Subtype.val (.diagonal d)) = (d:ℝ)^labelWidth W τ C v S
  rw [h,he]
  exact c.value_label ht f v ψ hψ d hd

/-- The direct sum is formed on the indicated legs, with unit
legs elsewhere. Zero arrays and coincident positions are allowed. -/
theorem direct (hw : ∀ D, 0 ≤ W D) (A B : Raw ↥S K) :
    let w := labelWidth W τ C v S
    let Ψ := fun T : Raw ↥S K => z.val.val C v (Raw.merge Subtype.val T)
    if w = 0 then Ψ (A.plus B) = max (Ψ A) (Ψ B)
    else Ψ (A.plus B)^w⁻¹ = Ψ A^w⁻¹ + Ψ B^w⁻¹ := by
  let w := labelWidth W τ C v S
  let Ψ (U : Book K) (T : Raw ↥S K) := U C v (Raw.merge Subtype.val T)
  let P := {U | if w = 0 then Ψ U (A.plus B) = max (Ψ U A) (Ψ U B)
    else Ψ U (A.plus B)^w⁻¹ = Ψ U A^w⁻¹ + Ψ U B^w⁻¹}
  have hc (T) : Continuous (fun U => Ψ U T) := continuous_coordinate C v (Raw.merge Subtype.val T)
  have hn : 0 ≤ w := add_nonneg (hw _) (by cases v <;> unfold Parity.overhead <;> positivity)
  have hp : IsClosed P := direct_closed (hc _) (hc _) (hc _) hn
  refine inherit F τ hp (sites C) ?_ z
  intro u hu
  obtain ⟨c,ψ,f,hψ,he,h⟩ := local_value ht C v S hu
  simpa only [P,Set.mem_setOf_eq,Ψ,w,he,h] using c.value_direct ht f v ψ hψ A B

/-- Tag the summands on every leg of the configuration. -/
theorem direct_full (hw : ∀ D, 0 ≤ W D) (A B : Raw C.leg K) :
    let w := W C + Parity.overhead v (τ/2)
    let Ψ := z.val.val C v
    if w = 0 then Ψ (A.plus B) = max (Ψ A) (Ψ B)
    else Ψ (A.plus B)^w⁻¹ = Ψ A^w⁻¹ + Ψ B^w⁻¹ := by
  have hn : 0 ≤ W C + Parity.overhead v (τ/2) :=
    add_nonneg (hw _) (by cases v <;> unfold Parity.overhead <;> positivity)
  refine inherit F τ (direct_closed (continuous_coordinate C v (A.plus B))
    (continuous_coordinate C v A) (continuous_coordinate C v B) hn) (sites C) ?_ z
  rintro u ⟨c,ψ,hc,hψ,hr⟩
  obtain ⟨f,hf⟩ := hc.factors F (inside_sites C)
  let x := fun i : Bool × C.leg => c.frame.point (f i.2)
  have he : W (Config.of x) = W C := le_antisymm
    (F.width_le_of_range hw x C.point (fun i => ⟨i.2,congrFun hf _⟩))
    (F.width_le_of_range hw C.point x (fun i => ⟨(false,i),(congrFun hf i).symm⟩))
  have h := c.value_direct ht f v ψ hψ A B
  rw [he] at h
  simpa only [Set.mem_setOf_eq,hr C f hf] using h

end Evaluation
end
end ZilberPink.Spectrum.Adelic

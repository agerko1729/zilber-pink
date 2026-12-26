import ZilberPink.Spectrum.Heat.Volume
import ZilberPink.Spectrum.Products.Transfer

/-!
# Registers built out of blocks of wires

Within each block the register labels are independent choices,
one per cloud site. The local maps into the ambient alphabets
need not use all letters. This includes the tagged block sums
in §B4 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Complement
open Tensor
noncomputable section
variable {κ L : Type} {H : κ → Type}

structure Blocks (u : L ↪ ∀ j, H j) where
  β : Type
  [finite : Fintype β]
  D : β → κ → Type
  [finiteD : ∀ i j, Fintype (D i j)]
  [inh : ∀ i j, Nonempty (D i j)]
  rows : (Σ i, ∀ j, D i j) ≃ L
  code : ∀ i j, D i j → H j
  word : ∀ i x, u (rows ⟨i,x⟩) = fun j => code i j (x j)

attribute [instance] Blocks.finite Blocks.finiteD Blocks.inh

namespace Blocks
variable {u : L ↪ ∀ j, H j} (B : Blocks u)

instance [Nonempty L] : Nonempty B.β := ⟨(B.rows.symm (Classical.arbitrary L)).1⟩

variable [Fintype κ] [DecidableEq κ] [Fintype L] [∀ j, Fintype (H j)]
    {K : Type*} [Field K]

private def record (u : L ↪ ∀ j, H j) (r : L) : (resource (K:=K) u).Index :=
  Option.rec r (u r)

omit [Fintype κ] [DecidableEq κ] in
private theorem array_resource :
    (Code.array K (record (K:=K) u)).val = (resource u).val := by
  classical
  funext x
  letI := Classical.decEq (resource (K:=K) u).Index
  change (∑ r, if record (K:=K) u r = x then (1:K) else 0) = _
  rw [Finset.sum_eq_single (show L from x none)]
  · refine if_congr ?_ rfl rfl
    constructor
    · exact fun h => funext fun i => (congrFun h (some i)).symm
    intro h
    funext i
    cases i
    · rfl
    exact (congrFun h _).symm
  · intro r _ hr
    exact if_neg (fun h => hr (congrFun h none))
  simp

private theorem array_star (D : κ → Type) [∀ j, Fintype (D j)] :
    ofRaw (Code.array K (record (K:=K) (Function.Embedding.refl (∀ j, D j)))) =
      ofRaw (Raw.star D) := by
  classical
  apply Tensor.eq_iff.mpr
  refine Raw.same_of_val (fun _ => Equiv.refl _) fun x => ?_
  rw [array_resource]
  refine if_congr ?_ rfl rfl
  change ((fun i => x (some i)) = x none) ↔ ∀ i, x none i = x (some i)
  exact eq_comm.trans funext_iff

open private Raw.sum_restricts from ZilberPink.Spectrum.Boundary.Types in
theorem resource_le [Nonempty κ] :
    ofRaw (resource (K:=K) u) ≤ ∑ i, ofRaw (Raw.star (B.D i)) := by
  classical
  let T := resource (K:=K) u
  let g i x := record (K:=K) u (B.rows ⟨i,x⟩)
  let C i := Code.array K (g i)
  let p (i : B.β) : T.Index → K := (C i).val
  have hs : T.val = ∑ i, p i := by
    letI := Classical.decEq T.Index
    funext x
    rw [Finset.sum_apply]
    change T.val x = ∑ i, ∑ t, if g i t = x then 1 else 0
    have hv : T.val x = ∑ r, if record (K:=K) u r = x then 1 else 0 :=
      congrFun (array_resource (K:=K) (u:=u)).symm x
    rw [hv,← B.rows.sum_comp,Fintype.sum_sigma]
  have hi (i) : ofRaw (C i) ≤ ofRaw (Raw.star (B.D i)) := by
    rw [← array_star]
    apply Tensor.restricts.mpr
    refine Code.transform K _ _ (Option.rec (fun x => B.rows ⟨i,x⟩) (B.code i)) ?_
    intro x j
    cases j
    · rfl
    exact (congrFun (B.word i x) _).symm
  calc
    ofRaw T = ofRaw {T with val := ∑ i, p i} := by rw [← hs]
    _ ≤ ∑ i, ofRaw (C i) := Raw.sum_restricts T _ _
    _ ≤ _ := by
      letI : AddLeftMono (Tensor (Option κ) K) := ⟨fun _ _ _ h => Tensor.bounded.add₂ (le_refl _) h⟩
      exact Finset.sum_le_sum fun i _ => hi i

end Blocks
end
end ZilberPink.Spectrum.Complement

/-!
## Price of supplying a register at a distant hub

The correction proportional to log dimension vanishes as the
hub recedes at fixed register. The remaining correction depends
only on the heights and number of blocks. This bound for §B4 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
uses pair distances without an exact formula for larger widths.
-/

namespace ZilberPink.Spectrum.Complement
open Tensor Real
noncomputable section

/-- A common upper bound on the slope of each block leaves only the
excess width multiplying the logarithm of the block count. -/
theorem log_sum_bound {β : Type} [Fintype β] [Nonempty β] {s w : ℝ}
    (hs : 0 < s) (hsw : s ≤ w) (x d : β → ℝ) (hx : ∀ i, 0 < x i) (hd : ∀ i, 0 < d i)
    (hb : ∀ i, w * log (x i) ≤ s * log (d i)) :
    w * log (∑ i, x i) ≤ s * log (∑ i, d i) + (w-s) * log (Fintype.card β) := by
  have hp : 1 ≤ w/s := (one_le_div hs).mpr hsw
  have hi (i) : x i ^ (w/s) ≤ d i := by
    rw [Real.rpow_def_of_pos (hx i),← Real.exp_log (hd i),Real.exp_le_exp,← mul_div_assoc]
    exact (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using hb i)
  have hm : 0 < (Fintype.card β:ℝ) := by positivity
  have hX := Finset.sum_pos (s:=Finset.univ) (fun i _ => hx i) Finset.univ_nonempty
  have hD := Finset.sum_pos (s:=Finset.univ) (fun i _ => hd i) Finset.univ_nonempty
  have hu := (rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hp (fun i _ => (hx i).le)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) (by positivity))
  rw [Finset.card_univ] at hu
  have hl := Real.log_le_log (rpow_pos_of_pos hX _) hu
  rw [log_rpow hX,log_mul (by positivity) hD.ne',log_rpow hm] at hl
  field_simp at hl
  linarith only [hl]

variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
    (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (h : κ → ℝ) {a : ℝ}

open private Curvature.width_le_sum from ZilberPink.Spectrum.Curvature.Rays in
include F hw hd in
theorem width_bound (ha : 0 < a) :
    W ((Placement.plane h).config a) ≤ a + ∑ j, |h j| := by
  refine (Curvature.width_le_sum 0 F hw hd _).trans_eq ?_
  change (∑ i : Option κ, dist ((Placement.plane h).site a i) 0) = _
  rw [Fintype.sum_option]
  simp [Placement.site,Placement.plane,Complex.norm_def,Complex.normSq_apply,← pow_two,
    Real.sqrt_sq_eq_abs,abs_of_pos ha]

open private Heat.plane_dist Heat.quadratic from ZilberPink.Spectrum.Heat.Volume in
omit [DecidableEq κ] [Nonempty κ] in
private theorem distance_bound (ha : 0 < a) (i : κ) :
    dist (a:ℂ) ((Placement.plane h).cloud i) ≤ a + (∑ j, (h j)^2)/(2*a) := by
  change dist (⟨a,0⟩ : ℂ) ⟨0,h i⟩ ≤ _
  rw [Heat.plane_dist,sub_zero,zero_sub,neg_sq]
  refine (Heat.quadratic ha _).trans (add_le_add_right ?_ a)
  exact div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun j _ => sq_nonneg (h j)) (Finset.mem_univ i)) (by positivity)

variable {L : Type} [Fintype L] [Nonempty L] {H : κ → Type} [∀ j, Fintype (H j)]
    {u : L ↪ ∀ j, H j}

theorem Blocks.resource_bound (B : Blocks u) (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b) (h : κ → ℝ) (ha : 0 < a) :
    F.prices ((Placement.plane h).config a) (ofRaw (resource u)) ≤
      (a + (∑ j, (h j)^2)/(2*a)) * log (Fintype.card L) + (∑ j, |h j|) * log (Fintype.card B.β) := by
  classical
  let C := (Placement.plane h).config a
  let f : Tensor (Option κ) K →+* ℝ := F.eval C
  have hf : MonotoneMap (· ≤ ·) f := fun _ _ ht => F.mono C _ _ (blocked_of_le ht)
  let s := min (W C) (a + (∑ j, (h j)^2)/(2*a))
  have has : a ≤ s := le_min ((Placement.plane h).width_lower F hw hd a ha)
    (le_add_of_nonneg_right (by positivity))
  have hs (j : κ) : W C * wireDist f none (some j) ≤ s := by
    rw [← F.pair_width C none (some j)]
    exact le_min (F.pair_le C (hw C) _ _) ((hd _ _).le.trans (distance_bound h ha j))
  let x i := f (ofRaw (Raw.star (B.D i)))
  let d i := (Fintype.card (∀ j, B.D i j) : ℝ)
  have pos {T : Raw (Option κ) K} (ht : ofRaw T ≠ 0) : 0 < f (ofRaw T) :=
    zero_lt_one.trans_le (by simpa using hf _ _ (bounded.one ht))
  have hT : ofRaw (resource (K:=K) u) ≠ 0 := by
    let i := Classical.arbitrary L
    exact (Tensor.nonzero_iff _).mpr ⟨Option.rec i (u i),by simp [resource,Raw.rows]⟩
  have hb (i) : W C * log (x i) ≤ s * log (d i) := by
    rw [show log (x i) = _ from Raw.star_value (B.D i) f hf,
      show log (d i) = _ from (cloud_log_dim (B.D i) (Fintype.equivFin _)).symm,
      Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs j) (log_natCast_nonneg _)
  have he : ∑ i, d i = (Fintype.card L:ℝ) := by
    rw [← Fintype.card_congr B.rows,Fintype.card_sigma,Nat.cast_sum]
  have hsum : f (ofRaw (resource u)) ≤ ∑ i, x i := by
    simpa only [map_sum] using hf _ _ B.resource_le
  calc
    _ ≤ W C * log (∑ i, x i) := mul_le_mul_of_nonneg_left (log_le_log (pos hT) hsum) (hw C)
    _ ≤ s * log (∑ i, d i) + (W C-s) * log (Fintype.card B.β) :=
      log_sum_bound (ha.trans_le has) (min_le_left _ _) x d (fun i => pos (Raw.star_ne _))
        (fun i => Nat.cast_pos.mpr Fintype.card_pos) hb
    _ ≤ _ := by
      rw [he]
      refine add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (log_natCast_nonneg _))
        (mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _))
      exact (sub_le_sub_left has _).trans (sub_le_iff_le_add'.mpr (width_bound F hw hd h ha))

end
end ZilberPink.Spectrum.Complement

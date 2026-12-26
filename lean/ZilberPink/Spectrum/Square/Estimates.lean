import ZilberPink.Spectrum.Lifting.Transfer
import ZilberPink.Spectrum.Lifting.Grid
import ZilberPink.Spectrum.Boundary.Discard
import ZilberPink.Spectrum.Local.Balance

/-!
# Trace bounds for the discarded grid terms

The norm bound decays quadratically in the batch size. It absorbs
both the archimedean precision and the cost of returning to the
unscaled absolute value at each of the finitely many chosen primes.
-/

namespace ZilberPink.Spectrum.Lift
open NumberField Filter
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

def toPlace {S : Finset (FinitePlace K)} : InfinitePlace K ⊕ ↥S → Places K :=
  Sum.map id Subtype.val

private theorem quadratic (a b : ℝ) : ∀ᶠ J : ℕ in atTop, a*J+b ≤ 10*(J:ℝ)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max a b)
  filter_upwards [eventually_ge_atTop (N+1)] with J hJ
  have hx : max a b ≤ (J:ℝ) := hN.le.trans (Nat.cast_le.mpr (by omega))
  have h : (1:ℝ) ≤ J := Nat.one_le_cast.mpr (by omega)
  have ha := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hx) (Nat.cast_nonneg (α:=ℝ) J)
  nlinarith only [ha,h,(le_max_right _ _).trans hx]

variable [Scaling K]

private theorem small_of_norm (S : Finset (FinitePlace K)) (c : ℕ) (W : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∀ {τ : Type} [Fintype τ] [DecidableEq τ]
      (R : Raw τ K) (V : InfinitePlace K ⊕ ↥S → ∀ n, (R.power n).Index → K) (n : ℕ),
      (∀ w : FinitePlace K, w (2:K) < 1 → w ∈ S) →
      (∀ w : FinitePlace K, w ∉ S → ∀ x, w (R.val x) ≤ 1) →
      (∀ v, (Scaled.placesNorm (toPlace v)).norm {R.power n with val := (R.power n).val - V v n} ≤
        Real.exp (-10*(J:ℝ)^2*n)) → Small R S V (c*J) (W*J) n := by
  have hf : ∀ᶠ J : ℕ in atTop, ∀ w : S,
      -((c:ℝ)*J+2)*Real.log (Scaled.finiteAbs w.val 2) ≤ 10*(J:ℝ)^2 := by
    apply eventually_all.mpr
    intro w
    let a := Real.log (Scaled.finiteAbs w.val 2)
    filter_upwards [quadratic (-c*a) (-2*a)] with J h
    change -((c:ℝ)*J+2)*a ≤ _
    linarith only [h]
  filter_upwards [quadratic (2*c+W) 23,hf] with J ha hf
  intro τ _ _ R V n h2 hR hV
  refine ⟨fun w => ?_,fun w y => ?_,fun w hw y => ?_⟩
  · have h := hV (.inl w)
    change Real.sqrt (∑ y, ‖w.embedding ((R.power n).val y - V (.inl w) n y)‖^2) ≤ _ at h
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),← Real.exp_nat_mul] at hs
    refine hs.trans (Real.exp_le_exp.mpr ?_)
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n),
      mul_nonneg (sq_nonneg (J:ℝ)) (Nat.cast_nonneg (α:=ℝ) n)]
  · let g := Scaled.finiteAbs w.val
    let b := (R.power n).val y - V (.inr w) n y
    have hx : g b ≤ Real.exp (-10*(J:ℝ)^2*n) :=
      ((LocalNorm.maximum g).entry_le {R.power n with val := (R.power n).val - V (.inr w) n} y).trans
        (hV (.inr w))
    have hu : g b ≤ g ((2:K)^((c*J+2)*n)) := by
      rw [map_pow,← Real.exp_log (g.pos two_ne_zero),← Real.exp_nat_mul]
      refine hx.trans (Real.exp_le_exp.mpr ?_)
      push_cast
      dsimp only [g]
      linarith only [mul_le_mul_of_nonneg_right (hf w) (Nat.cast_nonneg (α:=ℝ) n)]
    rw [← map_pow]
    exact (Real.rpow_le_rpow_iff (w.val.val.nonneg _) (w.val.val.nonneg _) (inv_pos.mpr (Scaling.pos w.val))).mp hu
  have hb : 1 ≤ w (2:K) := le_of_not_gt fun ht => hw (h2 w ht)
  refine le_trans ?_ (one_le_pow₀ hb)
  change w.val (∏ j, R.val (fun i => y i j)) ≤ 1
  rw [map_prod]
  exact Finset.prod_le_one (fun _ _ => w.val.nonneg _) (fun _ _ => hR w hw _)

/-- The threshold on J is independent of the grid, its assigned legs,
the two arrays at each place, and the power length. -/
theorem grid_small (S : Finset (FinitePlace K)) (c : ℕ) (W : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∀ {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
      {t : ℕ} (B : Raw τ K) (ψ : Fin t → κ → τ) (A : Raw κ K)
      (e z : InfinitePlace K ⊕ ↥S → A.Index → K) (α : ℚ),
      (J:ℝ)^2/2 ≤ t →
      (∀ w : FinitePlace K, w (2:K) < 1 → w ∈ S) →
      (∀ w : FinitePlace K, w ∉ S → ∀ x, w ((Raw.grid B ψ A).val x) ≤ 1) →
      (∀ v, e v + z v = A.val) →
      (∀ v : InfinitePlace K ⊕ ↥S, Real.log ((Scaled.placesNorm (toPlace v)).norm B) ≤ 39*(J:ℝ)^2) →
      (∀ v, ∃ E Z : ℝ, (Scaled.placesNorm (toPlace v)).norm {A with val := e v} ≤ Real.exp E ∧
        (Scaled.placesNorm (toPlace v)).norm {A with val := z v} ≤ Real.exp Z ∧
        E ≤ -100 ∧ (1-(α:ℝ))*E+α*Z ≤ -100) →
      ∀ n, Small (Raw.grid B ψ A) S (fun v => selected B ψ A (e v) (z v) α) (c*J) (W*J) n := by
  filter_upwards [small_of_norm S c W] with J hJ
  intro τ κ _ _ _ _ t B ψ A e z α ht h2 hR hez hB hmix n
  refine hJ _ _ n h2 hR fun v => ?_
  let F : LocalNorm τ K := Scaled.placesNorm (toPlace v)
  let F' : LocalNorm κ K := Scaled.placesNorm (toPlace v)
  have hmerge b T : F.norm (Raw.merge (ψ b) T) = F'.norm T := by
    cases v with
    | inl w => exact LocalNorm.archimedean_merge w.embedding (ψ b) T
    | inr w => exact LocalNorm.maximum_merge (Scaled.finiteAbs w.val) (ψ b) T
  obtain ⟨E,Z,he,hz,hE,hm⟩ := hmix v
  have hs := Raw.gridSum_add B ψ A (e v) (z v) (hez v) n (fun k => (t:ℚ)*α*n ≤ k)
  have hp (k : ℕ) : (¬ (t:ℚ)*α*n ≤ k) ↔ (k:ℝ) < (α:ℝ)*n*t := by
    rw [not_le,show (α:ℝ)*n*t = t*α*n by ring]
    norm_cast
  have hi : ((Raw.grid B ψ A).power n).val - selected B ψ A (e v) (z v) α n =
      Raw.gridSum B ψ A (e v) (z v) n (fun k => (k:ℝ) < (α:ℝ)*n*t) := by
    rw [selected,← hs,add_sub_cancel_left]
    simp only [Raw.gridSum,hp]
  change F.norm {(Raw.grid B ψ A).power n with val :=
    (((Raw.grid B ψ A).power n).val - selected B ψ A (e v) (z v) α n)} ≤ _
  rw [hi]
  exact F.grid_discard_scale F' B ψ A (e v) (z v) hmerge he hz hE hm n J ht (hB v)

end
end ZilberPink.Spectrum.Lift

/-!
## Closing the comparison on the retained sites

The window at which the selected products are cheap belongs to
the ordinary spectrum. Its center has to be monotone even for
blocked comparison in order to obtain a contradiction.
-/

namespace ZilberPink.Spectrum.TileFamily
open Tensor NumberField
noncomputable section
variable {ι τ κ β : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Fintype τ] [DecidableEq τ] [Nontrivial τ] [Fintype κ] [DecidableEq κ] [Nontrivial κ]
  [Fintype β] [Field K] [NumberField K]
  (S : TileFamily ι τ κ β K)
  {p : spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop)}
  {U : Set (spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop))}
  {W h H M w E Z : ℝ} {J t : ℕ} {α : ℚ} (s : BoundaryTest p U W (2*h+H) M)
  (C D Y : Raw ι K) (a : (Fin s.m × β) ≃ Fin t)

omit [NumberField K] in
theorem strict_grid (e z : S.tile.Index → K) (hC : ofRaw C = s.C) (hY : ofRaw Y = s.Y)
    (hW : 0 < W) (hJ : 0 < J) (hw : 1 ≤ w)
    (hsize : W * Real.log S.retainedSize ≤ J*M)
    (hcard : (Fintype.card β:ℝ)*(H-98*w) ≤ (J:ℝ)^2*(H-11))
    (hupper : ∀ p ∈ U, Nonempty (S.Upper e z J p W h w E Z))
    (hα : 0 < α) (hα' : α < 1)
    (hz : ofRaw {S.tile with val := z} ≠ 0 → Z ≤ H-100*w)
    (hmix : ofRaw {S.tile with val := e} ≠ 0 → ofRaw {S.tile with val := z} ≠ 0 →
      (1-(α:ℝ))*E + α*Z ≤ H-100*w) :
    Lift.StrictGrid S.retained (D.power J) (Y.power J) (S.base C J s.m) (S.locations a) S.tile e z α := by
  intro σ l hl M' v b hb hd f hf
  let i (x : σ) (j : Fin s.m) (y : β) := (v x (a (j,y))).val
  let B (x : σ) := ofRaw {(D.power J).power (l x) with
    val := Lift.applyBlock S.retained (D.power J) (S.array a C J) (l x) (M' x)
      (Raw.gridType (S.base C J s.m) (S.locations a) S.tile e z (l x) (v x))}
  have hi (x j y) : i x j y ≤ l x := Nat.le_of_lt_succ (v x (a (j,y))).isLt
  have he (x) : weight α (l x) (i x) = Lift.cost α (v x) := weight_eq a α _ _
  have hc (x) : S.Closure e z J s.m s.C (l x) (i x) (B x) := by
    rw [← hC]
    apply S.closure_of_type a C J
    exact Lift.restrict_block _ _ _ _ _ _
  rw [Tensor.power, hY]
  exact S.strict e z s hW hJ hw hsize hcard hupper hα hα' hz hmix B l hl i hi hc b hb
    (by simpa only [he] using hd) f hf

end
end ZilberPink.Spectrum.TileFamily

/-!
## The square estimates required for the height argument

The bounds below are used in the arithmetic implication.
Square.Amplification proves them on a minimal modular plane,
adapting §A4 of OpenAI, *Adelic comparison for tensors and
Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Square
open Tensor NumberField Filter Scaled
noncomputable section
variable {ι τ κ β : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Fintype τ] [DecidableEq τ] [Nontrivial τ] [Fintype κ] [DecidableEq κ] [Nontrivial κ]
  [Fintype β] [Field K] [NumberField K] [Scaling K]

abbrev Points (ι : Type) (K : Type*) [Fintype ι] [DecidableEq ι] [Field K] :=
  spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop)

/-- A certificate for one scale. The lower bound must hold at
all modular extensions. The upper extension can be chosen
separately for each ordinary point and pair of alternatives. -/
structure Bounds (S : TileFamily ι τ κ β K)
    (f : Tensor κ K →+* ℝ) (V w W h M : ℝ) (U : Set (Points ι K))
    (A : Finset (FinitePlace K)) (e z : InfinitePlace K ⊕ ↥A → S.tile.Index → K)
    (ε : ℝ) (J : ℕ) : Prop where
  nonzero : S.total ≠ 0
  integral : ∀ x, ∃ a : 𝓞 K, S.scaffold.val x = (a:K)
  norm_le : ∀ v : InfinitePlace K ⊕ ↥A, Real.log ((Scaled.placesNorm (Lift.toPlace v)).norm S.scaffold) ≤ ε*J^2
  size_le : W * Real.log S.retainedSize ≤ J*M
  many : (J:ℝ)^2/2 ≤ Fintype.card β
  card_le : (Fintype.card β:ℝ)*(tilePrice f V S.tile-98*w) ≤ (J:ℝ)^2*(tilePrice f V S.tile-11)
  lower : ∀ F : Tensor τ K →+* ℝ, MonotoneMap blocked F → ∀ g ∈ U,
    let b := width F (Finset.univ.image S.retained)
    0 < b → (∀ a, Real.log (F (place S.retained a)) = b * Real.log (g.val a)) →
      b * J * (2*h+tilePrice f V S.tile-1) ≤ W * Real.log (F S.total)
  upper : ∀ v p, p ∈ U → Nonempty (S.Upper (e v) (z v) J p W h w
    (tilePrice f V {S.tile with val := e v}) (tilePrice f V {S.tile with val := z v}))

/-- The retained tensor spectrum and its window are fixed first.
It suffices to obtain arbitrarily large scales for each required
scaffold norm estimate. -/
def Amplifies (f : Tensor κ K →+* ℝ) (V w : ℝ) (A : Finset (FinitePlace K))
    (T : Raw κ K) (e z : InfinitePlace K ⊕ ↥A → T.Index → K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nontrivial ι)
    (W h M : ℝ) (p : Points ι K) (U : Set (Points ι K)),
    0 < W ∧ 2 < 2*h+tilePrice f V T ∧ 2*h+tilePrice f V T < M ∧
    (∀ a b, blocked a b → p.val a ≤ p.val b) ∧ IsOpen U ∧ p ∈ U ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ J : ℕ in atTop,
      ∃ (τ β : Type) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Nontrivial τ) (_ : Fintype β)
        (B : Raw τ K) (r : ι ↪ τ) (g : β → κ → τ) (s : ∀ x i j, r i ≠ g x j),
        Bounds ⟨B,T,r,g,s⟩ f V w W h M U A e z ε J

end
end ZilberPink.Spectrum.Square

/-!
## Bounds for the retained factor and the scaffold
-/

namespace ZilberPink.Spectrum.Square
open Tensor NumberField Filter Scaled
noncomputable section
variable {ι τ κ β : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Fintype τ] [DecidableEq τ] [Nontrivial τ] [Fintype κ] [DecidableEq κ] [Nontrivial κ]
  [Fintype β] [Field K] [NumberField K] [Scaling K]

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] [NumberField K] [Scaling K] in
theorem integral_power (Y : Raw ι K) (hY : ∀ x, ∃ a : 𝓞 K, Y.val x = (a:K)) (J : ℕ) :
    ∀ x, ∃ a : 𝓞 K, (Y.power J).val x = (a:K) := by
  choose a ha using hY
  intro x
  refine ⟨∏ j, a (fun i => x i j), ?_⟩
  change (∏ j : Fin J, Y.val (fun i => x i j)) = algebraMap (𝓞 K) K _
  simp only [ha, map_prod]

omit [Nontrivial ι] [Nontrivial τ] in
theorem merge_norm (v : Places K) (r : ι → τ) (X : Raw ι K) :
    (Scaled.placesNorm v).norm (Raw.merge r X) = (Scaled.placesNorm v).norm X := by
  cases v with
  | inl w => exact LocalNorm.archimedean_merge _ _ _
  | inr w => exact LocalNorm.maximum_merge _ _ _

omit [Nontrivial ι] [Nontrivial τ] [Fintype κ] [DecidableEq κ] [Nontrivial κ] [Fintype β] in
theorem base_norm (S : TileFamily ι τ κ β K) (C : Raw ι K) (m J : ℕ) (v : Places K)
    (hs : Real.log ((Scaled.placesNorm v).norm S.scaffold) ≤ (1/((m:ℝ)+1))*J^2)
    (hc : Real.log ((Scaled.placesNorm v).norm C) ≤ J) :
    Real.log ((Scaled.placesNorm v).norm (S.base C J m)) ≤ 39*(J:ℝ)^2 := by
  rw [TileFamily.base, LocalNorm.times, merge_norm, LocalNorm.power, LocalNorm.power]
  by_cases hz : (Scaled.placesNorm v).norm S.scaffold ^ m * (Scaled.placesNorm v).norm C ^ J = 0
  · rw [hz,Real.log_zero]
    positivity
  rw [Real.log_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz),Real.log_pow,Real.log_pow]
  have he : (m:ℝ)*(1/((m:ℝ)+1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg J),
    mul_le_mul_of_nonneg_right he (sq_nonneg (J:ℝ)),sq_nonneg (J:ℝ)]

omit [Fintype τ] [Nontrivial ι] [Nontrivial τ] [Nontrivial κ] [Fintype β] in
theorem array_integral (S : TileFamily ι τ κ β K) (C : Raw ι K) {m t : ℕ}
    (E : (Fin m × β) ≃ Fin t) (J : ℕ) (v : FinitePlace K)
    (hB : ∀ x, ∃ a : 𝓞 K, S.scaffold.val x = (a:K))
    (hC : ∀ x, ∃ a : 𝓞 K, C.val x = (a:K))
    (hT : (Scaled.placesNorm (.inr v)).norm S.tile ≤ 1) :
    ∀ x, v ((S.array E C J).val x) ≤ 1 := by
  rw [Scaled.finite_norm] at hT
  have ht : (Spectrum.placesNorm (.inr v)).norm S.tile ≤ 1 := by
    simpa using (Real.rpow_inv_le_iff_of_pos ((Spectrum.placesNorm (.inr v)).nonneg S.tile)
      zero_le_one (Scaling.pos v)).mp hT
  intro x
  let y := fun i => (x i).1
  let u (b : Fin t) : S.tile.Index := fun i => (x (S.locations E b i)).2 b ⟨i,rfl⟩
  obtain ⟨a,ha⟩ := integral_power S.scaffold hB m (fun i => (y i).1)
  obtain ⟨b,hb⟩ := integral_power C hC J (fun i => (y (S.retained i)).2 ⟨i,rfl⟩)
  change v.val ((S.scaffold.power m).val _ * (C.power J).val _ * ∏ j, S.tile.val (u j)) ≤ 1
  rw [ha,hb,map_mul,map_mul,map_prod]
  apply mul_le_one₀ (mul_le_one₀ (FinitePatch.integral_le v a) (v.val.nonneg _) (FinitePatch.integral_le v b))
    (Finset.prod_nonneg fun _ _ => v.val.nonneg _)
  exact Finset.prod_le_one (fun _ _ => v.val.nonneg _)
    (fun j _ => ((Spectrum.placesNorm (.inr v)).entry_le S.tile (u j)).trans ht)

end
end ZilberPink.Spectrum.Square

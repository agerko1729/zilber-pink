import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import ZilberPink.Spectrum.Boundary.Simulation
import ZilberPink.Spectrum.Boundary.Selection
import ZilberPink.Spectrum.Boundary.Rank

/-!
# A margin for chunks with prescribed counts

In §§A3 and A5 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, a bound on a mixture of two tile values pays for the
type count and the error of spectral extension. The estimate below
retains the signed excess of the count over its threshold. Excesses
can cancel between chunks of different lengths.
-/

namespace ZilberPink.Spectrum.ChunkMargin
open Filter
open scoped Topology

/-- The two inequalities use one slope. A branch that vanishes
imposes no condition on its logarithmic value. -/
theorem slope {eLive zLive : Prop} {e z H w α : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hz : zLive → z ≤ H-100*w)
    (hmix : eLive → zLive → (1-α)*e + α*z ≤ H-100*w) :
    ∃ g : ℝ, 0 ≤ g ∧ (eLive → e ≤ H-100*w+α*g) ∧
      (zLive → z ≤ H-100*w-(1-α)*g) := by
  by_cases h : zLive
  · have ht : 0 < 1-α := sub_pos.mpr hα'
    let g := (H-100*w-z)/(1-α)
    have he : (1-α)*g = H-100*w-z := mul_div_cancel₀ _ ht.ne'
    refine ⟨g, div_nonneg (sub_nonneg.mpr (hz h)) ht.le, fun h' => ?_, fun _ => ?_⟩
    · apply (mul_le_mul_iff_right₀ ht).mp
      calc
        (1-α)*e ≤ H-100*w-α*z := (le_sub_iff_add_le).mpr (hmix h' h)
        _ = (1-α)*(H-100*w+α*g) := by rw [mul_add, mul_left_comm (1-α) α, he]; ring
    · rw [he, sub_sub_cancel]
  let g := max 0 (e-(H-100*w)) / α
  refine ⟨g, div_nonneg (le_max_left _ _) hα.le, fun _ => ?_, fun h' => (h h').elim⟩
  rw [show α*g = max 0 (e-(H-100*w)) from mul_div_cancel₀ _ hα.ne']
  linarith only [le_max_right 0 (e-(H-100*w))]

/-- Sum the local estimates over the tiles and copies, keeping the weight
term even when the chunk itself has negative weight. -/
theorem sum_bound {β : Type*} [Fintype β] {m J ℓ : ℕ} (hJ : 0 < J)
    {H w α g : ℝ} (hw : 1 ≤ w)
    (hcard : (Fintype.card β:ℝ)*(H-98*w) ≤ (J:ℝ)^2*(H-11))
    (δ : β → ℝ) (hδ : ∑ x, δ x ≤ (Fintype.card β:ℝ))
    (i : Fin m → β → ℕ) (hi : ∀ j x, i j x ≤ ℓ) (b : Fin m → β → ℝ)
    (hcost : ∀ j x, b j x ≤
      ((ℓ:ℝ)*w*Real.log 2 + (ℓ-i j x:ℕ)*(H-100*w+α*g+δ x) +
        i j x*(H-100*w-(1-α)*g+δ x))/J) :
    (∑ j, ∑ x, b j x) ≤ (m:ℝ)*ℓ*J*(H-11) -
      (g/J)*(∑ j, ∑ x, ((i j x:ℝ)-α*ℓ)) := by
  have hJ' : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have htype : (ℓ:ℝ)*w*Real.log 2 ≤ (ℓ:ℝ)*w := by
    simpa using mul_le_mul_of_nonneg_left hlog (mul_nonneg (Nat.cast_nonneg ℓ) (zero_le_one.trans hw))
  have hx (j : Fin m) (x : β) :
      b j x ≤ (ℓ:ℝ)/J*(H-99*w+δ x) - (g/J)*((i j x:ℝ)-α*ℓ) := by
    refine (hcost j x).trans ?_
    rw [Nat.cast_sub (hi j x)]
    calc
      _ ≤ ((ℓ:ℝ)*w + ((ℓ:ℝ)-i j x)*(H-100*w+α*g+δ x) +
        i j x*(H-100*w-(1-α)*g+δ x))/J :=
          div_le_div_of_nonneg_right (add_le_add_left (add_le_add_left htype _) _) hJ'.le
      _ = _ := by ring
  have htiles : (∑ x, (H-99*w+δ x)) ≤ (J:ℝ)^2*(H-11) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine le_trans ?_ hcard
    have h := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (Fintype.card β))
    linarith only [h, hδ]
  have hcopy : (ℓ:ℝ)/J*(∑ x, (H-99*w+δ x)) ≤ (ℓ:ℝ)*J*(H-11) := by
    refine (mul_le_mul_of_nonneg_left htiles (by positivity)).trans_eq ?_
    field_simp
  have hrow (j : Fin m) :
      (∑ x, b j x) ≤ (ℓ:ℝ)*J*(H-11) - (g/J)*(∑ x, ((i j x:ℝ)-α*ℓ)) := by
    refine (Finset.sum_le_sum (fun x _ => hx j x)).trans ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact sub_le_sub_right hcopy _
  refine (Finset.sum_le_sum (fun j _ => hrow j)).trans_eq ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- The margin holds eventually, regardless of the sign of the
reference value minus the tile allowance. -/
theorem eventually_card {H w : ℝ} (hw : 1 ≤ w) {N : ℕ → ℕ}
    (hN : Tendsto (fun J : ℕ => (N J:ℝ)/(J:ℝ)^2) atTop (𝓝 1)) :
    ∀ᶠ J : ℕ in atTop, (N J:ℝ)*(H-98*w) ≤ (J:ℝ)^2*(H-11) := by
  have hlt : (1:ℝ)*(H-98*w) < H-11 := by linarith only [hw]
  filter_upwards [(hN.mul_const (H-98*w)).eventually_lt_const hlt, eventually_gt_atTop 0] with J hj hJ
  rw [div_mul_eq_mul_div] at hj
  rw [mul_comm ((J:ℝ)^2)]
  exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hJ) _)).mp hj.le

end ZilberPink.Spectrum.ChunkMargin

/-!
## From estimates on the square to strict comparison on the retained sites

This proves the upper estimates in §A5 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*, from the scaffold and extension
bounds in §A4.
-/

namespace ZilberPink.Spectrum
open Tensor
noncomputable section

/-- A finite scaffold and tile placements. Retained sites have
trivial tile legs. No metric conditions are implicit. -/
structure TileFamily (ι τ κ β : Type) (K : Type*) where
  scaffold : Raw τ K
  tile : Raw κ K
  retained : ι ↪ τ
  hidden : β → κ → τ
  separate : ∀ x i j, retained i ≠ hidden x j

namespace TileFamily
variable {ι τ κ β : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Fintype τ] [DecidableEq τ] [Nontrivial τ] [Fintype κ] [DecidableEq κ] [Nontrivial κ]
  [Fintype β] [Field K]
variable (S : TileFamily ι τ κ β K)
local notation "B" => Tensor ι K
local notation "T" => Tensor τ K
variable (e z : S.tile.Index → K)

/-- The full product before subdivision by the number of z factors. -/
def total : T := ofRaw S.scaffold * ∏ x, place (S.hidden x) (ofRaw S.tile)

def part (l i : ℕ) : Tensor κ K :=
  ofRaw {S.tile.power l with val := Raw.typeSum S.tile e z l i}

def weight (α : ℚ) (l : ℕ) {m : ℕ} (i : Fin m → β → ℕ) : ℚ :=
  ∑ j, ∑ x, ((i j x : ℚ) - α*l)

/-- An arbitrary restriction of the prescribed types and scaffold
with only the retained legs remaining. -/
def Closure (J m : ℕ) (C : B) (l : ℕ) (i : Fin m → β → ℕ) (A : B) : Prop :=
  place S.retained A ≤ ofRaw S.scaffold ^ (l*m) *
    (∏ u : Fin m × β, place (S.hidden u.2) (S.part e z l (i u.1 u.2))) *
    place S.retained (C^(J*l))

/-- The upper extension at a single ordinary boundary point. -/
structure Upper (J : ℕ) (p : spectrum ((· ≤ ·) : B → B → Prop))
    (W h w E Z : ℝ) where
  f : T →+* ℝ
  mono : MonotoneMap (· ≤ ·) f
  a : ℝ
  pos : 0 < a
  agrees : ∀ t : B, a * Real.log (f (place S.retained t)) = W * Real.log (p.val t)
  scaffold_le : a * Real.log (f (ofRaw S.scaffold)) ≤ (2*h+1)*J
  width_le : ∀ x, J * (a * width f (Finset.univ.image (S.hidden x))) ≤ w
  error : β → ℝ
  average : ∑ x, error x ≤ (Fintype.card β : ℝ)
  left_le : ∀ x, ofRaw {S.tile with val := e} ≠ 0 →
    J * (a * Real.log (f (place (S.hidden x) (ofRaw {S.tile with val := e})))) ≤ E + error x
  right_le : ∀ x, ofRaw {S.tile with val := z} ≠ 0 →
    J * (a * Real.log (f (place (S.hidden x) (ofRaw {S.tile with val := z})))) ≤ Z + error x

variable {J m l : ℕ} {W H w h E Z M : ℝ} {α : ℚ}
variable {p : spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop)}

omit [Nontrivial ι] in
private theorem eval_log_power (x : B) (n : ℕ) :
    Real.log (p.val (x^n)) = n * Real.log (p.val x) := by
  obtain ⟨f, _, he⟩ := p.property
  rw [← he, map_pow, Real.log_pow]

def retainedSize : ℕ := ∏ a, Fintype.card (S.scaffold.site (S.retained a))

omit [Nontrivial τ] [Nontrivial κ] in
theorem far {i : Fin m → β → ℕ} {C A : B} (hA : S.Closure e z J m C l i A)
    (hW : 0 < W) (hs : W * Real.log S.retainedSize ≤ J*M) :
    W * Real.log (p.val A) ≤ l * (J * (W * Real.log (p.val C) + m*M)) := by
  have h := retained_log S.retained S.retained.injective S.scaffold (l*m)
    (fun u : Fin m × β => S.hidden u.2) (fun u => S.part e z l (i u.1 u.2))
    (fun u => S.separate u.2) A (C^(J*l)) hA p
  rw [eval_log_power] at h
  simp only [Nat.cast_mul] at h
  unfold retainedSize at hs
  linarith only [mul_le_mul_of_nonneg_left h hW.le,
    mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ l*m by positivity)]

theorem near (L : S.Upper e z J p W h w E Z) (hJ : 0 < J) (hw : 1 ≤ w)
    (hcard : (Fintype.card β:ℝ)*(H-98*w) ≤ (J:ℝ)^2*(H-11))
    {g : ℝ} (he : ofRaw {S.tile with val := e} ≠ 0 → E ≤ H-100*w+α*g)
    (hz : ofRaw {S.tile with val := z} ≠ 0 → Z ≤ H-100*w-(1-(α:ℝ))*g)
    {i : Fin m → β → ℕ} (hi : ∀ j x, i j x ≤ l)
    {C A : B} (hA : S.Closure e z J m C l i A) (hn : A ≠ 0) :
    W * Real.log (p.val A) ≤ l * (J * (W * Real.log (p.val C) + m*(2*h+H-10))) -
      (g/J) * (weight α l i:ℝ) := by
  let ψ (u : Fin m × β) := S.hidden u.2
  let X (u : Fin m × β) := S.part e z l (i u.1 u.2)
  have hl := extended_log S.retained S.scaffold (l*m) ψ X A (C^(J*l)) hA p L.f L.mono L.pos L.agrees
  have hX (j : Fin m) (x : β) : X (j,x) ≠ 0 :=
    nonzero_of_placed_product S.retained ψ X hn hA (j,x)
  let b (j : Fin m) (x : β) := L.a * Real.log (L.f (place (S.hidden x) (S.part e z l (i j x))))
  have hh := ChunkMargin.sum_bound (α := (α:ℝ)) (g := g) hJ hw hcard L.error L.average i hi b
    (fun j x => Raw.typeSum_bound S.tile e z l (i j x) (S.hidden x) L.f L.mono L.pos.le hJ
      (L.width_le x) (fun hx => (L.left_le x hx).trans (add_le_add_left (he hx) _))
      (fun hx => (L.right_le x hx).trans (add_le_add_left (hz hx) _)) (hX j x))
  rw [eval_log_power, Fintype.sum_prod_type] at hl
  change W * Real.log (p.val A) ≤ (l*m:ℕ) * _ + (∑ j, ∑ x, b j x) +
    W*((J*l:ℕ) * Real.log (p.val C)) at hl
  simp only [Nat.cast_mul] at hl
  simp only [weight, Rat.cast_sum, Rat.cast_sub, Rat.cast_natCast, Rat.cast_mul]
  linarith only [hl, hh, mul_le_mul_of_nonneg_left L.scaffold_le (show (0:ℝ) ≤ l*m by positivity)]

variable {f₀ : spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop)}
    {U : Set (spectrum ((· ≤ ·) : Tensor ι K → Tensor ι K → Prop))}

/-- The estimates on the scaffold and on extensions from §A4
suffice for the third comparison in §A5. The signed weights are
tested only on the entire multiset. -/
theorem strict (s : BoundaryTest f₀ U W (2*h+H) M)
    (hW : 0 < W) (hJ : 0 < J) (hw : 1 ≤ w)
    (hsize : W * Real.log S.retainedSize ≤ J*M)
    (hcard : (Fintype.card β:ℝ)*(H-98*w) ≤ (J:ℝ)^2*(H-11))
    (hupper : ∀ p ∈ U, Nonempty (S.Upper e z J p W h w E Z))
    (hα : 0 < α) (hα' : α < 1)
    (hz : ofRaw {S.tile with val := z} ≠ 0 → Z ≤ H-100*w)
    (hmix : ofRaw {S.tile with val := e} ≠ 0 → ofRaw {S.tile with val := z} ≠ 0 →
      (1-(α:ℝ))*E + α*Z ≤ H-100*w)
    {σ : Type*} (A : σ → B) (l : σ → ℕ) (hl : ∀ j, 0 < l j)
    (i : σ → Fin s.m → β → ℕ) (hi : ∀ x j y, i x j y ≤ l x)
    (hA : ∀ x, S.Closure e z J s.m s.C (l x) (i x) (A x))
    (v : Multiset σ) (hv : v ≠ 0) (hd : 0 ≤ (v.map (fun j => weight α (l j) (i j))).sum)
    (f : B →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) :
    f (v.map A).prod < f ((s.Y^J) ^ (v.map l).sum) := by
  obtain ⟨g, hg, hge, hgz⟩ := ChunkMargin.slope (Rat.cast_pos.mpr hα)
    (by exact_mod_cast hα' : (α:ℝ) < 1) hz hmix
  refine s.strict_products A l _ hW hJ hl ?_ ?_ v hv hd f hf
  · intro p hp
    obtain ⟨L⟩ := hupper p hp
    refine ⟨g / J, div_nonneg hg (Nat.cast_nonneg _), fun x hn => ?_⟩
    exact S.near e z L hJ hw hcard hge hgz (hi x) (hA x) hn
  exact fun _ _ x _ => S.far e z (hA x) hW hsize

open scoped NumberField in
/-- Exact integral simulation in the prescribed output formats.
In §A5 one takes D to be the Jth power of an integral
representative of the demand tensor. -/
theorem simulate [NumberField K] (s : BoundaryTest f₀ U W (2*h+H) M)
    (hW : 0 < W) (hJ : 0 < J) (hw : 1 ≤ w)
    (hsize : W * Real.log S.retainedSize ≤ J*M)
    (hcard : (Fintype.card β:ℝ)*(H-98*w) ≤ (J:ℝ)^2*(H-11))
    (hupper : ∀ p ∈ U, Nonempty (S.Upper e z J p W h w E Z))
    (hα : 0 < α) (hα' : α < 1)
    (hz : ofRaw {S.tile with val := z} ≠ 0 → Z ≤ H-100*w)
    (hmix : ofRaw {S.tile with val := e} ≠ 0 → ofRaw {S.tile with val := z} ≠ 0 →
      (1-(α:ℝ))*E + α*Z ≤ H-100*w)
    {σ : Type} [Finite σ] (D Y : Raw ι K) (hY : ofRaw Y = s.Y)
    (l : σ → ℕ) (hl : ∀ j, 0 < l j) (A : ∀ j, (D.power (l j)).Index → K)
    (i : σ → Fin s.m → β → ℕ) (hi : ∀ x j y, i x j y ≤ l x)
    (hA : ∀ x, S.Closure e z J s.m s.C (l x) (i x) (ofRaw (D.chunk l A x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C d k : ℕ) (F : Finset (𝓞 K)), 0 < C ∧ 0 < k ∧
      ∀ {n q : ℕ} (u : Fin q → σ) (a : (Σ j : Fin q, Fin (l (u j))) ≃ Fin n),
        0 ≤ ∑ j, weight α (l (u j)) (i (u j)) →
        ∃ (r t : ℕ) (L : Fin t → Raw.Maps D (Y.power J) n), r ≤ n ∧
          (t:ℝ) ≤ C * Real.exp (ε*n) ∧
          (∀ seeds : List (List (Fin n)),
            (∀ v ∈ seeds, ∀ x ∈ v, ∀ y ∈ v, (a.symm x).1 = (a.symm y).1) →
            ∀ j, Raw.Factors seeds d F (L j)) ∧
          ∀ x, D.chunkVal l A u a x = ((k:K)^r)⁻¹ * ∑ j, Raw.response (L j) x := by
  have hs := S.strict e z s hW hJ hw hsize hcard hupper hα hα' hz hmix
    (fun x => ofRaw (D.chunk l A x)) l hl i hi hA
  have he : ofRaw (Y.power J) = s.Y^J := by rw [Tensor.power, hY]
  have hy : ofRaw (Y.power J) ≠ 0 := by
    obtain ⟨f, hf, _⟩ := f₀.property
    have hpos : 0 < f s.Y := zero_lt_one.trans_le (by simpa using hf _ _ s.Y_one)
    intro hzero
    have hh := congrArg f (he.symm.trans hzero)
    rw [map_pow, map_zero] at hh
    exact (pow_pos hpos J).ne' hh
  exact Raw.chunk_simulation D (Y.power J) l (fun j => weight α (l j) (i j)) A
    hl hy (by simpa only [he] using hs) hε

end TileFamily
end
end ZilberPink.Spectrum

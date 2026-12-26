import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ZilberPink.Spectrum.Splitting
import ZilberPink.Spectrum.Crossing.Identity
import ZilberPink.Spectrum.Crossing.Rates
import ZilberPink.Spectrum.FamilyExtension

/-! # The four-terminal inequality for two cuts -/

namespace ZilberPink.Spectrum.Curvature
noncomputable section

variable {X : Type*}

def via (D : X → X → ℝ) (t u v : ℝ) (a b c d p q : X) : ℝ :=
  t * (D a p + D b q) + u * (D c p + D d q) + v * D p q

def Crosses (D : X → X → ℝ) : Prop :=
  ∀ (t u δ : ℝ), 0 < t → 0 < u → |δ| < t^2+u^2 →
    ∀ a b c d p q r s,
      t * D a b + u * D c d ≤
        max (via D t u (Real.sqrt (t^2+u^2+δ)) a b c d p q)
            (via D t u (Real.sqrt (t^2+u^2-δ)) a b d c r s)

end
end ZilberPink.Spectrum.Curvature

/-!
## Transport and rank of a four-leg tensor

Group the first and third legs and the second and fourth legs.
An intermediate label in a matrix factorization bounds the
rank after grouping.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {X Y Z U V τ : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
  {K : Type*} [Field K]

def fourSites (a b c d : τ) : Bool ⊕ Bool → τ :=
  Sum.elim (fun i => if i then b else a) (fun i => if i then d else c)

namespace Raw

def four (H : X → Y → Z → U → K) : Raw (Bool ⊕ Bool) K where
  site
    | .inl false => X
    | .inl true => Y
    | .inr false => Z
    | .inr true => U
  finite
    | .inl false => inferInstanceAs (Fintype X)
    | .inl true => inferInstanceAs (Fintype Y)
    | .inr false => inferInstanceAs (Fintype Z)
    | .inr true => inferInstanceAs (Fintype U)
  val x := H (x (.inl false)) (x (.inl true)) (x (.inr false)) (x (.inr true))

theorem four_rank (H : X → Y → Z → U → K) (L : X → Z → V → K) (R : Y → U → V → K)
    (h : ∀ x y z u, H x y z u = ∑ k, L x z k * R y u k) :
    (merge (Sum.elim id id) (four H)).Restr (diagonal (Fintype.card V)) := by
  let e := (Fintype.equivFin V).symm
  let A := merge (Sum.elim id id) (four H)
  let f : ∀ i, A.site i → Fin (Fintype.card V) → K
    | false, x, k => L (x ⟨.inl false, rfl⟩) (x ⟨.inr false, rfl⟩) (e k)
    | true, x, k => R (x ⟨.inl true, rfl⟩) (x ⟨.inr true, rfl⟩) (e k)
  refine ⟨f, fun x => ?_⟩
  change H _ _ _ _ = (diagonal (Fintype.card V)).eval (fun i => f i (x i))
  rw [eval_diagonal, h, ← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.prod_bool, mul_comm]
  rfl

end Raw

namespace Tensor
variable [Fintype τ] [DecidableEq τ]

theorem four_bound (f : Tensor τ K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
    (H : X → Y → Z → U → K) (L : X → Z → V → K) (R : Y → U → V → K)
    (h : ∀ x y z u, H x y z u = ∑ k, L x z k * R y u k) (a b c d p q : τ) :
    Real.log (f (place (fourSites a b c d) (ofRaw (Raw.four H)))) ≤
      wireDist f a p * Real.log (Fintype.card X) + wireDist f b q * Real.log (Fintype.card Y) +
      wireDist f c p * Real.log (Fintype.card Z) + wireDist f d q * Real.log (Fintype.card U) +
      wireDist f p q * Real.log (Fintype.card V) := by
  letI : Nonempty τ := ⟨p⟩
  let g := fun i : Bool => if i then q else p
  have hm := log_mono f hf (place_mono g (restricts.mpr (Raw.four_rank H L R h)))
  have he : g ∘ Sum.elim id id = fourSites p q p q := funext fun i => by cases i <;> rfl
  rw [←place_mk, place_comp, he, diagonal, log_wire_label f hf] at hm
  have ht := le_of_abs_le (log_transport f hf (Raw.four H) (fourSites a b c d) (fourSites p q p q))
  rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_bool] at ht
  change _ - _ ≤
    (wireDist f b q * Real.log (Fintype.card Y) + wireDist f a p * Real.log (Fintype.card X)) +
    (wireDist f d q * Real.log (Fintype.card U) + wireDist f c p * Real.log (Fintype.card Z)) at ht
  linarith only [hm, ht]

end Tensor
end
end ZilberPink.Spectrum

/-!
## Splitting two independent wires across two different cuts

An entrywise sum is a restriction of the direct sum. Its log
value is bounded by the larger of the costs plus the log of two.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {X Z τ : Type} [Fintype X] [Fintype Z] {K : Type*} [Field K]

private def flipSites := fourSites (Sum.inl false) (.inl true) (.inr true) (.inr false)

namespace Raw
open private diagonal_bool from ZilberPink.Spectrum.Splitting

private theorem four_flip (H : X → X → Z → Z → K) :
    (four (fun x y z u => H x y u z)).Restr (merge flipSites (four H)) := by
  let A := four (fun x y z u => H x y u z)
  let t : ∀ i, A.site (flipSites i) → (four H).site i
    | .inl false, x => x
    | .inl true, x => x
    | .inr false, x => x
    | .inr true, x => x
  exact restr_of_val (fun _ x i => t i ((congrArg A.site i.2.symm).mp x)) fun _ => rfl

variable [DecidableEq X] [DecidableEq Z]

private theorem paired_wires :
    (four (fun (x y : X) (z u : Z) => if x=y ∧ z=u then (1:K) else 0)).Same
      ((diagonal (Fintype.card X)).external (diagonal (Fintype.card Z))) := by
  let e := Fintype.equivFin X
  let g := Fintype.equivFin Z
  refine same_of_val (fun i => match i with
    | .inl false => e
    | .inl true => e
    | .inr false => g
    | .inr true => g) fun x => ?_
  simp only [external, diagonal_bool]
  change (if _ then (1:K) else 0) =
    (if e (x (.inl false)) = e (x (.inl true)) then 1 else 0) *
      (if g (x (.inr false)) = g (x (.inr true)) then 1 else 0)
  simp only [Equiv.apply_eq_iff_eq, ite_and, ite_mul, one_mul, zero_mul]

end Raw

namespace Tensor
variable [Fintype τ] [DecidableEq τ] (f : Tensor τ K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
include hf

private theorem log_two_terms [Nonempty τ] (x y : Tensor τ K) :
    Real.log (f (x+y)) ≤ Real.log 2 + max (Real.log (f x)) (Real.log (f y)) := by
  have hp (z : Tensor τ K) : 0 ≤ f z := by simpa using hf _ _ (bounded.zero z)
  rw [map_add]
  rcases (add_nonneg (hp x) (hp y)).eq_or_lt with hz | hz
  · rw [←hz, Real.log_zero]
    exact add_nonneg (Real.log_nonneg (by norm_num)) ((log_nonneg f hf x).trans (le_max_left _ _))
  rw [Real.log_le_iff_le_exp hz, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2), two_mul]
  have he (z : Tensor τ K) : f z ≤ Real.exp (Real.log (f z)) := by
    rcases (hp z).eq_or_lt with hz | hz
    · rw [←hz]; exact (Real.exp_pos _).le
    rw [Real.exp_log hz]
  exact add_le_add ((he x).trans (Real.exp_le_exp.mpr (le_max_left _ _)))
    ((he y).trans (Real.exp_le_exp.mpr (le_max_right _ _)))

variable [DecidableEq X] [DecidableEq Z] [Nonempty X] [Nonempty Z]

theorem log_paired_wires (a b c d : τ) :
    Real.log (f (place (fourSites a b c d)
      (ofRaw (Raw.four (fun (x y : X) (z u : Z) => if x=y ∧ z=u then 1 else 0))))) =
      wireDist f a b * Real.log (Fintype.card X) + wireDist f c d * Real.log (Fintype.card Z) := by
  have hn (g : Bool → τ) (n : ℕ) (h : 0 < n) : f (place g (n : Tensor Bool K)) ≠ 0 := by
    have he := hf _ _ (place_mono g (bounded.nat (show 1 ≤ n from h)))
    rw [Nat.cast_one, place_one, map_one] at he
    exact (zero_lt_one.trans_le he).ne'
  rw [eq_iff.mpr Raw.paired_wires, fourSites, place_external, diagonal, diagonal, map_mul,
    Real.log_mul (hn _ _ Fintype.card_pos) (hn _ _ Fintype.card_pos), log_wire_label f hf, log_wire_label f hf]

theorem cross_bound {V V' : Type} [Fintype V] [Fintype V']
    (L R : X → Z → V → K) (L' R' : X → Z → V' → K)
    (h : ∀ x y z u, (if x=y ∧ z=u then 1 else 0) =
      (∑ k, L x z k * R y u k) + ∑ k, L' x u k * R' y z k)
    (a b c d p q p' q' : τ) :
    wireDist f a b * Real.log (Fintype.card X) + wireDist f c d * Real.log (Fintype.card Z) ≤
      Real.log 2 + max
        (wireDist f a p * Real.log (Fintype.card X) + wireDist f b q * Real.log (Fintype.card X) +
         wireDist f c p * Real.log (Fintype.card Z) + wireDist f d q * Real.log (Fintype.card Z) +
         wireDist f p q * Real.log (Fintype.card V))
        (wireDist f a p' * Real.log (Fintype.card X) + wireDist f b q' * Real.log (Fintype.card X) +
         wireDist f d p' * Real.log (Fintype.card Z) + wireDist f c q' * Real.log (Fintype.card Z) +
         wireDist f p' q' * Real.log (Fintype.card V')) := by
  letI : Nonempty τ := ⟨a⟩
  let g := fourSites a b c d
  let H := fun x y z u => ∑ k, L x z k * R y u k
  let J := fun x y z u => ∑ k, L' x z k * R' y u k
  let A := Raw.four H
  let B := Raw.four (fun x y z u => J x y u z)
  let P := Raw.four (fun (x y : X) (z u : Z) => if x=y ∧ z=u then (1:K) else 0)
  have he : P.Restr (A.plus B) :=
    Raw.restr_of_sum (fun _ x => x) (fun _ x => x) (fun _ => h _ _ _ _)
  have hs := (place_mono g (restricts.mpr he)).trans (place_add_le g (ofRaw A) (ofRaw B))
  have hl := (log_mono f hf hs).trans (log_two_terms f hf _ _)
  have ht := log_mono f hf (place_mono g (restricts.mpr (Raw.four_flip J)))
  have hg : g ∘ flipSites = fourSites a b d c := by funext i; rcases i with (_|_)|(_|_) <;> rfl
  rw [←place_mk, place_comp, hg] at ht
  rw [←log_paired_wires f hf a b c d]
  exact hl.trans (add_le_add_right (max_le_max
    (four_bound f hf H L R (fun _ _ _ _ => rfl) a b c d p q)
    (ht.trans (four_bound f hf J L' R' (fun _ _ _ _ => rfl) a b d c p' q'))) _)

end Tensor
end
end ZilberPink.Spectrum

/-!
## From integral crossings to an inequality on distances

The identity of the two routed arrays holds after mapping the
integers to any field. The cost of adding the arrays disappears
on dividing by the scale of the terminal log dimensions.
-/

namespace ZilberPink.Spectrum
open Curvature Filter
noncomputable section
variable {mode : OrderKind}

namespace Tensor
open Fermion
variable {K : Type*} [Field K] {τ : Type} [Fintype τ] [DecidableEq τ]
  (f : Tensor τ K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
include hf

private theorem finite_cross (E H n : ℕ) (hH : 0 < H) (k : ℤ) (a b c d p q r s : τ) :
    let t := Real.log ((count H - 1 : ℕ) : ℝ) / n
    let u := Real.log (count E : ℝ) / n
    t * wireDist f a b + u * wireDist f c d ≤ Real.log 2 / n +
      max (via (wireDist f) t u (Real.log (crossSize E H k) / n) a b c d p q)
          (via (wireDist f) t u (Real.log (crossSize E H (-k)) / n) a b d c r s) := by
  obtain ⟨L, R, L', R', h⟩ := crossing E H k
  have h₁ : Fintype.card (NonemptyState H) = count H - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (mem_states.mpr (by simp [energy]))]
    rfl
  have h₂ : Fintype.card ↥(states E) = count E := Fintype.card_coe _
  have h₃ (v : ℤ) : Fintype.card (Bridge E H v) = crossSize E H v := by
    simp only [Bridge, Port, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, crossSize, count]
    ring
  letI : Nonempty (NonemptyState H) := Fintype.card_pos_iff.mp (by
    rw [h₁]
    have ht := count_mono (show 1 ≤ H from hH)
    rw [count_one] at ht
    omega)
  letI : Nonempty ↥(states E) := Fintype.card_pos_iff.mp (h₂.symm ▸ count_pos E)
  have he := cross_bound f hf (fun x z k => (L x z k : K)) (fun x z k => (R x z k : K))
    (fun x z k => (L' x z k : K)) (fun x z k => (R' x z k : K))
    (fun x y z u => by
      simpa only [Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_sum, Int.cast_mul, Int.cast_add]
        using congrArg (fun m : ℤ => (m : K)) (h x y z u).symm)
    a b c d p q r s
  rw [h₁, h₂, h₃, h₃] at he
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hh := div_le_div_of_nonneg_right he hn
  rw [add_div (Real.log 2), ←max_div_div_right hn] at hh
  dsimp only [via]
  convert hh using 1
  · ring
  congr 2 <;> ring

theorem crosses : Crosses (wireDist f) := by
  intro t u δ ht hu hd a b c d p q r s
  obtain ⟨H, E, k, hH, hT, hU, hV, hW⟩ := crossing_growth ht hu hd
  let D := wireDist f
  have hl := (hT.mul_const (D a b)).add (hU.mul_const (D c d))
  have hv := ((hT.mul_const (D a p + D b q)).add (hU.mul_const (D c p + D d q))).add (hV.mul_const (D p q))
  have hw := ((hT.mul_const (D a r + D b s)).add (hU.mul_const (D d r + D c s))).add (hW.mul_const (D r s))
  have hr := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add (hv.max hw)
  rw [zero_add] at hr
  exact le_of_tendsto_of_tendsto' hl hr fun n => finite_cross f hf (E n) (H n) n (hH n) (k n) a b c d p q r s

end Tensor

namespace SpectralFamily
variable {K X : Type*} [Field K] [NumberField K] [PseudoMetricSpace X]
  {W : Config X → ℝ} (F : SpectralFamily K mode W)
include F

theorem crosses (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b) :
    Crosses (dist : X → X → ℝ) := by
  intro t u δ ht hu hδ a b c d p q r s
  let z : Fin 8 → X := ![a, b, c, d, p, q, r, s]
  let C := Config.of z
  let f : Tensor (Fin 8) K →+* ℝ := F.eval C
  let D (i j : Fin 8) := dist (z i) (z j)
  have he (i j) : D i j = W C * Tensor.wireDist f i j :=
    (hd _ _).symm.trans (F.pair_width C i j)
  have hf : MonotoneMap (· ≤ ·) f := fun _ _ h => F.mono C _ _ (mode.of_le h)
  have h := Tensor.crosses f hf t u δ ht hu hδ 0 1 2 3 4 5 6 7
  have hm := mul_le_mul_of_nonneg_left h (hW C)
  rw [mul_max_of_nonneg _ _ (hW C)] at hm
  change t * D 0 1 + u * D 2 3 ≤
    max (via D t u (Real.sqrt (t^2+u^2+δ)) 0 1 2 3 4 5)
        (via D t u (Real.sqrt (t^2+u^2-δ)) 0 1 3 2 6 7)
  simp only [via, he]
  unfold via at hm
  convert hm using 1
  · ring
  congr 1 <;> ring

end SpectralFamily

end
end ZilberPink.Spectrum

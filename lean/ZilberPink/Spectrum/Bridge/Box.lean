import ZilberPink.Spectrum.Bridge.Matches
import ZilberPink.ThermalBox

/-!
# Tiling translated copies for the phase comparison

The right bit of each interior pair lies to the left of
the matched left bit in the next cell. Interchanging them
moves both in their intended directions. Each lattice edge
also carries a midpoint leg. The remaining displacement
is exactly that of the unused boundary bits.

See §A10 of OpenAI, *Adelic comparison for tensors and
Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Phase.Tiling
open Thermal
noncomputable section
variable {ι : Type} {k n : ℕ} (t : Fin (k+1) × Bool ↪ ι)

abbrev Site (k n : ℕ) (ι : Type) := (Box.Cell k n × ι) ⊕ Box.Edge k n

private def face (b : Bool) : Fin n → Fin (n+1) := if b then Fin.castSucc else Fin.succ

private theorem face_injective (b : Bool) : Function.Injective (face (n:=n) b) := by
  cases b
  · exact Fin.succ_injective _
  exact Fin.castSucc_injective _

/-- The right port is in the preceding cell. No port is used twice. -/
def ports : Box.Edge k n × Option Bool ↪ Site k n ι where
  toFun z := z.2.elim (.inr z.1)
    (fun b => .inl ((Box.port (face b) z.1).2, t (z.1.1,b)))
  inj' := by
    rintro ⟨e,_|b⟩ ⟨e',_|b'⟩ h
    · exact congrArg (fun x => (x,none)) (Sum.inr.inj h)
    · cases h
    · cases h
    obtain ⟨hx,hi⟩ := Prod.mk.inj (Sum.inl.inj h)
    obtain ⟨he,rfl⟩ := Prod.mk.inj (t.injective hi)
    have hu := Box.port_injective (face_injective b) (Prod.ext he hx)
    exact congrArg (fun x => (x,some b)) hu

theorem port_bit (e : Box.Edge k n) (b : Bool) :
    ∃ c, ports t (e,some b) = .inl (c,t (e.1,b)) := ⟨_,rfl⟩

variable (x : ι → ℂ) (g : ℝ)

def position (c : Box.Cell k n) : ℂ :=
  Box.position (fun i => x (t (i,false))) (fun i => x (t (i,true))) g c

/-- Changing the underlying placement leaves the translations
and the midpoints fixed. -/
def placed (y : ι → ℂ) : Site k n ι → ℂ := Sum.elim
  (fun z => y z.2 + position t x g z.1)
  (fun e => x (t (e.1,true)) + position t x g (Box.port Fin.castSucc e).2 + (g:ℂ)/2)

abbrev initial : Site k n ι → ℂ := placed t x g x

theorem endpoints (e : Box.Edge k n) :
    initial t x g (ports t (e,some false)) = initial t x g (ports t (e,some true)) + g := by
  have h := (Box.matching (fun i => x (t (i,false))) (fun i => x (t (i,true))) g).2.2 e
  change x _ + position t x g _ = (x _ + position t x g _) + g
  rw [add_comm (x _) (position _ _ _ _), add_comm (x _) (position _ _ _ _)]
  exact h

theorem midpoint (e : Box.Edge k n) :
    initial t x g (ports t (e,none)) = initial t x g (ports t (e,some true)) + (g:ℂ)/2 := rfl

theorem half_distances (hg : 0 ≤ g) (e : Box.Edge k n) :
    dist (initial t x g (ports t (e,some true))) (initial t x g (ports t (e,none))) = g/2 ∧
    dist (initial t x g (ports t (e,none))) (initial t x g (ports t (e,some false))) = g/2 := by
  have h (z : ℂ) : dist z (z + (g:ℂ)/2) = g/2 := by
    simp [dist_eq_norm, abs_of_nonneg hg]
  rw [midpoint,endpoints]
  refine ⟨h _,?_⟩
  let z := initial t x g (ports t (e,some true))
  rw [show z + (g:ℂ) = (z + (g:ℂ)/2) + (g:ℂ)/2 by ring]
  exact h _

variable [DecidableEq ι]

/-- Full displacement in one cell. -/
def shifted (i : ι) : ℂ :=
  if ∃ a, t (a,true) = i then x i + g else if ∃ a, t (a,false) = i then x i - g else x i

theorem shifted_bit (a : Fin (k+1)) (b : Bool) :
    shifted t x g (t (a,b)) = x (t (a,b)) + if b then (g:ℂ) else -(g:ℂ) := by
  cases b <;> simp [shifted, t.injective.eq_iff, sub_eq_add_neg]

theorem shifted_free (i : ι) (hi : ∀ a, t a ≠ i) : shifted t x g i = x i := by
  simp [shifted,hi]

abbrev goal : Site k n ι → ℂ := placed t x g (shifted t x g)
abbrev matched : Site k n ι → ℂ := moved (ports t) (initial t x g) g Finset.univ

theorem goal_bit (c : Box.Cell k n) (a : Fin (k+1)) (b : Bool) :
    goal t x g (.inl (c,t (a,b))) = initial t x g (.inl (c,t (a,b))) +
      if b then (g:ℂ) else -(g:ℂ) := by
  change shifted t x g (t (a,b)) + position t x g c = _
  rw [shifted_bit]
  exact add_right_comm _ _ _

theorem matched_bit (e : Box.Edge k n) (b : Bool) :
    matched t x g (ports t (e,some b)) = goal t x g (ports t (e,some b)) := by
  exact (moved_hit (ports t) (initial t x g) g _ e (Finset.mem_univ _) b).trans
    (goal_bit t x g (Box.port (face b) e).2 e.1 b).symm

private def allBits : Box.Cell k n × (Fin (k+1) × Bool) ↪ Site k n ι where
  toFun z := .inl (z.1, t z.2)
  inj' _ _ h := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Sum.inl.inj h)
    exact Prod.ext h₁ (t.injective h₂)

private def matchedBits : Box.Edge k n × Bool ↪ Site k n ι where
  toFun z := ports t (z.1,some z.2)
  inj' _ _ h := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((ports t).injective h)
    exact Prod.ext h₁ (Option.some.inj h₂)

private theorem unused_count :
    ((Finset.univ.map (allBits (n:=n) t)) \ (Finset.univ.map (matchedBits t))).card =
      2 * Box.missed k n := by
  have hs : Finset.univ.map (matchedBits (n:=n) t) ⊆ Finset.univ.map (allBits t) := by
    intro i hi
    obtain ⟨⟨e,b⟩,_,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_map.mpr ⟨((Box.port (face b) e).2, (e.1,b)),Finset.mem_univ _,rfl⟩
  rw [Finset.card_sdiff_of_subset hs, Nat.sub_eq_iff_eq_add (Finset.card_le_card hs)]
  simp only [Finset.card_map, Finset.card_univ]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hc := (Box.counts k n).2.2
  calc
    _ = 2*((k+1)*Fintype.card (Box.Cell k n)) := by ring
    _ = _ := by rw [← hc]; ring

/-- The dimensions on every other leg, including the midpoints,
are arbitrary. Both sides of each unmatched pair contribute. -/
theorem boundary_cost [Fintype ι] (hg : 0 ≤ g) (d : Site k n ι → ℕ)
    (hd : ∀ c j, d (.inl (c,t j)) = 2) :
    ∑ i, dist (goal t x g i) (matched t x g i) * Real.log (d i) =
      2 * Box.missed k n * g * Real.log 2 := by
  let A := Finset.univ.map (allBits (n:=n) t)
  let B := Finset.univ.map (matchedBits (n:=n) t)
  have h (i : Site k n ι) : dist (goal t x g i) (matched t x g i) * Real.log (d i) =
      if i ∈ A \ B then g * Real.log 2 else 0 := by
    by_cases hb : i ∈ B
    · rw [if_neg (fun h => (Finset.mem_sdiff.mp h).2 hb)]
      obtain ⟨⟨e,b⟩,_,rfl⟩ := Finset.mem_map.mp hb
      change dist (goal t x g (ports t (e,some b))) (matched t x g (ports t (e,some b))) * _ = _
      rw [matched_bit,dist_self,zero_mul]
    have he : matched t x g i = initial t x g i :=
      moved_free (ports t) _ _ _ i (fun e _ b hi => hb (Finset.mem_map.mpr ⟨(e,b),Finset.mem_univ _,hi.symm⟩))
    rw [he]
    by_cases ha : i ∈ A
    · rw [if_pos (Finset.mem_sdiff.mpr ⟨ha,hb⟩)]
      obtain ⟨⟨c,a,b⟩,_,rfl⟩ := Finset.mem_map.mp ha
      change dist (goal t x g (.inl (c,t (a,b)))) (initial t x g (.inl (c,t (a,b)))) *
        Real.log (d (.inl (c,t (a,b)))) = _
      rw [hd,goal_bit,dist_eq_norm,add_sub_cancel_left]
      cases b <;> simp [abs_of_nonneg hg]
    rw [if_neg (fun h => ha (Finset.mem_sdiff.mp h).1)]
    have heq : goal t x g i = initial t x g i := by
      rcases i with ⟨c,j⟩ | e
      · change shifted t x g j + _ = x j + _
        rw [shifted_free t x g j (fun a hj => ha (Finset.mem_map.mpr
          ⟨(c,a),Finset.mem_univ _,congrArg (fun i => Sum.inl (c,i)) hj⟩))]
      rfl
    rw [heq,dist_self,zero_mul]
  simp_rw [h]
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,
    show (A \ B).card = 2 * Box.missed k n from unused_count t, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem transport [Fintype ι] [Nontrivial (Site k n ι)] (hg : 0 ≤ g)
    {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ} {mode : OrderKind}
    (F : SpectralFamily K mode W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (A : Raw (Site k n ι) K) (hA : ∀ c j, Fintype.card (A.site (.inl (c,t j))) = 2) :
    F.prices (Config.of (goal t x g)) (Tensor.ofRaw A) ≤
      F.prices (Config.of (matched t x g)) (Tensor.ofRaw A) + 2 * Box.missed k n * g * Real.log 2 := by
  have h := F.transport hw A (goal t x g) (matched t x g)
  simp_rw [hd] at h
  rw [boundary_cost t x g hg (fun i => Fintype.card (A.site i)) hA] at h
  exact sub_le_iff_le_add'.mp (le_of_abs_le h)

end
end ZilberPink.Spectrum.Phase.Tiling

/-!
## Translated copies on the lattice box

Each cell contains an independent copy of the input.
Every edge starts with a one-dimensional midpoint leg.
The geometric price and the aggregate local price are
additive on this product. For the latter, translation
invariance is a property of the law.

See §A10 of OpenAI, *Adelic comparison for tensors and
Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Phase.Tiling
open Thermal Tensor Adelic MeasureTheory
noncomputable section
variable {K : Type*} [Field K]

section
variable {ι O : Type} [Fintype O] [DecidableEq O]

private def stack (X : O → Regular ι K) : Regular ι K :=
  ⟨Parity.stack fun i => (X i).val, by
    choose x hx using fun i => (X i).property
    exact ⟨fun j i => x i j,Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩⟩

variable (Ψ : Raw ι K → ℝ)
    (h₁ : Ψ .one = 0)
    (hm : ∀ X Y : Regular ι K, Ψ (X.val.times Y.val) = Ψ X.val + Ψ Y.val)
    (hr : ∀ X Y : Raw ι K, X.Relabel Y → Ψ X = Ψ Y)
include h₁ hm hr

private theorem stack_fin {n : ℕ} (X : Fin n → Regular ι K) :
    Ψ (stack X).val = ∑ i, Ψ (X i).val := by
  induction n with
  | zero =>
    have he : (stack X).val.Relabel .one :=
      ⟨fun i => Equiv.ofUnique (∀ j, (X j).val.site i) Unit,fun _ => by simp [stack,Parity.stack,Raw.one]⟩
    rw [hr _ _ he,h₁,Fin.sum_univ_zero]
  | succ n ih =>
    have he : (stack X).val.Relabel ((X 0).val.times (stack fun i : Fin n => X i.succ).val) :=
      ⟨fun i => (Fin.consEquiv (fun j => (X j).val.site i)).symm,fun _ => Fin.prod_univ_succ _⟩
    rw [hr _ _ he,hm,ih,Fin.sum_univ_succ]

private theorem stack_sum (X : O → Regular ι K) :
    Ψ (stack X).val = ∑ i, Ψ (X i).val := by
  let e := (Fintype.equivFin O).symm
  have he : (stack X).val.Relabel (stack (X ∘ e)).val := Parity.stack_reindex e _
  rw [hr _ _ he,stack_fin Ψ h₁ hm hr]
  exact e.sum_comp (fun i => Ψ (X i).val)

end

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def cell {k n : ℕ} (c : Box.Cell k n) (i : ι) : Site k n ι := .inl (c,i)

private def copy {k n : ℕ} (X : Regular ι K) (c : Box.Cell k n) : Regular (Site k n ι) K :=
  ⟨Raw.merge (cell c) X.val, by
    obtain ⟨x,hx⟩ := X.property
    exact ⟨fun _ i => x i,hx⟩⟩

def batch (k n : ℕ) (X : Regular ι K) : Regular (Site k n ι) K := stack (copy X)

variable {k n : ℕ}

theorem batch_dim (X : Regular ι K) (c : Box.Cell k n) (i : ι) :
    Fintype.card ((batch k n X).val.site (.inl (c,i))) = Fintype.card (X.val.site i) := by
  let e : (batch k n X).val.site (.inl (c,i)) ≃ X.val.site i :=
    { toFun := fun x => x c ⟨i,rfl⟩
      invFun := fun y d j => (congrArg X.val.site (Prod.mk.inj (Sum.inl.inj j.2)).2.symm).mp y
      left_inv := by
        intro x
        funext d ⟨j,hj⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj hj)
        rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

theorem batch_midpoint (X : Regular ι K) (e : Box.Edge k n) :
    Fintype.card ((batch k n X).val.site (.inr e)) = 1 := by
  obtain ⟨x,_⟩ := (batch k n X).property
  letI : Unique ((batch k n X).val.site (.inr e)) :=
    { default := x (.inr e)
      uniq := fun _ => by funext c ⟨j,hj⟩; cases hj }
  exact Fintype.card_unique

instance [Nontrivial ι] : Nontrivial (Site k n ι) := by
  obtain ⟨i,j,h⟩ := exists_pair_ne ι
  let c : Box.Cell k n := fun _ => 0
  exact ⟨⟨.inl (c,i),.inl (c,j),fun he => h (Prod.mk.inj (Sum.inl.inj he)).2⟩⟩

variable [Nontrivial ι]
    [NumberField K] {W : Config ℂ → ℝ} (F : ModularFamily K W)
    (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (t : Fin (k+1) × Bool ↪ ι) (x : ι → ℂ) (g : ℝ) (y : ι → ℂ) (X : Regular ι K)
include hw hd

open private Parity.prices_mul from ZilberPink.Spectrum.Parity.Amplification in
theorem batch_prices :
    F.prices (Config.of (placed (n:=n) t x g y)) (ofRaw (batch k n X).val) =
      Fintype.card (Box.Cell k n) * F.prices (Config.of y) (ofRaw X.val) := by
  let C := Config.of (placed (n:=n) t x g y)
  let Ψ (A : Raw C.leg K) := F.prices C (ofRaw A)
  have h₁ : Ψ .one = 0 := by simp [Ψ,SpectralFamily.prices,Tensor.one]
  have hm (A B : Regular C.leg K) : Ψ (A.val.times B.val) = Ψ A.val + Ψ B.val :=
    Parity.prices_mul F C ((nonzero_iff _).mpr A.property) ((nonzero_iff _).mpr B.property)
  have hr (A B : Raw C.leg K) (h : A.Relabel B) : Ψ A = Ψ B :=
    congrArg (F.prices C) (eq_iff.mpr h.same)
  have he (c : Box.Cell k n) : Ψ (copy X c).val = F.prices (Config.of y) (ofRaw X.val) := by
    let a := position t x g c
    let D := (Config.of y).move (· + a)
    exact (F.compatible D C (cell c) rfl (ofRaw X.val)).symm.trans (F.translate hw hd (Config.of y) _ a)
  change Ψ (stack (copy X)).val = _
  rw [stack_sum Ψ h₁ hm hr]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable [Scaling K] {τ : ℝ} (ht : 0 < τ)
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))
    (hs : ∀ a, Measure.map (shift F hw hd τ a) (μ : Measure (Evaluation F τ)) = μ)
include ht hs

theorem batch_gross :
    gross μ (Config.of (placed (n:=n) t x g y)) (batch k n X).val =
      Fintype.card (Box.Cell k n) * gross μ (Config.of y) X.val := by
  let C := Config.of (placed (n:=n) t x g y)
  have he (c : Box.Cell k n) : gross μ C (copy X c).val = gross μ (Config.of y) X.val := by
    let a := position t x g c
    let D := (Config.of y).move (· + a)
    exact (gross_place μ ht C (D:=D) (cell c) rfl X.val).symm.trans
      (gross_shift μ (Config.of y) hw hd a (hs a) X)
  change gross μ C (stack (copy X)).val = _
  rw [stack_sum _ (gross_one μ ht C) (gross_times μ ht C) (fun _ _ h => gross_relabel μ ht C h)]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end
end ZilberPink.Spectrum.Phase.Tiling

/-!
## Displacing a fixed number of bit pairs

With the number of bit pairs fixed, the fraction of unused
ports tends to zero as the lattice box grows. The resulting
estimate uses one copy of the original tensor and the same
stationary law throughout. See §A10 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Phase
open Thermal Tensor Adelic MeasureTheory Filter
open scoped Topology
noncomputable section

/-- After dividing by the number of cells, the boundary
correction is proportional to the reciprocal side length. -/
private theorem box_limit (k : ℕ) (P Q D R : ℝ)
    (h : ∀ n, Fintype.card (Box.Cell k n) * P ≤ Fintype.card (Box.Cell k n) * Q +
      Fintype.card (Box.Edge k n) * D + Box.missed k n * R) :
    P ≤ Q + ((k:ℝ)+1)*D := by
  let f (n : ℕ) := Q + ((k:ℝ)+1)*D + ((k:ℝ)+1)*(R-D)*(1/((n:ℝ)+1))
  have ht : Tendsto f atTop (𝓝 (Q + ((k:ℝ)+1)*D)) := by
    have hu : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero,add_zero] using
      (hu.const_mul (((k:ℝ)+1)*(R-D))).const_add (Q + ((k:ℝ)+1)*D)
  refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have hb := h n
  rw [(Box.counts k n).1,(Box.counts k n).2.1,Box.missed] at hb
  push_cast at hb
  refine le_of_mul_le_mul_left (hb.trans_eq ?_) (show 0 < ((n:ℝ)+1)^(k+1) by positivity)
  dsimp only [f]
  rw [pow_succ]
  field_simp
  ring

variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (h₂ : TwoWeights K) {g : ℝ} (hg : 0 < g)
    (hp : ∀ C X, 0 ≤ bridgeSum μ C X)
    (hs : ∀ a, Measure.map (shift F hw hd τ a) (μ : Measure (Evaluation F τ)) = μ)
    {ι : Type} [DecidableEq ι] [Fintype ι] [Nontrivial ι] {k : ℕ}

include ht hw hd h₂ hg hp hs in
theorem fixed_bits (t : Fin (k+1) × Bool ↪ ι) (x : ι → ℂ) (X : Regular ι K)
    (hX : ∀ j, Fintype.card (X.val.site (t j)) = 2) :
    2 * F.prices (Config.of (Tiling.shifted t x g)) (ofRaw X.val) ≤
      gross μ (Config.of x) X.val + ((k:ℝ)+1) * exchangeCost g τ := by
  refine box_limit k _ _ _ (4*g*Real.log 2) fun n => ?_
  let Y := Tiling.batch k n X
  have hY (c : Box.Cell k n) j : Fintype.card (Y.val.site (.inl (c,t j))) = 2 :=
    (Tiling.batch_dim X c (t j)).trans (hX j)
  have hM := matched μ ht hw hd h₂ hg hp (Tiling.ports t) (Tiling.initial t x g)
    (Tiling.endpoints t x g) (Tiling.midpoint t x g) Finset.univ Y (fun e _ b => by
      obtain ⟨c,hc⟩ := Tiling.port_bit t e b
      rw [hc]
      exact hY c _)
  have hB := Tiling.transport t x g hg.le F hw hd Y.val hY
  rw [Finset.card_univ] at hM
  change 2 * F.prices (Config.of (Tiling.matched t x g)) (ofRaw Y.val) ≤
    gross μ (Config.of (Tiling.placed t x g x)) (Tiling.batch k n X).val + _ at hM
  rw [Tiling.batch_gross F hw hd t x g x X ht μ hs] at hM
  change F.prices (Config.of (Tiling.placed t x g (Tiling.shifted t x g))) (ofRaw (Tiling.batch k n X).val) ≤ _ at hB
  rw [Tiling.batch_prices F hw hd] at hB
  linarith only [hM,hB]

end
end ZilberPink.Spectrum.Phase

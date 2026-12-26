import ZilberPink.ThermalPadding
import ZilberPink.Spectrum.Bridge.Box

/-!
# Padding designated legs by pairs of bits

Reserve enough bits to encode each alphabet of the tensor
power. On either side assign the surplus bits to one of
its legs. Regrouping these bits recovers the power with
zero padding on each alphabet. Equal dimension products
on the two sides give the limiting count in §A10 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Phase
noncomputable section
open Thermal Filter Function
variable {ι β : Type} {K : Type*}

section
variable [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- Fit an array into the prescribed format by zero extension
on the grouped alphabets. -/
private theorem pad_format [Field K] (A : Regular ι K) (B : Raw β K) (f : β → ι)
    (h : ∀ i, Fintype.card (A.val.site i) ≤ Fintype.card ((Raw.merge f B).site i)) :
    ∃ Y : Regular β K, (∀ j, Fintype.card (Y.val.site j) = Fintype.card (B.site j)) ∧
      ∃ e : ∀ i, A.val.site i ↪ (Raw.merge f Y.val).site i,
        (∀ x, A.val.val x = (Raw.merge f Y.val).val (Local.indices _ _ e x)) ∧
        Local.Supported A.val (Raw.merge f Y.val) e := by
  let e i := (Embedding.nonempty_of_card_le (h i)).some
  let t := Local.indices A.val (Raw.merge f B) e
  let v := extend t A.val.val (fun _ => 0)
  let Y := {B with val := v ∘ (Raw.mergeIndex f B).symm}
  have he (y : (Raw.merge f B).Index) : (Raw.merge f Y).val y = v y :=
    congrArg v ((Raw.mergeIndex f B).symm_apply_apply y)
  have ht (x : A.val.Index) : A.val.val x = (Raw.merge f Y).val (t x) := by
    rw [he]
    exact (t.injective.extend_apply _ _ _).symm
  obtain ⟨x,hx⟩ := A.property
  have hy : ∃ y, Y.val y ≠ 0 := ⟨Raw.mergeIndex f B (t x), (ht x).symm.trans_ne hx⟩
  refine ⟨⟨Y,hy⟩,fun _ => rfl,e,ht,fun y hne => ?_⟩
  by_contra hc
  exact hne ((he y).trans (extend_apply' _ _ _ hc))

private theorem capacity (B : Raw β K) (f : β → ι) (i : ι) (hp : ∀ j, 0 < Fintype.card (B.site j))
    {α : Type} [Fintype α] (t : α ↪ {j // f j = i}) :
    ∏ k, Fintype.card (B.site (t k).val) ≤ Fintype.card ((Raw.merge f B).site i) := by
  change _ ≤ Fintype.card (∀ j : {j // f j = i}, B.site j.val)
  rw [Fintype.card_pi]
  have h := Finset.prod_le_prod_of_subset_of_one_le'
    (f:=fun j : {j // f j = i} => Fintype.card (B.site j.val))
    (Finset.subset_univ (Finset.univ.map t)) (fun j _ _ => hp j.val)
  simpa only [Finset.prod_map] using h

end

variable [Field K] (X : Regular ι K) (s : ι → Option Bool)

abbrev Side (b : Bool) := {i // s i = some b}

abbrev sideDim (b : Bool) (i : Side s b) := Fintype.card (X.val.site i)

private theorem dim_pos (i : ι) : 0 < Fintype.card (X.val.site i) :=
  Fintype.card_pos_iff.mpr ⟨X.property.choose i⟩

variable [Fintype ι]

abbrev padCount (n : ℕ) := Box.balanced (sideDim X s false) (sideDim X s true) n

abbrev PadLeg (n : ℕ) := ι ⊕ (Fin (padCount X s n + 1) × Bool)

instance (n : ℕ) : Nontrivial (PadLeg X s n) :=
  ⟨⟨.inr (0,false),.inr (0,true),by simp⟩⟩

theorem padCount_limit {d : ℕ} (hd : ∀ b, ∏ i, sideDim X s b i = d) :
    Tendsto (fun n : ℕ => ((padCount X s n : ℝ)+1)/(n+1)) atTop
      (nhds (Real.log d / Real.log 2)) := by
  have h := Box.limit_balanced (l:=sideDim X s false) (r:=sideDim X s true)
    (fun i => dim_pos X i) (fun i => dim_pos X i) ((hd false).trans (hd true).symm)
  rwa [← Nat.cast_prod,hd] at h

/-- The two sides have the same number of bit legs, with
one extra bit on each side even in dimension one. -/
theorem pad_bits [DecidableEq ι] (hs : ∀ b, ∃ i, s i = some b) (n : ℕ) :
    let A := (X.power (n+1)).val
    ∃ (f : PadLeg X s n → ι) (Y : Regular (PadLeg X s n) K),
      (∀ i, f (.inl i) = i) ∧ (∀ k b, s (f (.inr (k,b))) = some b) ∧
      (∀ k b, Fintype.card (Y.val.site (.inr (k,b))) = 2) ∧
      (∀ i, s i ≠ none → Fintype.card (Y.val.site (.inl i)) = 1) ∧
      ∃ e : ∀ i, A.site i ↪ (Raw.merge f Y.val).site i,
        (∀ x, A.val x = (Raw.merge f Y.val).val (Local.indices _ _ e x)) ∧
        Local.Supported A (Raw.merge f Y.val) e := by
  let A := X.power (n+1)
  let N := padCount X s n + 1
  let I (b : Bool) := Σ i : Side s b, Fin (Box.bits (sideDim X s b i) n)
  have hn (b : Bool) : Fintype.card (I b) ≤ Fintype.card (Fin N) := by
    simp only [I,Fintype.card_sigma,Fintype.card_fin]
    apply le_trans _ (Nat.le_succ _)
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  let slot (b : Bool) : I b ↪ Fin N := (Embedding.nonempty_of_card_le (hn b)).some
  let host (b : Bool) : Fin N → Side s b := extend (slot b) Sigma.fst
    (fun _ => ⟨(hs b).choose,(hs b).choose_spec⟩)
  let f : PadLeg X s n → ι := Sum.elim id (fun t => (host t.2 t.1).val)
  let size : PadLeg X s n → ℕ :=
    Sum.elim (fun i => if s i = none then Fintype.card (A.val.site i) else 1) (fun _ => 2)
  let B : Raw (PadLeg X s n) K := ⟨fun j => Fin (size j),fun _ => 0⟩
  have hB (j) : Fintype.card (B.site j) = size j := Fintype.card_fin _
  have hp j : 0 < Fintype.card (B.site j) := by
    rw [hB]
    cases j with
    | inr _ => exact Nat.zero_lt_two
    | inl i =>
      change 0 < if s i = none then _ else 1
      split
      · exact dim_pos A i
      · exact Nat.zero_lt_one
  have fit (i : ι) : Fintype.card (A.val.site i) ≤ Fintype.card ((Raw.merge f B).site i) := by
    cases hi : s i with
    | none =>
      let t : Unit ↪ {j // f j = i} := ⟨fun _ => ⟨.inl i,rfl⟩,fun _ _ _ => Subsingleton.elim _ _⟩
      have hc := capacity B f i hp t
      rw [Fintype.prod_unique,hB] at hc
      change (if s i = none then _ else 1) ≤ _ at hc
      rwa [if_pos hi] at hc
    | some b =>
      let j : Side s b := ⟨i,hi⟩
      let t : Fin (Box.bits (sideDim X s b j) n) ↪ {a // f a = i} :=
        { toFun := fun k => ⟨.inr (slot b ⟨j,k⟩,b),
            congrArg Subtype.val ((slot b).injective.extend_apply _ _ ⟨j,k⟩)⟩
          inj' := by
            intro a b' h
            have he := (slot b).injective (congrArg Prod.fst (Sum.inr.inj (congrArg Subtype.val h)))
            exact eq_of_heq (Sigma.mk.inj he).2 }
      have hc := capacity B f i hp t
      have ht k : Fintype.card (B.site (t k).val) = 2 := hB _
      simp only [ht,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hc
      change Fintype.card (Fin (n+1) → X.val.site i) ≤ _
      rw [Fintype.card_fun,Fintype.card_fin]
      exact (Box.fits_bits (dim_pos X i) n).trans hc
  obtain ⟨Y,hY,e,he,he'⟩ := pad_format A B f fit
  refine ⟨f,Y,fun _ => rfl,fun k b => (host b k).property,fun k b => (hY _).trans (hB _),
    fun i hi => ?_,e,he,he'⟩
  rw [hY,hB]
  exact if_neg hi

end
end ZilberPink.Spectrum.Phase

/-!
## Displacement after padding by bit legs

The original moving indices have dimension one after
splitting. They may travel with the bit legs or stay
in place at no cost.
-/

namespace ZilberPink.Spectrum.Phase
open Tensor Adelic MeasureTheory
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def separate (s : ι → Option Bool) (x : ι → ℂ) (g : ℝ) : ι → ℂ :=
  fun i => x i + (s i).elim 0 (fun b => if b then (g:ℂ) else -(g:ℂ))

omit [Scaling K] in
include hw hd in
theorem unit_positions (X : Raw ι K) (x y : ι → ℂ)
    (h : ∀ i, x i = y i ∨ Fintype.card (X.site i) = 1) :
    F.prices (Config.of x) (ofRaw X) = F.prices (Config.of y) (ofRaw X) := by
  have hp := F.transport hw X x y
  simp only [hd] at hp
  rw [Finset.sum_eq_zero (fun i _ => by rcases h i with he | he <;> simp [he])] at hp
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hp)

variable (X : Regular ι K) (s : ι → Option Bool) (x : ι → ℂ) (g : ℝ)

def pairLeg (n : ℕ) : Fin (padCount X s n+1) × Bool ↪ PadLeg X s n :=
  ⟨Sum.inr,Sum.inr_injective⟩

include ht hw hd in
theorem pad_prices (hs : ∀ b, ∃ i, s i = some b) (n : ℕ) :
    ∃ (Y : Regular (PadLeg X s n) K) (p : PadLeg X s n → ℂ),
      (∀ i, Fintype.card (Y.val.site (pairLeg X s n i)) = 2) ∧
      gross μ (Config.of p) Y.val = ((n:ℝ)+1) * gross μ (Config.of x) X.val ∧
      ((n:ℝ)+1) * F.prices (Config.of (separate s x g)) (ofRaw X.val) ≤
        F.prices (Config.of (Tiling.shifted (pairLeg X s n) p g)) (ofRaw Y.val) := by
  obtain ⟨f,Y,hleft,hdir,hbit,hunit,e,he,hsupp⟩ := pad_bits X s hs n
  let p := x ∘ f
  let t := pairLeg X s n
  let z := separate s x g
  let A := X.power (n+1)
  refine ⟨Y,p,fun ⟨k,b⟩ => hbit k b,?_,?_⟩
  · rw [gross_place μ ht (Config.of x) (D:=Config.of p) f rfl,← gross_padded μ ht _ A.val _ e he hsupp]
    change gross μ (Config.of x) (X.val.power (n+1)) = _
    rw [gross_power μ ht (Config.of x) X,Nat.cast_succ]
  have hu : F.prices (Config.of (Tiling.shifted t p g)) (ofRaw Y.val) =
      F.prices (Config.of (z ∘ f)) (ofRaw Y.val) := by
    apply unit_positions hw hd
    rintro (i|⟨k,b⟩)
    · by_cases hi : s i = none
      · left
        rw [Tiling.shifted_free t p g (.inl i) (by intro a; simp [t,pairLeg])]
        simp [p,z,hleft,separate,hi]
      exact .inr (hunit i hi)
    left
    change Tiling.shifted t p g (t (k,b)) = _
    rw [Tiling.shifted_bit]
    simp [t,pairLeg,p,z,separate,hdir]
  have hy := F.compatible (Config.of (z ∘ f)) (Config.of z) f rfl (ofRaw Y.val)
  rw [place_mk] at hy
  have hr := geometric_take (F:=F) hw (Config.of z) A (Raw.merge f Y.val) e he
  change F.prices (Config.of z) (ofRaw (X.val.power (n+1))) ≤ _ at hr
  rw [geometric_power,Nat.cast_succ] at hr
  exact hr.trans_eq (hu.trans hy).symm

end
end ZilberPink.Spectrum.Phase

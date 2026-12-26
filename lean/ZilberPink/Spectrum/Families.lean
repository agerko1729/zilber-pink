import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ZilberPink.Spectrum.Normalization
import Mathlib.Order.Zorn

/-!
# Compactness for compatible spectral functionals

A family of prescribed values and pairwise identities need only
be realizable on each finite set of indices. At every coordinate of a spectrum
the value is zero or at least one. Hence clipping values below
one preserves their logarithms and extends them continuously
to the ambient product.
-/

namespace ZilberPink.Spectrum
open Set

theorem Bounded.log_max_eq {S : Type*} [CommSemiring S] {R : S → S → Prop}
    (h : Bounded R) {v : S → ℝ} (hv : v ∈ spectrum R) (x : S) :
    Real.log (max 1 (v x)) = Real.log (v x) := by
  obtain ⟨f, hf, rfl⟩ := hv
  by_cases hx : x = 0
  · simp [hx]
  have hb : 1 ≤ f x := by simpa using hf _ _ (h.one hx)
  rw [max_eq_right hb]

variable {I : Type*} (S : I → Type*) [∀ i, CommSemiring (S i)]
  (R : ∀ i, S i → S i → Prop) (h : ∀ i, Bounded (R i)) (W : I → ℝ)
  (E : ∀ i j, S i → S j → Prop)
include h

theorem compact_family_prescribed (P : ∀ i, S i → ℝ → Prop)
    (hf : ∀ a : Finset I, ∃ F : ∀ i, S i →+* ℝ, (∀ i, MonotoneMap (R i) (F i)) ∧
      (∀ i ∈ a, ∀ j ∈ a, ∀ x y, E i j x y → W i * Real.log (F i x) = W j * Real.log (F j y)) ∧
      ∀ i ∈ a, ∀ x r, P i x r → W i * Real.log (F i x) = r) :
    ∃ F : ∀ i, S i →+* ℝ, (∀ i, MonotoneMap (R i) (F i)) ∧
      (∀ i j x y, E i j x y → W i * Real.log (F i x) = W j * Real.log (F j y)) ∧
      ∀ i x r, P i x r → W i * Real.log (F i x) = r := by
  classical
  let X := ∀ i, S i → ℝ
  let K : Set X := {v | ∀ i, v i ∈ spectrum (R i)}
  have hk : IsCompact K := isCompact_pi_infinite (fun i => (h i).compact_spectrum)
  let L (i : I) (x : S i) (v : X) := W i * Real.log (max 1 (v i x))
  have hl (i : I) (x : S i) : Continuous (L i x) := by
    have hc : Continuous (fun v : X => max 1 (v i x)) :=
      continuous_const.max ((continuous_apply x).comp (continuous_apply i))
    exact continuous_const.mul (hc.log fun v => (zero_lt_one.trans_le (le_max_left _ _)).ne')
  have he (v : X) (hv : v ∈ K) (i : I) (x : S i) : L i x v = W i * Real.log (v i x) := by
    exact congrArg (W i * ·) ((h i).log_max_eq (hv i) x)
  let C (p : I × I) : Set X := {v | ∀ x y, E p.1 p.2 x y → L p.1 x v = L p.2 y v} ∩
    {v | ∀ x r, P p.1 x r → L p.1 x v = r}
  have hc (p : I × I) : IsClosed (C p) := by
    simp only [C, setOf_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_eq (hl _ x) (hl _ y)
    exact isClosed_iInter fun x => isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_eq (hl _ x) continuous_const
  have ht (s : Finset (I × I)) : (K ∩ ⋂ p ∈ s, C p).Nonempty := by
    let a := s.image Prod.fst ∪ s.image Prod.snd
    obtain ⟨F, hF, hE, hP⟩ := hf a
    let v : X := fun i => F i
    have hv : v ∈ K := fun i => ⟨F i, hF i, rfl⟩
    refine ⟨v, hv, mem_iInter₂.mpr fun p hp => ?_⟩
    have hi : p.1 ∈ a := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
    have hj : p.2 ∈ a := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    refine ⟨fun x y hxy => ?_, fun x r hr => ?_⟩
    · rw [he v hv, he v hv]
      exact hE _ hi _ hj x y hxy
    rw [he v hv]
    exact hP _ hi x r hr
  obtain ⟨v, hv, hC⟩ := hk.inter_iInter_nonempty C hc ht
  choose F hF hval using fun i => hv i
  refine ⟨F, hF, fun i j x y hxy => ?_, fun i x r hr => ?_⟩
  · have hy := (mem_iInter.mp hC (i, j)).1 x y hxy
    rwa [he v hv, he v hv, ← hval i, ← hval j] at hy
  have hy := (mem_iInter.mp hC (i, i)).2 x r hr
  rwa [he v hv, ← hval i] at hy

theorem compact_family
    (hf : ∀ a : Finset I, ∃ F : ∀ i, S i →+* ℝ, (∀ i, MonotoneMap (R i) (F i)) ∧
      ∀ i ∈ a, ∀ j ∈ a, ∀ x y, E i j x y → W i * Real.log (F i x) = W j * Real.log (F j y)) :
    ∃ F : ∀ i, S i →+* ℝ, (∀ i, MonotoneMap (R i) (F i)) ∧
      ∀ i j x y, E i j x y → W i * Real.log (F i x) = W j * Real.log (F j y) := by
  obtain ⟨F, hF, hE, _⟩ := compact_family_prescribed S R h W E (fun _ _ _ => False) (fun a => by
    obtain ⟨F, hF, hE⟩ := hf a
    exact ⟨F, hF, hE, fun _ _ _ _ => False.elim⟩)
  exact ⟨F, hF, hE⟩

end ZilberPink.Spectrum

/-!
## Gluing compatible modular evaluations

A configuration lists positions, allowing repetitions and unused
sites after regrouping. The consistency law concerns logarithmic
values on nonzero tensors. They are extended by zero here at the
zero tensor, which is recognizable separately and preserved by
placement.
-/

namespace ZilberPink.Spectrum
open Tensor
noncomputable section

/-- Lists with at least two legs. A singleton can be treated by
adjoining a dummy leg at the same site. -/
structure Config (X : Type*) where
  leg : Type
  [finite : Fintype leg]
  [dec : DecidableEq leg]
  [two : Nontrivial leg]
  point : leg → X

attribute [instance] Config.finite Config.dec Config.two

/-- Two orders on the tensor semiring. The geometric construction
works for either order. Arithmetic comparison needs the second. -/
inductive OrderKind
  | ordinary
  | modular

namespace OrderKind
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Field K] [NumberField K]

abbrev rel : OrderKind → Tensor ι K → Tensor ι K → Prop
  | .ordinary => (· ≤ ·)
  | .modular => blocked

theorem bounded (k : OrderKind) : Bounded (k.rel (ι := ι) (K := K)) := by
  cases k with
  | ordinary => exact Tensor.bounded
  | modular => exact Tensor.bounded_blocked

theorem of_le (k : OrderKind) {a b : Tensor ι K} (h : a ≤ b) : k.rel a b := by
  cases k with
  | ordinary => exact h
  | modular => exact Tensor.blocked_of_le h

end OrderKind

variable {X : Type*} (K : Type*) [Field K] [NumberField K]

structure SpectralFamily (mode : OrderKind) (W : Config X → ℝ) where
  eval : ∀ C : Config X, Tensor C.leg K →+* ℝ
  mono : ∀ C, MonotoneMap mode.rel (eval C)
  compatible : ∀ (C D : Config X) (p : C.leg → D.leg), C.point = D.point ∘ p →
    ∀ x, W C * Real.log (eval C x) = W D * Real.log (eval D (place p x))

abbrev ModularFamily (W : Config X → ℝ) := SpectralFamily K .modular W

/-- Finite realizations with the stated widths suffice. The scale
and the realizing spectral point may change with the finite family. -/
theorem family_of_local (W : Config X → ℝ)
    (h : ∀ a : Finset (Config X),
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nontrivial ι)
        (f : Tensor ι K →+* ℝ) (i : X → ι) (v : ℝ), MonotoneMap blocked f ∧
        ∀ C ∈ a, W C = v * width f (Finset.univ.image (i ∘ C.point))) :
    Nonempty (ModularFamily K W) := by
  classical
  let S := fun C : Config X => Tensor C.leg K
  let R := fun C : Config X => (blocked : S C → S C → Prop)
  let E := fun (C D : Config X) (x : S C) (y : S D) =>
    ∃ p : C.leg → D.leg, C.point = D.point ∘ p ∧ place p x = y
  obtain ⟨F, hF, hE⟩ := compact_family S R (fun _ => bounded_blocked) W E (by
    intro a
    obtain ⟨ι, hf, hd, hn, f, i, v, hm, hw⟩ := h a
    letI := hf
    letI := hd
    letI := hn
    choose g hg hv using fun C : Config X => normalize_modular_placement (i ∘ C.point) f hm
    refine ⟨g, hg, ?_⟩
    rintro C hC D hD x y ⟨p, hp, rfl⟩
    rw [hw C hC, hw D hD, mul_assoc, mul_assoc, ← hv, ← hv, place_comp, hp, Function.comp_assoc])
  exact ⟨⟨F, hF, fun C D p hp x => hE C D _ _ ⟨p, hp, rfl⟩⟩⟩

end
end ZilberPink.Spectrum

/-!
## Pointwise minimal systems of prices

The widths range over a compact set. Take its product with the
compact spectra and impose the placement identities as closed
conditions. A singleton recovers the fixed-width case.
-/

namespace ZilberPink.Spectrum
open Set Tensor
noncomputable section

private theorem compact_minimal {A : Type*} [PartialOrder A] [TopologicalSpace A]
    (h : ∀ a : A, IsClosed (Iic a)) {s : Set A} (hs : IsCompact s) {x : A} (hx : x ∈ s) :
    ∃ y ≤ x, Minimal (· ∈ s) y := by
  classical
  have hb (c : Set A) (hc : c ⊆ s) (hl : IsChain (· ≥ ·) c) (z : A) (hz : z ∈ c) :
      ∃ y ∈ s, ∀ b ∈ c, y ≤ b := by
    have ht (t : Finset c) : ∃ y ∈ c, ∀ a ∈ t, y ≤ (a:A) := by
      induction t using Finset.induction_on with
      | empty => exact ⟨z, hz, by simp⟩
      | insert a t _ ih =>
        obtain ⟨y, hy, hi⟩ := ih
        obtain ⟨p, hp, h₁, h₂⟩ := hl.directedOn _ hy _ a.2
        refine ⟨p, hp, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with (rfl | hb)
        · exact h₂
        exact h₁.trans (hi b hb)
    let E := fun z : c => Iic (z:A)
    obtain ⟨y, hy, hu⟩ := hs.inter_iInter_nonempty E (fun _ => h _) (fun t => by
      obtain ⟨y, hy, hi⟩ := ht t
      exact ⟨y, hc hy, mem_iInter₂.mpr hi⟩)
    exact ⟨y, hy, fun a ha => mem_iInter.mp hu ⟨a, ha⟩⟩
  exact @zorn_le_nonempty₀ Aᵒᵈ _ s hb x hx

variable {X K : Type*} [Field K] [NumberField K] {W : Config X → ℝ}

abbrev Prices (X K : Type*) [Field K] := ∀ C : Config X, Tensor C.leg K → ℝ

def SpectralFamily.prices {mode : OrderKind} (F : SpectralFamily K mode W) : Prices X K :=
  fun C x => W C * Real.log (F.eval C x)

open SpectralFamily (prices)

omit [NumberField K] in
private theorem closed_below (p : Prices X K) : IsClosed (Iic p) := by
  change IsClosed {q : Prices X K | ∀ C x, q C x ≤ p C x}
  simp only [setOf_forall]
  exact isClosed_iInter fun C => isClosed_iInter fun x =>
    isClosed_le ((continuous_apply x).comp (continuous_apply C)) continuous_const

/-- Prices whose widths belong to a prescribed set. -/
def pricesOfKind (mode : OrderKind) (K : Type*) [Field K] [NumberField K] (A : Set (Config X → ℝ)) : Set (Prices X K) :=
  {v | ∃ W ∈ A, ∃ F : SpectralFamily K mode W, F.prices = v}

theorem compact_kind (mode : OrderKind) {A : Set (Config X → ℝ)} (hA : IsCompact A) : IsCompact (pricesOfKind mode K A) := by
  let S : Set (Prices X K) := {v | ∀ C, v C ∈ spectrum mode.rel}
  have hs : IsCompact S := isCompact_pi_infinite (fun _ => mode.bounded.compact_spectrum)
  let Z := (Config X → ℝ) × Prices X K
  let L (v : Z) (C : Config X) (x : Tensor C.leg K) :=
    v.1 C * Real.log (max 1 (v.2 C x))
  have hl : Continuous L := by
    refine continuous_pi fun C => continuous_pi fun x => ?_
    have hu : Continuous (fun v : Z => max 1 (v.2 C x)) :=
      continuous_const.max ((continuous_apply x).comp ((continuous_apply C).comp continuous_snd))
    exact ((continuous_apply C).comp continuous_fst).mul
      (hu.log fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')
  let E : Set (Prices X K) :=
    {v | ∀ (C D : Config X) (p : C.leg → D.leg), C.point = D.point ∘ p → ∀ x, v C x = v D (place p x)}
  have he : IsClosed E := by
    simp only [E, setOf_forall]
    exact isClosed_iInter fun C => isClosed_iInter fun D => isClosed_iInter fun p =>
      isClosed_iInter fun _ => isClosed_iInter fun x =>
        isClosed_eq ((continuous_apply x).comp (continuous_apply C))
          ((continuous_apply (place p x)).comp (continuous_apply D))
  have h : pricesOfKind mode K A = L '' (A ×ˢ S) ∩ E := by
    ext v
    constructor
    · rintro ⟨W, hW, f, rfl⟩
      let u : Prices X K := fun C => f.eval C
      have hu : u ∈ S := fun C => ⟨f.eval C, f.mono C, rfl⟩
      refine ⟨⟨(W, u), ⟨hW, hu⟩, ?_⟩, f.compatible⟩
      funext C x
      exact congrArg (W C * ·) (mode.bounded.log_max_eq (hu C) x)
    rintro ⟨⟨⟨W, u⟩, ⟨hW, hu⟩, rfl⟩, he⟩
    choose f hf hh using fun C => hu C
    have hv (C) (x) : W C * Real.log (f C x) = L (W, u) C x := by
      unfold L
      rw [mode.bounded.log_max_eq (hu C), ← hh C]
    exact ⟨W, hW, ⟨f, hf, fun C D p hp x => by rw [hv, hv, he C D p hp x]⟩,
      funext fun C => funext fun x => hv C x⟩
  rw [h]
  exact ((hA.prod hs).image hl).inter_right he

abbrev pricesOver (K : Type*) [Field K] [NumberField K] (A : Set (Config X → ℝ)) :=
  pricesOfKind .modular K A

theorem compact_over {A : Set (Config X → ℝ)} (hA : IsCompact A) : IsCompact (pricesOver K A) :=
  compact_kind .modular hA

theorem ModularFamily.compact_prices :
    IsCompact (range (prices : ModularFamily K W → Prices X K)) := by
  have h := compact_over (K := K) (isCompact_singleton (x := W))
  simpa [pricesOver, pricesOfKind, Set.range] using h

/-- Existence of a pointwise minimal family below any one family.
Equality is equality of prices, since zero width need not determine
a unique spectral point. -/
theorem ModularFamily.exists_minimal (F : ModularFamily K W) :
    ∃ G : ModularFamily K W, G.prices ≤ F.prices ∧
      ∀ H : ModularFamily K W, H.prices ≤ G.prices → H.prices = G.prices := by
  obtain ⟨y, hy, ⟨G, rfl⟩, hm⟩ := compact_minimal closed_below compact_prices (mem_range_self F)
  exact ⟨G, hy, fun H h => le_antisymm h (hm (mem_range_self H) h)⟩

/-- Change only the positions. -/
abbrev Config.move {Y : Type*} (u : X → Y) (C : Config X) : Config Y := ⟨C.leg, u ∘ C.point⟩

end
end ZilberPink.Spectrum

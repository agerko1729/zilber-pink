import ZilberPink.Spectrum.Volumes.Local
import ZilberPink.Spectrum.Bridge.Padding

/-!
# Splitting the indices of a matrix sector

Reuniting each flag with its ordinary index is a bijective
change of labels. It preserves the local norms and, at
coincident positions, the adelic prices. At a finite place
the norm costs at most the product of the entry bounds.
-/

namespace ZilberPink.Spectrum
noncomputable section
open Thermal Thermal.Matrices NumberField Tensor
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {K : Type*} [Field K] {p q d l : ℕ}

namespace Raw
variable (D : κ → Type) [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d)
    (T : Matrix (Matrices.Index q d) (Matrices.Index l d) K) (c : Counts p l)

theorem relabel_splitCloud :
    (merge Prod.snd (splitCloud D e T c)).Relabel (cloud D e T c) := by
  let X := splitCloud D e T c
  let A := cloud D e T c
  let join : ∀ j, (merge Prod.snd X).site j → A.site j
    | none, x => fun k => (x ⟨(true, none), rfl⟩ k, x ⟨(false, none), rfl⟩ k)
    | some i, x => (x ⟨(true, some i), rfl⟩, x ⟨(false, some i), rfl⟩)
  let split : ∀ j, A.site j.2 → X.site j
    | (true, none), x => fun k => (x k).1
    | (false, none), x => fun k => (x k).2
    | (true, some _), x => x.1
    | (false, some _), x => x.2
  let E (j : Option κ) : (merge Prod.snd X).site j ≃ A.site j :=
    { toFun := join j
      invFun := fun x t => split t ((congrArg A.site t.2.symm).mp x)
      left_inv := by
        intro x
        funext t
        obtain ⟨⟨b,i⟩,hi⟩ := t
        change i = j at hi
        subst i
        cases b <;> cases j <;> rfl
      right_inv := fun x => by cases j <;> rfl }
  exact ⟨E,fun _ => rfl⟩

theorem splitCloud_nonzero (σ : K →+* ℂ) (hs : sector (T.map σ) c ≠ 0) :
    ofRaw (splitCloud D e T c) ≠ 0 := by
  intro hz
  apply (cloud_nonzero_iff D e T c σ).mpr hs
  rw [← place_splitCloud, hz, Tensor.place_zero]

variable [NumberField K] [Scaling K]

theorem norm_splitCloud (v : Places K) :
    (Scaled.placesNorm v).norm (splitCloud D e T c) =
      (Scaled.placesNorm v).norm (cloud D e T c) := by
  rw [← Square.merge_norm v Prod.snd (splitCloud D e T c)]
  exact (relabel_splitCloud D e T c).elim ((Scaled.placesNorm v).reindex _ _)

theorem finite_splitCloud_le (w : FinitePlace K) (b : ℝ)
    (hb : ∀ y x, Scaled.placesAbs (.inr w) (T y x) ≤ Real.exp b) :
    (Scaled.placesNorm (.inr w)).norm (splitCloud D e T c) ≤ Real.exp (p*b) := by
  rw [norm_splitCloud]
  refine LocalNorm.maximum_le (Scaled.finiteAbs w) _ (Real.exp_pos _).le fun x => ?_
  dsimp only [cloud]
  split
  · rw [map_prod, Real.exp_nat_mul]
    calc
      _ ≤ ∏ _ : Fin p, Real.exp b := Finset.prod_le_prod
        (fun _ _ => (Scaled.finiteAbs w).nonneg _) (fun _ _ => hb _ _)
      _ = _ := by simp
  rw [map_zero]
  exact (Real.exp_pos _).le

theorem finite_sum_splitCloud_le (hn : ofRaw (splitCloud D e T c) ≠ 0)
    (b : FinitePlace K → ℝ) (B : ℝ)
    (hb : ∀ w y x, Scaled.placesAbs (.inr w) (T y x) ≤ Real.exp (b w))
    (hs : Summable (fun w => Scaled.weight (.inr w) * b w))
    (hB : ∑' w, Scaled.weight (.inr w) * b w ≤ B) :
    ∑' w : FinitePlace K, Scaled.weight (.inr w) *
      Real.log ((Scaled.placesNorm (.inr w)).norm (splitCloud D e T c)) ≤ p*B := by
  let A : Regular _ K := ⟨splitCloud D e T c, (Tensor.nonzero_iff _).mp hn⟩
  have h := (Scaled.summable_weighted_log_norm A).comp_injective Sum.inr_injective
  calc
    _ ≤ ∑' w, (p:ℝ) * (Scaled.weight (.inr w) * b w) := by
      refine h.tsum_le_tsum (fun w => ?_) (hs.mul_left _)
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (Scaled.weight_pos _).le
      exact (Real.log_le_iff_le_exp (((Scaled.placesNorm _).pos _).mpr A.property)).mpr
        (finite_splitCloud_le D e T c w (b w) (hb w))
    _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg p)

end Raw

namespace Adelic.Evaluation
variable [NumberField K] [Scaling K] {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}

theorem price_splitCloud (U : Evaluation F τ) (ht : 0 < τ) (x : Option κ → ℂ) (v : Places K)
    (D : κ → Type) [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d)
    (T : Matrix (Matrices.Index q d) (Matrices.Index l d) K) (c : Counts p l) :
    U.price (Config.of (x ∘ Prod.snd)) v (Raw.splitCloud D e T c) =
      U.price (Config.of x) v (Raw.cloud D e T c) :=
  (U.place ht (D:=Config.of (x ∘ Prod.snd)) (C:=Config.of x) Prod.snd rfl v _).trans
    (U.relabel ht _ v (Raw.relabel_splitCloud D e T c))

end Adelic.Evaluation
end
end ZilberPink.Spectrum

/-!
## The bridge for unscored matrix sectors

Separate the flags and the ordinary indices to specify which
legs move in the estimate in Appendix A.1. The scores need
not be algebraic.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField Thermal Thermal.Matrices MeasureTheory Tensor
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] {q d l : ℕ}
variable [IsTotallyComplex K] {W : Config ℂ → ℝ} {F : ModularFamily K W}
    {τ : ℝ} (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (e : (∀ i, D i) ≃ Fin d)
    {T : Matrix (Matrices.Index q d) (Matrices.Index l d) K} (σ : K →+* ℂ)
    (P : Pivots (T.map σ)) (s : Fin l → ℝ) (B : MatrixBounds T)
    [MeasurableSpace (InfinitePlace K)] [MeasurableSingletonClass (InfinitePlace K)]
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))

def sectorSites (a : ℝ) := Config.of ((Placement.plane h).site a ∘ (Prod.snd : Bool × Option κ → Option κ))

def splitSector (i : Slice (T.map σ)) : Regular (Bool × Option κ) K :=
  ⟨Raw.splitCloud D e T i.x, (Tensor.nonzero_iff _).mp (Raw.splitCloud_nonzero D e T i.x σ i.ne)⟩

local notation "J" => matrixLaw ht hw hd h D e σ P s B μ
local notation "X" => splitSector D e σ

variable (a : ℝ) (i : Slice (T.map σ))

open private Placement.collapsed from ZilberPink.Spectrum.Displacement in
theorem sector_H :
    F.prices (sectorSites h a) (ofRaw (X i).val) = (J).H a i * i.p :=
  Placement.collapsed F h D e T σ a i

theorem sector_arch :
    (∑ v : InfinitePlace K, contribution F τ μ (sectorSites h a) (X i) (.inl v)) =
      ((∫ z, (J).sectors.arch a i z ∂infiniteLaw μ) - (J).H a i) * i.p := by
  let u (z : InfinitePlace K × Evaluation F τ) :=
    (z.2.matrixPrice ht hw D e (Placement.plane h) a z.1).value i.p (sector ((T.map σ).map (atPlace σ z.1)) i.x)
  have hc (v : InfinitePlace K) : Continuous (fun z => u (v,z)) :=
    Evaluation.continuous_matrixPrice ht hw D e (Placement.plane h) a v (sector ((T.map σ).map (atPlace σ v)) i.x)
  have hv (v : InfinitePlace K) (z : Evaluation F τ) :
      Real.log (z.price (sectorSites h a) (.inl v) (X i).val) = u (v,z) := by
    unfold u
    rw [map_atPlace,Evaluation.matrixPrice_sector]
    exact congrArg Real.log (z.price_splitCloud ht _ (.inl v) D e T i.x)
  have ho : (∑ v : InfinitePlace K, Scaled.weight (.inl v)) = 1 := by
    simpa only [atInfinity, Finset.sum_disjSum, Finset.sum_empty, add_zero] using Scaled.sum_weight_atInfinity K
  have hg := sector_H ht hw hd h D e σ P s B μ a i
  change (∑ v : InfinitePlace K, Scaled.weight (.inl v) *
    ((∫ z, Real.log (z.price _ (.inl v) _) ∂(μ : Measure (Evaluation F τ))) - _)) =
      ((∫ z, u z / i.p ∂infiniteLaw μ) - _) * i.p
  rw [integral_div,sub_mul,div_mul_cancel₀ _ i.real_pos.ne',infiniteLaw_integral μ u hc]
  simp_rw [hv,hg,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ho,one_mul]

/-- A restricted form of the remaining bridge estimate. -/
def SectorBridges : Prop :=
  ∀ a, 0 < a → ∀ g, 0 < g → ∀ i : Slice (T.map σ),
    BridgeAt μ (sectorSites h a) (X i)
      (F.prices (Config.of (Placement.displaced h a g)) (ofRaw (X i).val)) g (i.p * Real.log d)

theorem sectors_bridge (hb : SectorBridges h D e σ μ (T:=T)) : (J).sectors.Bridge := by
  intro r hr g hg j
  have hm := BridgeAt.quadratic μ _ _ (hb r hr g hg j) hg (mul_nonneg j.real_pos.le (Real.log_natCast_nonneg _))
  have hf : finiteHeight (X j).val ≤ j.p * B.finiteTotal :=
    Raw.finite_sum_splitCloud_le D e T j.x (Raw.splitCloud_nonzero D e T j.x σ j.ne)
      _ _ B.entry B.summable le_rfl
  have hs := (bridgeSum_le μ (sectorSites h r) (X j)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hf ht.le) _)
  rw [sector_arch ht hw hd h D e σ P s B μ] at hs
  have hu : F.prices (Config.of (Placement.displaced h r g)) (ofRaw (X j).val) =
      (J).W r g j * j.p := (div_mul_cancel₀ _ j.real_pos.ne').symm
  rw [sector_H ht hw hd h D e σ P s B μ,hu] at hm
  rw [Sectors.margin, Matrices.Prices.geometric_eq]
  change τ/2*Real.log d - 2*((J).H r j + 2*g*Real.log d - (J).W r g j) -
      Real.log 2/(2*g)*τ^2*Real.log d ≤
      (∫ z, (J).sectors.arch r j z ∂infiniteLaw μ) + ((J).H r j + τ*B.finiteTotal) - 2*(J).H r j
  apply le_of_mul_le_mul_right _ j.real_pos
  linarith only [hm,hs]

end
end ZilberPink.Spectrum.Adelic

/-!
## The two sides of a matrix sector

The row and column flags stay fixed. The hub carries
the ordinary row index, and the leaves together encode
the ordinary column index. Both moving sides have
dimension `d^p` in a sector of length `p`.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open Thermal Thermal.Matrices
variable {κ : Type}

def side (i : Bool × Option κ) : Option Bool :=
  if i.1 then none else some i.2.isNone

theorem side_nonempty [Nonempty κ] (b : Bool) : ∃ i : Bool × Option κ, side i = some b := by
  cases b
  · exact ⟨(false,some (Classical.arbitrary κ)),rfl⟩
  · exact ⟨(false,none),rfl⟩

private def leafSide : κ ≃ Phase.Side (side (κ:=κ)) false :=
  Equiv.ofBijective (fun j => ⟨(false,some j),rfl⟩) (by
    constructor
    · intro a b h
      exact Option.some.inj (congrArg (fun z => z.val.2) h)
    rintro ⟨⟨b,i⟩,h⟩
    cases b <;> cases i <;> simp [side] at h
    exact ⟨_,rfl⟩)

private def hubSide : Unit ≃ Phase.Side (side (κ:=κ)) true :=
  Equiv.ofBijective (fun _ => ⟨(false,none),rfl⟩) (by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_⟩
    rintro ⟨⟨b,i⟩,h⟩
    cases b <;> cases i <;> simp [side] at h
    exact ⟨(),rfl⟩)

variable [Fintype κ] [DecidableEq κ] [Nonempty κ] {K : Type*} [Field K] {q d l : ℕ}
    (D : κ → Type) [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d)
    {T : Matrix (Matrices.Index q d) (Matrices.Index l d) K} (σ : K →+* ℂ)

theorem splitSector_dim (i : Slice (T.map σ)) (b : Bool) :
    ∏ j, Phase.sideDim (splitSector D e σ i) side b j = d^i.p := by
  cases b
  · rw [← leafSide.prod_comp]
    change (∏ j, Fintype.card (Fin i.p → D j)) = _
    simp only [Fintype.card_fun,Fintype.card_fin,Finset.prod_pow,← Fintype.card_pi,
      Fintype.card_congr e]
  rw [← hubSide.prod_comp,Fintype.prod_unique]
  change Fintype.card (Fin i.p → Fin d) = _
  simp only [Fintype.card_fun,Fintype.card_fin]

end
end ZilberPink.Spectrum.Adelic

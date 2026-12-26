import ZilberPink.Spectrum.Heat.Envelope
import ZilberPink.Spectrum.Heat.Volume
import ZilberPink.Spectrum.Reference.Heated

/-!
# The two arrangements of the ungated register

The reference carries the entire register at its distinguished
site. The product distributes it among the ordinary factors.
Before any limit, both assigned outputs are identities after
numbering their columns.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix Filter
noncomputable section

namespace Data
variable (P : Data) {V : Type} [Fintype V] [DecidableEq V] (A : System P.X V)

structure Identified where
  empty : IsEmpty A.I
  index : (∀ j, Alphabet P.D A.μ j) ≃ V
  output : P.output A = (1 : Matrix V V ℂ).submatrix id index

variable {P A}

def Identified.extend (H : P.Identified A) (y : P.κ) :
    (P.adjoin y V).Identified (P.extend y A) where
  empty := H.empty
  index := (Equiv.piCongrRight (P.extendAlphabet y A)).trans H.index
  output := by
    unfold Data.output
    rw [P.extend_assignment]
    exact congrArg (fun B : Matrix V (∀ j, Alphabet P.D A.μ j) ℂ =>
      B.submatrix id (Equiv.piCongrRight (P.extendAlphabet y A))) H.output

open private Data.columns Data.output_wire from ZilberPink.Spectrum.Origin.Wires in
def identifiedWire (P : Data) (t : P.γ) [DecidableEq (P.X t)] (e : (∀ j, P.D t j) ≃ P.X t)
    (he : P.generator t = (1 : Matrix (P.X t) (P.X t) ℂ).submatrix id e) :
    P.Identified (P.wire t) where
  empty := inferInstance
  index := (Data.columns P t).symm.trans e
  output := by
    ext i x
    obtain ⟨j,rfl⟩ := (Data.columns P t).surjective x
    change _ = (1 : Matrix (P.X t) (P.X t) ℂ) i
      (e ((Data.columns P t).symm (Data.columns P t j)))
    rw [Equiv.symm_apply_apply]
    exact congrFun (congrFun ((Data.output_wire P t).trans he) i) j

end Data

variable {γ : Type} [Fintype γ] (H : Reading γ) (s : γ)

open private Data.columns Data.output_wire from ZilberPink.Spectrum.Origin.Wires in
private def Reading.identifiedInverse (hg : (H.W s)⁻¹.det ≠ 0) :
    H.data.Identified (V:=Fin H.d) (System.change (V:=Fin H.d) (H.data.wire s) (H.W s)⁻¹ hg) where
  empty := inferInstanceAs (IsEmpty Empty)
  index := (Data.columns H.data s).symm.trans H.e
  output := by
    rw [H.data.output_change]
    ext i x
    obtain ⟨j,rfl⟩ := (Data.columns H.data s).surjective x
    have he (r : Fin H.d) : H.data.output (H.data.wire s) r (Data.columns H.data s j) =
        H.W s r (H.e j) := congrFun (congrFun (Data.output_wire H.data s) r) j
    change _ = (1 : Matrix (Fin H.d) (Fin H.d) ℂ) i
      (H.e ((Data.columns H.data s).symm (Data.columns H.data s j)))
    rw [Equiv.symm_apply_apply,← nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (H.hW s))]
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ => congrArg ((H.W s)⁻¹ i r * ·) (he r)

namespace Reference
variable {α : Type*} {L : Ultrafilter α} {P : Panel L γ} (D : Reference P) (s : γ)

open private Panel.inverse_det from ZilberPink.Spectrum.Reference.Products

def base : Family D.scales P.V :=
  ((P.run (Expr.leaf s)).change (fun i => ((P.read i).W s)⁻¹) (Panel.inverse_det P s)).extend D.site

theorem product_eq : D.product s = (D.scales.calculus P.V).point (D.base s) := rfl

variable (i : α)
local notation "Q" => (D.scales.P i)
local notation "R" => (P.read i)

def wireIdentified : (Q).Identified (D.wire.sys i) := by
  letI : DecidableEq ((Q).X none) := inferInstanceAs (DecidableEq (P.V i))
  exact (Q).identifiedWire none ((R).data.referenceIndex (D.site i) (P.V i)) rfl

private theorem base_sys :
    (D.base s).sys i = (R).data.extend (D.site i)
      (System.change (V:=P.V i) ((R).data.wire s) ((R).W s)⁻¹ (Panel.inverse_det P s i)) := by
  exact congrArg (fun A : System (R).data.X (P.V i) =>
    (R).data.extend (D.site i) (A.change ((R).W s)⁻¹ (Panel.inverse_det P s i))) (P.run_leaf s i)

def baseIdentified : (Q).Identified ((D.base s).sys i) := by
  rw [D.base_sys]
  exact ((R).identifiedInverse s (Panel.inverse_det P s i)).extend (D.site i)

theorem wire_card (j : (R).κ) :
    Fintype.card (Alphabet (Q).D (D.wire.sys i).μ j) = if j = D.site i then (R).d else 1 := by
  change Fintype.card (Alphabet (Q).D ((Q).wire none).μ j) = _
  rw [Data.alphabet_wire]
  change Fintype.card ((R).data.referenceSite (D.site i) (P.V i) j) = _
  split_ifs with hj
  · have he : (R).data.referenceSite (D.site i) (P.V i) j = P.V i := if_pos hj
    exact (Fintype.card_congr (Equiv.cast he)).trans (Fintype.card_fin _)
  have he : (R).data.referenceSite (D.site i) (P.V i) j = Unit := if_neg hj
  exact (Fintype.card_congr (Equiv.cast he)).trans Fintype.card_unit

theorem base_card (j : (R).κ) :
    Fintype.card (Alphabet (Q).D ((D.base s).sys i).μ j) = Fintype.card ((R).D j) := by
  rw [D.base_sys]
  exact (Fintype.card_congr ((R).data.extendAlphabet (D.site i)
    (System.change (V:=P.V i) ((R).data.wire s) ((R).W s)⁻¹ (Panel.inverse_det P s i)) j)).trans ((R).data.alphabet_wire s j)

end Reference
end
end ZilberPink.Spectrum.Presentation

/-!
## Directed volume of two identity products

For systems without equations, the original volume of the
join per output dimension equals the tagged hub volume.
We bound both shifted volume tests at finite indices. Their
inner limits are integrated tails of the relative law.
-/

namespace ZilberPink.Spectrum.Presentation.Data
open Matrix Heat
noncomputable section
variable (P : Data) {V : Type} [Fintype V] (A B : System P.X V)
local notation "D" => Alphabet P.D A.μ
local notation "E" => Alphabet P.D B.μ
local notation "U" => P.eval.hubVolume P.positive P.nonneg (Placement.plane P.h) P.place
local notation "d" => (Fintype.card V:ℝ)

theorem original_tagged [IsEmpty A.I] [IsEmpty B.I] :
    P.original (A.join B) = d * U (Raw.rows (fun j => D j ⊕ E j)
      (Raw.tagRows D E (P.output A) (P.output B))) := by
  rw [original_join,Adelic.Evaluation.ppVolume_no_equations,joinRows_eq,leftPart,one_smul]
  rfl

variable [DecidableEq V] {P A B} (H : P.Identified A) (K : P.Identified B)

include H in
theorem Identified.inhabited [Nonempty V] (j : P.κ) : Nonempty (D j) :=
  ⟨H.index.symm (Classical.arbitrary V) j⟩

include H in
theorem Identified.original_zero [Nonempty V] : P.original A = 0 := by
  haveI := H.empty
  haveI := H.inhabited
  unfold original
  rw [P.eval.ppVolume_no_equations]
  change d * U (Raw.rows D (P.output A)) = 0
  rw [H.output,identity_volume P.eval P.positive P.nonneg P.pair,mul_zero]

/-- The order of the tags is fixed. The Boolean marks the
branch at which we start, true for the heated product. -/
def switched (P : Data) (A B : System P.X V) (b : Bool) (t : ℝ) :=
  if b then (A.scale (-t/P.τ)).join B else A.join (B.scale (-t/P.τ))

theorem Identified.switched_volume (b : Bool) (t : ℝ) :
    P.original (P.switched A B b t) = d * U (switch D E H.index K.index
      (if b then (Real.exp (-t/P.τ):ℂ) else 1) (if b then 1 else (Real.exp (-t/P.τ):ℂ))) := by
  haveI := H.empty
  haveI := K.empty
  haveI : IsEmpty (A.scale (-t/P.τ)).I := H.empty
  haveI : IsEmpty (B.scale (-t/P.τ)).I := K.empty
  cases b <;> simp only [switched,Bool.false_eq_true,↓reduceIte,switch,one_smul,original_tagged,
    output_scale,H.output,K.output] <;> rfl

include H K in
theorem Identified.gain_bound [Nonempty V] (o : P.κ) (ho : P.h o = 0)
    (hD : ∀ j, j ≠ o → Subsingleton (D j))
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hn : (Fintype.card P.κ : ℝ) ≤ C) (hy : (∑ j, |P.h j|) + P.τ/2 ≤ R)
    (he : energy P.h E ≤ C*R^2) (b : Bool) {t : ℝ} (ht : 0 ≤ t) :
    P.original (P.switched A B b (R*t)) / (d*R) ≤ envelope (2*C+1) t := by
  haveI := H.inhabited
  haveI := K.inhabited
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hh := switch_bound P.eval P.positive P.nonneg P.pair P.place P.h D E
    H.index K.index o ho hD b R hR (R*t)
  have hb := rate_fit P.h P.positive.le hR hn hy
  rw [H.switched_volume K,mul_div_mul_left _ _ hd]
  refine (div_le_div_of_nonneg_right hh hR.le).trans (switch_envelope R _ hR hb.1 hb.2 ?_ ht)
  exact he.trans (by nlinarith only [hC,sq_nonneg R,mul_nonneg hC (sq_nonneg R)])

end
end ZilberPink.Spectrum.Presentation.Data

/-!
## Quadratic tails of a product of heated wires

The volume bound applies to the two orientations separately.
The reference wire lies at height zero. The other product
can have growing dimension, even at the zero-height sites.
-/

namespace ZilberPink.Spectrum.Presentation.Reference
open Heat Filter Transport
open scoped Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {γ : Type} [Fintype γ] {P : Panel L γ}
    (D : Reference P) (s : γ)

local notation "M" => D.scales
local notation "V" => P.V
local notation "O" => D.origin
local notation "x" => D.product s
local notation "A" => D.wire
local notation "B" => D.base s
local notation "q" => Asymptotic.mk (L : Filter α)

private instance (i : α) : Nonempty (P.V i) := ⟨⟨0,(P.read i).dim⟩⟩

def directed (b : Bool) (t : ℝ) := if b then D.lattice.call x O t else D.lattice.call O x t

def reading (b : Bool) (t : ℝ) (i : α) :=
  ((M).P i).original (((M).P i).switched ((A).sys i) ((B).sys i) b (P.R*t)) / (M).s i

private theorem source_zero : (B).value = 0 := by
  rw [Family.value,← map_zero q]
  apply congrArg q
  funext i
  rw [Family.original,(D.baseIdentified s i).original_zero,zero_div,Pi.zero_apply]

private theorem wire_zero : (A).value = 0 := by
  rw [Family.value,← map_zero q]
  apply congrArg q
  funext i
  rw [Family.original,(D.wireIdentified i).original_zero,zero_div,Pi.zero_apply]

theorem directed_reading (b : Bool) (t : ℝ) : D.directed s b t = q (D.reading s b t) := by
  cases b
  · change D.lattice.call O x t = _
    rw [Shifted.call_neg]
    change ((A).join ((B).shift (P.R*(-t)))).value - (A).value = _
    rw [wire_zero,sub_zero,mul_neg]
    rfl
  change D.lattice.call x O t = _
  rw [Shifted.call_neg,Shifted.gain,sup_comm]
  change (((A).shift (P.R*(-t))).join B).value - (B).value = _
  rw [source_zero,sub_zero,mul_neg]
  rfl


/-- A bound independent of the inner dimension at both orientations. -/
structure Estimate (C : ℝ) : Prop where
  pos : 0 < C
  le : ∀ b t, 0 ≤ t → D.directed s b t ≤ Asymptotic.const (L : Filter α) (envelope C t)

open private Scales.cloud_decay from ZilberPink.Spectrum.Origin.Action in
theorem estimate_of_heated {C : ℝ} (hc : 0 ≤ C) (h : P.Heated C) :
    D.Estimate s (2*C+1) := by
  refine ⟨by positivity,fun b t ht => ?_⟩
  rw [D.directed_reading]
  apply Asymptotic.mk_le_of_eventually_le
  filter_upwards [D.zero,h,(Scales.cloud_decay M).eventually (gt_mem_nhds P.pos)] with i hi hw hy
  let H := D.wireIdentified i
  let K := D.baseIdentified s i
  have hD (j : (P.read i).κ) (hj : j ≠ D.site i) :
      Subsingleton (Alphabet ((M).P i).D ((A).sys i).μ j) := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    rw [D.wire_card,if_neg hj]
  have he : energy ((M).P i).h (Alphabet ((M).P i).D ((B).sys i).μ) ≤ C*P.R^2 := by
    refine le_trans ?_ hw.2
    unfold energy
    refine Finset.sum_le_sum fun j _ => ?_
    rw [D.base_card]
    exact le_rfl
  unfold reading
  rw [show (M).s i = Fintype.card (P.V i)*P.R from P.scale_dim i]
  exact H.gain_bound K (D.site i) hi hD hc P.pos hw.1 hy.le he b ht

namespace Estimate
variable {D s} {C : ℝ} (H : D.Estimate s C)

def source : D.lattice.Tails D.origin (D.product s) where
  f := envelope C
  integrable := envelope_integrable H.pos
  vanishes := envelope_limit H.pos
  forward := H.le false
  reverse := H.le true

include H in
theorem bound (K : D.lattice.Tails D.origin (D.product s)) (t : ℝ) (ht : 0 ≤ t) :
    (D.law K).firstAbove t ≤ 2 * envelope C t := by
  unfold law Law.firstAbove
  rw [(D.lattice.laws D.origin).reverse,two_mul]
  refine add_le_add ?_ ?_
  · apply (Asymptotic.const_le (L : Filter α) _ _).mp
    rw [← Shifted.Tails.call_eq]
    exact H.le false t ht
  apply (Asymptotic.const_le (L : Filter α) _ _).mp
  rw [← Shifted.Tails.call_eq]
  exact H.le true t ht

end Estimate
end
end ZilberPink.Spectrum.Presentation.Reference

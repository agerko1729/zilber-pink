import ZilberPink.Spectrum.Parity.Prices

/-!
# Local prices in common units

Compare charts of different widths by using the exponential
of the local log price. Zero tensors are assigned value zero.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open Tensor Local Parity
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} (F : ModularFamily K W)

structure Chart where
  frame : Config ℂ
  distinct : Function.Injective frame.point
  w : ℝ
  pos : 0 < w
  eval : Tensor frame.leg K →+* ℝ
  mono : MonotoneMap (· ≤ ·) eval
  price : ∀ t, F.prices frame t = w * Real.log (eval t)

abbrev Book (K : Type*) [Field K] [NumberField K] :=
  ∀ D : Config ℂ, Places K → Raw D.leg K → ℝ

def ceiling (τ : ℝ) : Book K := fun D v T =>
  Real.exp (F.prices D (ofRaw T)) * (Scaled.placesNorm v).norm T ^ τ

def lowerEntry (τ : ℝ) (D : Config ℂ) (v : Places K) (T : Raw D.leg K) (i : T.Index) :=
  (Scaled.placesNorm (ι:=D.leg) v).a (T.val i)^τ

def validRange (τ : ℝ) (U : Book K) : Prop :=
  ∀ D v T, 0 ≤ U D v T ∧ U D v T ≤ ceiling F τ D v T ∧ ∀ i, lowerEntry τ D v T i ≤ U D v T

theorem ceiling_range (hw : ∀ C, 0 ≤ W C) {τ : ℝ} (hτ : 0 ≤ τ) :
    validRange F τ (ceiling F τ) := by
  intro D v T
  let N := Scaled.placesNorm (ι:=D.leg) v
  have hp : 0 ≤ F.prices D (ofRaw T) := mul_nonneg (hw D)
    (log_nonneg _ (fun _ _ h => F.mono D _ _ (OrderKind.modular.of_le h)) _)
  have hn := Real.rpow_nonneg (N.nonneg T) τ
  refine ⟨mul_nonneg (Real.exp_pos _).le hn,le_rfl,fun i => ?_⟩
  exact (Real.rpow_le_rpow (N.a.nonneg _) (N.entry_le T i) hτ).trans
    (le_mul_of_one_le_left hn (Real.one_le_exp_iff.mpr hp))

namespace Chart
variable {F} (c : Chart F) (τ : ℝ)

abbrev q := τ/(c.w+τ)

omit [Scaling K] in
theorem q_pos (ht : 0 < τ) : 0 < c.q τ := div_pos ht (add_pos c.pos ht)

omit [Scaling K] in
theorem q_lt (ht : 0 < τ) : c.q τ < 1 :=
  (div_lt_one (add_pos c.pos ht)).mpr (lt_add_of_pos_left τ c.pos)

omit [Scaling K] in
theorem q_mul (ht : 0 < τ) : c.q τ * (c.w+τ) = τ := div_mul_cancel₀ _ (add_pos c.pos ht).ne'

omit [Scaling K] in
theorem width_mul (ht : 0 < τ) : (1-c.q τ) * (c.w+τ) = c.w := by
  rw [sub_mul,one_mul,q_mul c τ ht,add_sub_cancel_right]

abbrev sample := LabelSamples c.eval (c.q τ)

def value (ψ : c.sample τ) (v : Places K) (T : Raw c.frame.leg K) :=
  (ψ v).eval T ^ (c.w + τ)

variable (ht : 0 < τ) (ψ : c.sample τ) (v : Places K)
include ht

theorem value_range (T : Raw c.frame.leg K) :
    0 ≤ c.value τ ψ v T ∧ c.value τ ψ v T ≤ ceiling F τ c.frame v T ∧
      ∀ i, lowerEntry τ c.frame v T i ≤ c.value τ ψ v T := by
  let N := Scaled.placesNorm (ι:=c.frame.leg) v
  have hv := valid_weighted c.eval c.mono N (c.q_pos τ ht) (c.q_lt τ ht).le
  have ha := (ψ v).bounds hv T
  have hp := add_pos c.pos ht
  refine ⟨Real.rpow_nonneg ha.1 _,?_,fun i => ?_⟩
  · have hb := ha.2.trans (r_le _ (cost_nonneg c.eval c.mono N (c.q τ)))
    refine (Real.rpow_le_rpow ha.1 hb hp.le).trans ?_
    have hj : 0 ≤ c.eval (ofRaw T) := by simpa using c.mono _ _ (bounded.zero (ofRaw T))
    unfold cost ceiling
    rw [Real.mul_rpow (Real.rpow_nonneg hj _) (Real.rpow_nonneg (N.nonneg T) _),
        ← Real.rpow_mul hj, ← Real.rpow_mul (N.nonneg T), c.q_mul τ ht, c.width_mul τ ht,
        c.price]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (N.nonneg T) _)
    rcases hj.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow c.pos.ne']
      exact (Real.exp_pos _).le
    rw [Real.rpow_def_of_pos h, mul_comm]
  let Q := weightedPrice c.eval c.mono N (c.q_pos τ ht) (c.q_lt τ ht).le (ψ v) (mask_places v)
  have he := Real.rpow_le_rpow (Real.rpow_nonneg (N.a.nonneg _) _) (Q.lower T i) hp.le
  rw [← Real.rpow_mul (N.a.nonneg _), c.q_mul τ ht] at he
  exact he

end Chart
end
end ZilberPink.Spectrum.Adelic

/-!
## Extending a finite chart to all price coordinates

When the sites lie in the chart, group the legs at the
corresponding frame indices. Distinctness of the frame makes
the grouping unique even with repeated sites in the test.
Use the upper bound as a placeholder at all other coordinates.
-/

namespace ZilberPink.Spectrum.Adelic.Chart
open Tensor Local
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} (c : Chart F)

omit [Scaling K] in
theorem width_eq : c.w = W c.frame := by
  have h := c.price 2
  simp only [SpectralFamily.prices,map_ofNat] at h
  exact mul_right_cancel₀ (Real.log_pos (by norm_num)).ne' h.symm

omit [Scaling K] in
theorem eval_eq : c.eval = F.eval c.frame := by
  ext T
  by_cases hz : T = 0
  · simp [hz]
  have hp : 0 < c.eval T := zero_lt_one.trans_le (by simpa using c.mono _ _ (bounded.one hz))
  have hp' : 0 < F.eval c.frame T := zero_lt_one.trans_le
    (by simpa using F.mono c.frame _ _ (OrderKind.modular.of_le (bounded.one hz)))
  have h := c.price T
  rw [SpectralFamily.prices, ← c.width_eq] at h
  exact Real.log_injOn_pos hp hp' (mul_left_cancel₀ c.pos.ne' h.symm)

theorem norm_merge (v : Places K) {D : Config ℂ} (f : D.leg → c.frame.leg) (T : Raw D.leg K) :
    (Scaled.placesNorm v).norm (Raw.merge f T) = (Scaled.placesNorm v).norm T := by
  cases v with
  | inl v => exact LocalNorm.archimedean_merge v.embedding f T
  | inr v => exact LocalNorm.maximum_merge (Scaled.finiteAbs v) f T

variable (τ : ℝ)

open Classical in
def expand (ψ : c.sample τ) : Book K := fun D v T =>
  if e : ∃ g : D.leg → c.frame.leg, D.point = c.frame.point ∘ g
    then c.value τ ψ v (Raw.merge e.choose T) else ceiling F τ D v T

theorem expand_at (ψ : c.sample τ) (v : Places K) {D : Config ℂ}
    (f : D.leg → c.frame.leg) (h : D.point = c.frame.point ∘ f) (T : Raw D.leg K) :
    c.expand τ ψ D v T = c.value τ ψ v (Raw.merge f T) := by
  have e : ∃ g : D.leg → c.frame.leg, D.point = c.frame.point ∘ g := ⟨f,h⟩
  have he : e.choose = f := funext fun i => c.distinct (congrFun (e.choose_spec.symm.trans h) i)
  rw [expand,dif_pos e,he]

theorem expand_range (ht : 0 < τ) (ψ : c.sample τ) (hw : ∀ C, 0 ≤ W C) :
    validRange F τ (c.expand τ ψ) := by
  intro D v T
  by_cases he : ∃ f : D.leg → c.frame.leg, D.point = c.frame.point ∘ f
  swap
  · rw [expand,dif_neg he]
    exact ceiling_range F hw ht.le D v T
  obtain ⟨f,hf⟩ := he
  rw [c.expand_at τ ψ v f hf T]
  obtain ⟨hl,hu,hb⟩ := c.value_range τ ht ψ v (Raw.merge f T)
  refine ⟨hl, hu.trans_eq ?_, fun i => ?_⟩
  · have h : F.prices D (ofRaw T) = F.prices c.frame (ofRaw (Raw.merge f T)) :=
      F.compatible D c.frame f hf (ofRaw T)
    rw [ceiling,ceiling,c.norm_merge,h]
  have hh := hb ((Raw.mergeIndex f T).symm i)
  simp only [lowerEntry,Scaled.placesNorm_a] at hh ⊢
  exact hh

theorem continuous_expand (ht : 0 < τ) : Continuous (c.expand τ) := by
  refine continuous_pi fun D => continuous_pi fun v => continuous_pi fun T => ?_
  by_cases he : ∃ f : D.leg → c.frame.leg, D.point = c.frame.point ∘ f
  · simp only [expand,dif_pos he,value]
    exact (Real.continuous_rpow_const (add_pos c.pos ht).le).comp
      ((Character.continuous_eval (Raw.merge he.choose T)).comp (continuous_apply v))
  simp only [expand,dif_neg he]
  exact continuous_const

end
end ZilberPink.Spectrum.Adelic.Chart

/-!
## Limits of local prices

For each finite set of positions require approximation in the
product topology by sharp local prices on a chart covering it.
Closed rules involving finitely many positions persist.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open Tensor Local Parity
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} (F : ModularFamily K W)
variable (τ : ℝ)

abbrev Point := {U : Book K // validRange F τ U}

omit [Scaling K] in
theorem continuous_coordinate (D : Config ℂ) (v : Places K) (X : Raw D.leg K) :
    Continuous (fun U : Book K => U D v X) :=
  (continuous_apply X).comp ((continuous_apply v).comp (continuous_apply D))

theorem compact_range : IsCompact {U : Book K | validRange F τ U} := by
  have h (D : Config ℂ) (v : Places K) (X : Raw D.leg K) :
      IsCompact {a : ℝ | 0 ≤ a ∧ a ≤ ceiling F τ D v X ∧ ∀ i, lowerEntry τ D v X i ≤ a} := by
    refine (isCompact_Icc (a:=0) (b:=ceiling F τ D v X)).of_isClosed_subset ?_
      fun _ ha => ⟨ha.1,ha.2.1⟩
    simp_rw [Set.setOf_and, Set.setOf_forall]
    exact isClosed_Ici.inter (isClosed_Iic.inter (isClosed_iInter fun _ => isClosed_Ici))
  exact isCompact_pi_infinite fun D => isCompact_pi_infinite fun v => isCompact_pi_infinite (h D v)

instance : CompactSpace (Point F τ) := isCompact_iff_compactSpace.mp (compact_range F τ)

def Covers (c : Chart F) (s : Finset ℂ) : Prop := ∀ x ∈ s, x ∈ Set.range c.frame.point

def Inside (D : Config ℂ) (s : Finset ℂ) : Prop := ∀ i, D.point i ∈ s

def sites (D : Config ℂ) : Finset ℂ := Finset.univ.image D.point

theorem inside_sites (D : Config ℂ) : Inside D (sites D) := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)

omit [Scaling K] in
theorem Covers.factors {c : Chart F} {s : Finset ℂ} (h : Covers F c s) {D : Config ℂ} (hs : Inside D s) :
    ∃ f : D.leg → c.frame.leg, D.point = c.frame.point ∘ f := by
  choose f hf using fun i => h _ (hs i)
  exact ⟨f,funext fun i => (hf i).symm⟩

def Realizes (U : Book K) (c : Chart F) (ψ : c.sample τ) : Prop :=
  ∀ (D : Config ℂ) (p : D.leg → c.frame.leg), D.point = c.frame.point ∘ p →
    ∀ v T, U D v T = c.value τ ψ v (Raw.merge p T)

def localPoints (s : Finset ℂ) : Set (Point F τ) :=
  {u | ∃ (c : Chart F) (ψ : c.sample τ), Covers F c s ∧
    SharpLabels c.eval (c.q τ) ψ ∧ Realizes F τ u.val c ψ}

theorem antitone_local : Antitone (localPoints F τ) := by
  rintro s t h _ ⟨c,ψ,hc,hψ,hu⟩
  exact ⟨c,ψ,fun x hx => hc x (h hx),hψ,hu⟩

abbrev limits := ⋂ s : Finset ℂ, closure (localPoints F τ s)

abbrev Evaluation := ↥(limits F τ)

instance : CompactSpace (Evaluation F τ) := isCompact_iff_compactSpace.mp
  (isClosed_iInter fun _ => isClosed_closure).isCompact

theorem inherit {P : Set (Book K)} (hp : IsClosed P) (s : Finset ℂ)
    (h : ∀ u ∈ localPoints F τ s, u.val ∈ P) (z : Evaluation F τ) : z.val.val ∈ P :=
  closure_minimal h (hp.preimage continuous_subtype_val) (Set.mem_iInter.mp z.property s)

end
end ZilberPink.Spectrum.Adelic

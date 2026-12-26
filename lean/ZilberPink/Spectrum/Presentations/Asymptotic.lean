import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Asymptotic real values

Quotient all real-valued functions by those tending to zero along
a filter. No boundedness is imposed on the functions. Between two
real constants, every class for an ultrafilter has a real limit.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter
open scoped Topology
noncomputable section

variable {α : Type*} (l : Filter α)

private def vanishing : AddSubgroup (α → ℝ) where
  carrier := {a | Tendsto a l (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' ha hb := by simpa only [zero_add] using ha.add hb
  neg_mem' ha := by simpa only [neg_zero] using ha.neg

def Asymptotic := (α → ℝ) ⧸ vanishing l

namespace Asymptotic
instance : AddCommGroup (Asymptotic l) := inferInstanceAs (AddCommGroup ((α → ℝ) ⧸ vanishing l))

def mk : (α → ℝ) →+ Asymptotic l := QuotientAddGroup.mk' (vanishing l)

theorem mk_surjective : Function.Surjective (mk l) := QuotientAddGroup.mk'_surjective _

theorem mk_eq (a b : α → ℝ) :
    mk l a = mk l b ↔ Tendsto (fun i => a i - b i) l (𝓝 0) :=
  QuotientAddGroup.eq_iff_sub_mem

private def Below (a b : α → ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, a i ≤ b i + ε

private theorem below_trans {a b c : α → ℝ} (h : Below l a b) (g : Below l b c) : Below l a c := by
  intro ε he
  filter_upwards [h _ (half_pos he),g _ (half_pos he)] with i hi gi
  linarith

private theorem below_of_eq {a b : α → ℝ} (h : mk l a = mk l b) : Below l a b := by
  intro ε he
  filter_upwards [((mk_eq l a b).mp h).eventually (gt_mem_nhds he)] with i hi
  linarith

private def compare : Asymptotic l → Asymptotic l → Prop :=
  Quotient.lift₂ (Below l) fun a b c d h g => by
    have ha : mk l a = mk l c := Quotient.sound h
    have hb : mk l b = mk l d := Quotient.sound g
    exact propext ⟨fun h => below_trans l (below_of_eq l ha.symm) (below_trans l h (below_of_eq l hb)),
      fun h => below_trans l (below_of_eq l ha) (below_trans l h (below_of_eq l hb.symm))⟩

instance : PartialOrder (Asymptotic l) where
  le := compare l
  le_refl x := by
    obtain ⟨a,rfl⟩ := mk_surjective l x
    exact below_of_eq l rfl
  le_trans x y z := by
    obtain ⟨a,rfl⟩ := mk_surjective l x
    obtain ⟨b,rfl⟩ := mk_surjective l y
    obtain ⟨c,rfl⟩ := mk_surjective l z
    exact below_trans l
  le_antisymm x y := by
    obtain ⟨a,rfl⟩ := mk_surjective l x
    obtain ⟨b,rfl⟩ := mk_surjective l y
    change Below l a b → Below l b a → _
    intro h g
    refine (mk_eq l a b).mpr (Metric.tendsto_nhds.mpr fun ε he => ?_)
    filter_upwards [h _ (half_pos he),g _ (half_pos he)] with i hi gi
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith

theorem mk_le (a b : α → ℝ) :
    mk l a ≤ mk l b ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, a i ≤ b i + ε := Iff.rfl

theorem mk_le_of_eventually_le {a b : α → ℝ} (h : ∀ᶠ i in l, a i ≤ b i) :
    mk l a ≤ mk l b :=
  (mk_le l a b).mpr fun _ he => h.mono fun _ hi => hi.trans (le_add_of_nonneg_right he.le)

instance : IsOrderedAddMonoid (Asymptotic l) where
  add_le_add_left x y h z := by
    obtain ⟨a,rfl⟩ := mk_surjective l x
    obtain ⟨b,rfl⟩ := mk_surjective l y
    obtain ⟨c,rfl⟩ := mk_surjective l z
    rw [← map_add,← map_add,mk_le]
    intro ε he
    filter_upwards [(mk_le l a b).mp h ε he] with i hi
    simp only [Pi.add_apply]
    linarith

def const : ℝ →+ Asymptotic l where
  toFun x := mk l (fun _ => x)
  map_zero' := map_zero (mk l)
  map_add' x y := map_add (mk l) (fun _ => x) (fun _ => y)

theorem mk_eq_const (a : α → ℝ) (x : ℝ) : mk l a = const l x ↔ Tendsto a l (𝓝 x) :=
  (mk_eq l a (fun _ => x)).trans tendsto_sub_nhds_zero_iff

@[simp] theorem const_le [l.NeBot] (x y : ℝ) : const l x ≤ const l y ↔ x ≤ y := by
  change Below l (fun _ => x) (fun _ => y) ↔ _
  constructor
  · intro h
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨_,hi⟩ := (h ε he).exists
    exact hi
  exact fun h ε he => Eventually.of_forall fun _ => h.trans (le_add_of_nonneg_right he.le)

theorem const_injective [l.NeBot] : Function.Injective (const l) :=
  fun _ _ he => le_antisymm ((const_le l _ _).mp he.le) ((const_le l _ _).mp he.ge)

theorem exists_limit (L : Ultrafilter α) (z : Asymptotic (L : Filter α)) {a b : ℝ}
    (ha : const (L : Filter α) a ≤ z) (hb : z ≤ const (L : Filter α) b) :
    ∃ x : ℝ, z = const (L : Filter α) x := by
  obtain ⟨f,rfl⟩ := mk_surjective (L : Filter α) z
  have h : ∀ᶠ i in (L : Filter α), f i ∈ Set.Icc (a-1) (b+1) := by
    filter_upwards [(mk_le _ _ _).mp ha 1 zero_lt_one,(mk_le _ _ _).mp hb 1 zero_lt_one] with i hi gi
    exact ⟨sub_le_iff_le_add.mpr hi,gi⟩
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (L.map f) (le_principal_iff.mpr h)
  exact ⟨x,(mk_eq_const _ f x).mpr hx⟩

end Asymptotic
end
end ZilberPink.Spectrum.Presentation

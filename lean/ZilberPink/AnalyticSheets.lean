import Mathlib.Order.Filter.Germ.Basic
import ZilberPink.Base
import ZilberPink.GenericFilter

/-!
# Distinct analytic sheets

A finite local list of analytic maps is reduced by removing duplicate
germs. At collisions, multiplicities in the reduced list are determined
by the nearby sets of values.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Filter Set
open scoped Topology

variable {k n N P : ℕ} {S : Vec k → Set (Vec n)} {x : Vec k}

private theorem generic_ne {a b : Vec k → Vec n}
    (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x) (hne : ¬ a =ᶠ[𝓝 x] b) :
    ∀ᶠ y in generic x, a y ≠ b y := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ ∀ᶠ y in 𝓝 x, a y i = b y i := by
    by_contra! hn
    exact hne ((eventually_all.mpr hn).mono fun _ h => funext h)
  refine ⟨fun y => a y i - b y i, (analyticAt_pi_iff.mp ha i).sub (analyticAt_pi_iff.mp hb i),
    (not_eventually.mp hi).mono fun _ h => sub_ne_zero.mpr h, ?_⟩
  exact Eventually.of_forall fun _ h he => h (sub_eq_zero.mpr (congrFun he i))

/-- A local list with each analytic germ counted once. -/
structure LocalSheets (S : Vec k → Set (Vec n)) (x : Vec k) (f : Fin N → Vec k → Vec n) : Prop where
  analytic : ∀ i, AnalyticAt ℂ (f i) x
  covers : ∀ᶠ y in 𝓝 x, S y = range (fun i => f i y)
  separates : ∀ᶠ y in generic x, Function.Injective (fun i => f i y)

namespace LocalSheets

theorem of_finset (F : Finset (Vec k → Vec n)) (ha : ∀ f ∈ F, AnalyticAt ℂ f x)
    (he : ∀ᶠ y in 𝓝 x, S y = (fun f => f y) '' (F : Set (Vec k → Vec n))) :
    ∃ (N : ℕ) (f : Fin N → Vec k → Vec n), LocalSheets S x f := by
  classical
  let q := fun f : Vec k → Vec n => (f : Germ (𝓝 x) (Vec n))
  let J := F.image q
  let e := (Fintype.equivFin ↥J).symm
  choose f hf hf' using fun i => Finset.mem_image.mp (e i).property
  refine ⟨_, f, fun i => ha _ (hf i), ?_, ?_⟩
  · have h : ∀ᶠ y in 𝓝 x, ∀ g ∈ F, ∃ i, f i y = g y := by
      apply (eventually_all_finset F).mpr
      intro g hg
      let t : ↥J := ⟨q g, Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩
      have heq : q (f (e.symm t)) = q g := by rw [hf', e.apply_symm_apply]
      exact (Germ.coe_eq.mp heq).mono fun _ h => ⟨e.symm t, h⟩
    filter_upwards [he, h] with y hy hh
    rw [hy]
    apply Subset.antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact hh g hg
    · rintro _ ⟨i, rfl⟩
      exact ⟨f i, hf i, rfl⟩
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  have hne : ¬ f i =ᶠ[𝓝 x] f j := by
    intro h
    have hq : q (f i) = q (f j) := Germ.coe_eq.mpr h
    rw [hf', hf'] at hq
    exact hij (e.injective (Subtype.ext hq))
  exact (generic_ne (ha _ (hf i)) (ha _ (hf j)) hne).mono fun _ h h' => (h h').elim

variable {f : Fin N → Vec k → Vec n} {g : Fin P → Vec k → Vec n}

theorem near (h : LocalSheets S x f) : ∀ᶠ y in 𝓝 x, LocalSheets S y f := by
  filter_upwards [eventually_all.mpr (fun i => (h.analytic i).eventually_analyticAt),
    eventually_eventually_nhds.mpr h.covers, eventually_generic_near h.separates] with y ha hc hs
  exact ⟨ha, hc, hs⟩

/-- Nearby simultaneous separation identifies the two lists of germs
up to a permutation, including at points where values coincide. -/
theorem matching (hf : LocalSheets S x f) (hg : LocalSheets S x g) :
    ∃ e : Fin N ≃ Fin P, ∀ i, f i =ᶠ[𝓝 x] g (e i) := by
  classical
  have hm : ∀ᶠ y in generic x, ∀ i j, f i y = g j y → f i =ᶠ[𝓝 x] g j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : f i =ᶠ[𝓝 x] g j
    · exact Eventually.of_forall fun _ _ => he
    exact (generic_ne (hf.analytic i) (hg.analytic j) he).mono fun _ h h' => (h h').elim
  obtain ⟨y, h₁, h₂, h₃, h₄, h₅⟩ :=
    (hf.separates.and (hg.separates.and ((hf.covers.filter_mono generic_le_nhds).and
      ((hg.covers.filter_mono generic_le_nhds).and hm)))).exists
  have heq := h₃.symm.trans h₄
  have h (i : Fin N) : ∃ j, g j y = f i y := by
    change f i y ∈ range (fun j => g j y)
    rw [← heq]
    exact mem_range_self i
  choose u hu using h
  have hi : Function.Injective u := fun i j hij =>
    h₁ ((hu i).symm.trans (hij ▸ hu j))
  have hs : Function.Surjective u := by
    intro j
    have h : g j y ∈ range (fun i => f i y) := heq.symm ▸ mem_range_self j
    obtain ⟨i, hi⟩ := h
    exact ⟨i, h₂ ((hu i).trans hi)⟩
  exact ⟨Equiv.ofBijective u ⟨hi, hs⟩, fun i => h₅ i _ (hu i).symm⟩

theorem length_eq (hf : LocalSheets S x f) (hg : LocalSheets S x g) : N = P := by
  obtain ⟨e, _⟩ := hf.matching hg
  simpa using Fintype.card_congr e

end LocalSheets
end ZilberPink.ComplexGerms

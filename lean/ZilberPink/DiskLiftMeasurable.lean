import ZilberPink.DiskLiftBorel
import ZilberPink.DiskLiftTables
import ZilberPink.DiskMeasureFormula

/-!
# Simultaneous measurable complex embeddings of a finite extension
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FieldCover

variable {k L H : Type} [Field k] [Field L] [Algebra k L]

open FunctionField MeasureTheory

open Cardinal in
theorem countable_K (n : ℕ) : Countable (K n) := by
  have : Countable (ZPoly n) := mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  have hi : Function.Surjective (fun p : ZPoly n × ZPoly n => incl n p.1 / incl n p.2) :=
    fun x => ⟨((rep x).num, (rep x).den),(rep x).eq⟩
  exact hi.countable

variable {α : Type} [MeasurableSpace α]

theorem measurable_lists [Countable k] [Countable L] (φ : α → k → ℂ)
    (h : ∀ y, Measurable (fun z => φ z y)) : Measurable (fun p : α × Table k L => Lists (φ p.1) p.2) := by
  unfold Lists
  apply Measurable.and
  · apply Measurable.forall
    intro i
    repeat' apply Measurable.and
    all_goals fun_prop
  change Measurable (fun p : α × Table k L => ∀ i j, p.2 i = p.2 j → i = j)
  fun_prop

variable {n : ℕ} [Algebra (K n) L] [FiniteDimensional (K n) L]

theorem exists_arch (P : Distribution n) :
    ∃ σ : Vec n → Table (K n) L, Measurable σ ∧ ∀ᵐ z ∂P.μ, Lists (fun y => arch y z) (σ z) := by
  have := countable_K n
  have : Countable L := (Module.finBasis (K n) L).equivFun.injective.countable
  let R := fun p : Vec n × Table (K n) L => Lists (fun y => arch y p.1) p.2
  have hR : Measurable R := measurable_lists (fun z y => arch y z) arch_measurable
  have hr x f (e : Equiv.Perm (Fin (Module.finrank (K n) L))) (h : R (x,f)) : R (x,f ∘ e) :=
    ⟨fun i => h.1 (e i),h.2.comp e.injective⟩
  obtain ⟨σ,hm,hs⟩ := exists_borel_table R hR hr (fun _ _ _ hf hg => Lists.unique hf hg)
  refine ⟨σ,hm,?_⟩
  filter_upwards [arch_ae P] with z hz
  obtain ⟨φ,hφ,-⟩ := hz
  obtain ⟨A⟩ := FieldCover.exists_above (L:=L) φ
  apply hs
  refine ⟨fun i y => A.map i y,?_⟩
  change Lists (fun y => arch y z) _
  rw [← funext hφ]
  exact A.lists

end FieldCover
end
end ZilberPink.Precision.DiskMoments

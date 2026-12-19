import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Local enumerations of the fibers of a finite covering
-/

namespace ZilberPink.Coordinates.DirectImage

open Set Function Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {q : ℕ}

structure SheetsAt (f : X → Y) (q : ℕ) (y : Y) where
  U : Set Y
  isOpen : IsOpen U
  mem : y ∈ U
  order : ∀ z, Fin q ≃ ↥(f ⁻¹' {z})
  cont : ∀ i, ContinuousOn (fun z => (order z i).val) U

theorem exists_sheetsAt (hf : IsCoveringMap f) (b : ∀ z, Fin q ≃ ↥(f ⁻¹' {z})) (y : Y) :
    Nonempty (SheetsAt f q y) := by
  classical
  obtain ⟨_,U,hy,ho,_,E,hE⟩ := hf y
  have hh (p : U × ↥(f ⁻¹' {y})) : f (E.symm p).val = p.1.val := by
    rw [← hE, E.apply_symm_apply]
  let g := fun (z : U) (i : Fin q) => E.symm (z,b y i)
  let j := fun (z : U) (i : Fin q) => (⟨(g z i).val, hh (z,b y i)⟩ : f ⁻¹' {z.val})
  have hj (z : U) : Bijective (j z) := by
    constructor
    · intro i k he
      have he' : g z i = g z k := Subtype.ext (congrArg (fun a : ↥(f ⁻¹' {z.val}) => a.val) he)
      exact (b y).injective (congrArg Prod.snd (E.symm.injective he'))
    intro x
    let a : f ⁻¹' U := ⟨x.val, by change f x.val ∈ U; rw [x.property]; exact z.property⟩
    let i := (b y).symm (E a).2
    have he : (z, b y i) = E a := Prod.ext (Subtype.ext ((hE a).trans x.property).symm)
      ((b y).apply_symm_apply _)
    have ht : g z i = a := by unfold g; rw [he, E.symm_apply_apply]
    exact ⟨i,Subtype.ext (congrArg (fun t : ↥(f ⁻¹' U) => t.val) ht)⟩
  let l := fun z => if h : z ∈ U then Equiv.ofBijective (j ⟨z,h⟩) (hj _) else b z
  refine ⟨⟨U, ho, hy, l, fun i => ?_⟩⟩
  rw [continuousOn_iff_continuous_restrict]
  have ht : Continuous (fun z : U => (g z i).val) :=
    continuous_subtype_val.comp (E.symm.continuous.comp (continuous_id.prodMk continuous_const))
  apply ht.congr
  intro z
  change _ = (l z.val i).val
  unfold l
  rw [dif_pos z.property]
  rfl

theorem exists_sheets [PathConnectedSpace Y] (hf : IsCoveringMap f) (y : Y)
    (hy : (f ⁻¹' {y}).Finite) :
    ∃ q, Nonempty (∀ z, SheetsAt f q z) := by
  classical
  letI := hy.fintype
  let q := Fintype.card ↥(f ⁻¹' {y})
  let b := (Fintype.equivFin ↥(f ⁻¹' {y})).symm
  let c := fun z : Y => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y z)
  let a := fun z => b.trans (Equiv.ofBijective (hf.monodromy (c z)) (hf.monodromy_bijective (c z)))
  exact ⟨q, ⟨fun z => (exists_sheetsAt hf a z).some⟩⟩

end ZilberPink.Coordinates.DirectImage

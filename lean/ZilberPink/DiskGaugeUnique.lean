import ZilberPink.DiskGaugeChart
import ZilberPink.YPBasis

/-!
# A unique comparison germ at one point gives unique germs at all points
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open DiskFlow Metric
variable {x z : ℂ} {M N : Mat r} {S : Set ℂ}

def UniqueAt (a : Fin r → ℤ) (A B : Data r) (x : ℂ) := ∃! M, Germ a A B x M

theorem along_germ (ho : IsOpen S) (h : ∀ z ∈ S, Along a A B F G z) (hx : x ∈ S) :
    Germ a A B x (F x) := ⟨F,G,rfl,(ho.eventually_mem hx).mono h⟩

namespace ComparisonDisk
variable (D : ComparisonDisk A B S)
include D

theorem unique (hx : x ∈ S) (hf : ∀ z ∈ S, Between (A none) (B none) F z)
    (hg : ∀ z ∈ S, Between (A none) (B none) G z) (he : F x = G x) : EqOn F G S := by
  have hh := D.isOpen.eventually_mem hx
  have h₁ := connected_germ (hh.mono D.left) (hh.mono D.right) (hh.mono hf)
  have h₂ := connected_germ (hh.mono D.left) (hh.mono D.right) (hh.mono hg)
  rw [he] at h₁
  exact (D.analytic hf).eqOn_of_preconnected_of_eventuallyEq (D.analytic hg) D.connected hx (h₁.trans h₂.symm)

theorem propagate (hx : x ∈ S) (hz : z ∈ S) (h : UniqueAt a A B x) : UniqueAt a A B z := by
  obtain ⟨M,hM,hu⟩ := h
  obtain ⟨U,W,he,k⟩ := D.extend hx hM
  refine ⟨U z,along_germ D.isOpen k hz,fun N hN => ?_⟩
  obtain ⟨V,T,hv,l⟩ := D.extend hz hN
  have h₀ : V x = U x := (hu _ (along_germ D.isOpen l hx)).trans he.symm
  exact hv.symm.trans (D.unique hx (fun t ht => (l t ht).1) (fun t ht => (k t ht).1) h₀ hz)

end ComparisonDisk

theorem UniqueAt.propagate (ha : RationalInParameter P A) (hb : RationalInParameter P B)
    (hx : x ∉ P) (h : UniqueAt a A B x) (hz : z ∉ P) : UniqueAt a A B z := by
  letI := PathCover.pathConnected_punctured P
  let f := fun t : PathCover.punctured P => UniqueAt a A B t.val
  have hh : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    obtain ⟨S,ht,⟨D⟩⟩ := exists_disk ha hb t.property
    filter_upwards [continuous_subtype_val.continuousAt.eventually (D.isOpen.eventually_mem ht)] with w hw
    exact propext ⟨D.propagate hw ht,D.propagate ht hw⟩
  exact (hh.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨z,hz⟩).mp h

end FilteredLine
end
end ZilberPink.Fuchsian

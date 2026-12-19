import ZilberPink.ACMControl

/-!
# Obtaining sections for product readings on all samples

The kernel in these products is the annihilator of
the wire subgroup. Sections for other samples can be
chosen arbitrarily.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

namespace Packet

open Readings Filter
open scoped Topology

variable {q : ℕ} (I : Ultrafilter ℕ) (F : ℕ → Frame q) (J : ℕ → Finset (Fin q))
    (s h b : ℕ → ℕ) (t : ℕ) (Δ : Subgroups q)

abbrev Pad (i : ℕ) := BandLabels (J i) (h i) (b i)

abbrev Kernel (i : ℕ) := annihilator (F i) (J i) (Δ i) (h i) (b i)

abbrev CellLabels (i : ℕ) := Pad J h b i ⧸ Kernel F J h b Δ i

abbrev proj (i : ℕ) : Pad J h b i →+ CellLabels F J h b Δ i :=
  QuotientAddGroup.mk' (Kernel F J h b Δ i)

abbrev SectionAt (i : ℕ) :=
  {σ : CellLabels F J h b Δ i → Pad J h b i // Function.RightInverse σ (proj F J h b Δ i)}

abbrev Sections := ∀ i, SectionAt F J h b Δ i

def HasProduct (σ : Sections F J h b Δ) (x d : Reading J h b) : Prop :=
  ∀ᶠ i in (I : Filter ℕ), ∃ c, Product (proj F J h b Δ i) (x i) (σ i).val c (d i)

def kernelLoss (d : Reading J h b) (i : ℕ) : ℝ := by
  classical
  exact loss (fun x : Kernel F J h b Δ i => d i x.val)

theorem kernelLoss_id (i : ℕ) : kernelLoss F J h b Δ (fun _ => id) i = 0 := by
  classical
  exact loss_of_injective Subtype.val_injective

variable {I F J h b Δ}

theorem sections_of_split {x : Reading J h b} (hx : Split I F J h b Δ x) :
    ∃ σ, HasProduct I F J h b Δ σ x (fun _ => id) := by
  classical
  let P (i : ℕ) (σ : SectionAt F J h b Δ i) := ∃ c, Product (proj F J h b Δ i) (x i) σ.val c id
  have he : ∀ᶠ i in (I : Filter ℕ), ∃ σ, P i σ := by
    filter_upwards [hx] with i hi
    obtain ⟨σ,c,hc⟩ := hi.product
    exact ⟨⟨σ,hc.section_eq⟩,c,hc⟩
  have hn (i : ℕ) : Nonempty (SectionAt F J h b Δ i) := by
    choose σ hσ using QuotientAddGroup.mk'_surjective (Kernel F J h b Δ i)
    exact ⟨⟨σ,hσ⟩⟩
  let σ : Sections F J h b Δ := fun i => if hp : ∃ σ, P i σ then hp.choose else Classical.choice (hn i)
  refine ⟨σ,?_⟩
  filter_upwards [he] with i hi
  change P i (σ i)
  simpa only [σ,dif_pos hi] using hi.choose_spec

end Packet

end SubspaceDetection

end
end ZilberPink.DyadicOrbit

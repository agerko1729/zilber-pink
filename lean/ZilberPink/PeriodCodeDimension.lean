import ZilberPink.PeriodClassPieces
import ZilberPink.PeriodSlicePieces
import ZilberPink.SmoothFinitePieces

/-!
# Algebraic recovery of every period dimension from a single piecewise regular map
-/

/-!
## Finite projective image closures for a global period code
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation.PeriodCode

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X} {Γ : Subgroup (RationalChange r)}
  {hg : V.monodromyGroup z ≤ Γ} (D : V.PeriodCode hg) (hl : V.DomainLevel A.smooth z Γ)
  (Y : Subvariety A.X)

def piece := (D.pieces Y).choose

theorem regular : (D.piece Y).B.M.RegularInCharts (Ambient.model D.d) (D.code ∘ (D.piece Y).val) :=
  (D.pieces Y).choose_spec

def target := (D.regular Y).imageClosure (whole (D.piece Y).B.X)

include hl in
theorem target_dim : sdim (D.target Y) = V.data.p Y := by
  have he := V.period_dimension_of_classes A.smooth hg hl (A := (D.piece Y).B) (D.piece Y).regular
    (D.regular Y) (whole (D.piece Y).B.X) (fun a _ b _ => D.equal _ _)
  rw [(D.piece Y).image_of_whole] at he
  exact he.symm

theorem target_eq : (D.target Y : Set _) = closure (D.code '' range (D.piece Y).val) := by
  change closure ((D.code ∘ (D.piece Y).val) '' univ) = _
  rw [image_univ,range_comp]

theorem target_subset : (D.target Y : Set _) ⊆ closure (D.code '' (Y : Set A.X)) := by
  rw [D.target_eq Y,(D.piece Y).range_val]
  exact closure_mono (image_mono inter_subset_right)

theorem finite_cover :
    ∃ S : Set (Subvariety A.X), S.Finite ∧ (∀ Z ∈ S, Z ≤ Y) ∧
      closure (D.code '' (Y : Set A.X)) = ⋃ Z ∈ S, (D.target Z : Set _) := by
  obtain ⟨S,hS,hY,hc⟩ := SmoothPiece.finite_cover D.piece Y
  refine ⟨S,hS,hY,Subset.antisymm ?_ ?_⟩
  · refine closure_minimal ?_ (hS.isClosed_biUnion fun Z _ => (D.target Z).isClosed)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨Z,hZ,hr⟩ := hc _ hx
    refine mem_iUnion₂.mpr ⟨Z,hZ,?_⟩
    rw [D.target_eq]
    exact subset_closure ⟨x,hr,rfl⟩
  exact iUnion₂_subset fun Z hZ => (D.target_subset Z).trans (closure_mono (image_mono (hY Z hZ)))

end Variation.PeriodCode
end
end ZilberPink.Coordinates

/-! ## Recovering dimensions -/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation.PeriodCode

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X} {Γ : Subgroup (RationalChange r)}
  {hg : V.monodromyGroup z ≤ Γ} (D : V.PeriodCode hg) (hl : V.DomainLevel A.smooth z Γ)
  (Y : Subvariety A.X)

def dimensions : Set ℤ := sdim '' inside (closure (D.code '' (Y : Set A.X)))

include hl in
theorem greatest : IsGreatest (D.dimensions Y) (V.data.p Y) := by
  classical
  refine ⟨⟨D.target Y,D.target_subset Y,D.target_dim hl Y⟩,?_⟩
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨S,hS,hle,he⟩ := D.finite_cover Y
  let f := fun Z => (D.target Z : Set (Ambient.Space D.d))
  have hf := hS.image f
  have hsub : (B : Set _) ⊆ ⋃₀ (hf.toFinset : Set (Set (Ambient.Space D.d))) := by
    rw [hf.coe_toFinset,sUnion_image,← he]
    exact hB
  have hc (C) (hC : C ∈ hf.toFinset) : IsClosed C := by
    obtain ⟨Z,_,rfl⟩ := hf.mem_toFinset.mp hC
    exact (D.target Z).isClosed
  obtain ⟨C,hC,hBC⟩ := isIrreducible_iff_sUnion_isClosed.mp B.isIrreducible hf.toFinset hc hsub
  obtain ⟨Z,hZ,rfl⟩ := hf.mem_toFinset.mp hC
  have h₁ := Order.height_mono (show B ≤ D.target Z from hBC)
  have h₂ := ((Ambient.model D.d).height_lt_top (D.target Z)).ne
  have h₃ := ((Ambient.model D.d).height_lt_top B).ne
  have hdim : sdim B ≤ sdim (D.target Z) := by
    apply Int.ofNat_le.mpr
    apply Nat.cast_le (α := ℕ∞) |>.mp
    rwa [ENat.coe_toNat h₂,ENat.coe_toNat h₃]
  rw [D.target_dim hl Z] at hdim
  exact hdim.trans (V.period_mono (hle _ hZ))

end Variation.PeriodCode
end
end ZilberPink.Coordinates

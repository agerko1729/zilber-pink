import ZilberPink.ArithmeticGainDrops
import ZilberPink.EllipticPowerInputs

/-!
# Arithmetic tests in a fixed model with arithmetic special subvarieties
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {Y : Subvariety B.X}

theorem BoundsDrops.arithmetic (h : V.BoundsDrops Y) : V.BoundsArithmeticDrops Y := by
  obtain ⟨D,hD,hn,he⟩ := h
  exact ⟨D,hD,hn,fun Z hZ _ => he Z hZ⟩

theorem boundsDrops_of_min (h : ∀ Z ≤ Y, V.data.e Y ≤ V.data.e Z) : V.BoundsDrops Y :=
  ⟨∅,isClosed_empty,Y.isIrreducible.nonempty.empty_ssubset,fun Z hZ ht => (ht.not_ge (h Z hZ)).elim⟩

theorem boundsDrops_of_finite (h : (optima V.data.e (inside (Y : Set B.X))).Finite) : V.BoundsDrops Y := by
  let S := (fun W : Subvariety B.X => (W : Set B.X)) '' (optima V.data.e (inside (Y : Set B.X)) \ {Y})
  have hs : S.Finite := (h.subset diff_subset).image _
  have hc : ∀ D ∈ S, IsClosed D := by rintro _ ⟨W,_,rfl⟩; exact W.isClosed
  have hl : ∀ D ∈ S, D ⊂ (Y : Set B.X) := by
    rintro _ ⟨W,⟨hw,hn⟩,rfl⟩
    exact (show W < Y from lt_of_le_of_ne hw.1 hn)
  refine ⟨⋃₀ S,?_,?_,?_⟩
  · rw [sUnion_eq_biUnion]; exact hs.isClosed_biUnion hc
  · refine lt_iff_le_not_ge.mpr ⟨sUnion_subset (fun D hD => (hl D hD).le),fun hy => ?_⟩
    have he : (Y : Set B.X) ⊆ ⋃₀ (hs.toFinset : Set (Set B.X)) := by rwa [hs.coe_toFinset]
    obtain ⟨D,hD,he⟩ := isIrreducible_iff_sUnion_isClosed.mp Y.isIrreducible hs.toFinset
      (fun D hD => hc D (hs.mem_toFinset.mp hD)) he
    exact (hl D (hs.mem_toFinset.mp hD)).not_ge he
  intro Z hzy he
  have inc := sdim_strictMono B.smooth.1
  obtain ⟨W,hw,hzw,hd⟩ := exists_optimal_above sdim V.data.e (inside (Y : Set B.X)) (sdim Y)
    (fun _ h => inc.monotone h) (fun _ _ _ _ h => inc h) hzy
  have hn : W ≠ Y := fun h => (hd.trans_lt he).ne (congrArg V.data.e h)
  exact fun _ hx => ⟨W,⟨W,⟨hw,hn⟩,rfl⟩,hzw hx⟩

theorem BoundsDrops.finite_curve (h : V.BoundsDrops Y) (hd : sdim Y ≤ 1) :
    (optima V.data.e (inside (Y : Set B.X))).Finite := by
  letI := B.M.noetherian
  apply finite_optima_of_local_drops Y.isClosed
  intro Z hZ
  by_cases he : Z = Y
  · exact he.symm ▸ h
  have ht := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (show Z ≤ Y from hZ) he)
  apply boundsDrops_of_min
  intro W hw
  by_contra! hh
  have hwz := sdim_strictMono B.smooth.1 (lt_of_le_of_ne hw (fun he => hh.ne (congrArg V.data.e he)))
  have hn : 0 ≤ sdim W := Int.natCast_nonneg _
  omega

variable (h : V.ArithmeticSpecials) (hB : B.M.StableOverAlgebraics)
include h hB

theorem ArithmeticSpecials.finiteOptima_iff_arithmetic_drops :
    V.FiniteOptima ↔ ∀ Y : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
      V.BoundsArithmeticDrops Y := by
  refine ⟨fun hv Y _ => (boundsDrops_of_finite (hv _ Y.isClosed)).arithmetic,fun hf => ?_⟩
  letI := B.M.noetherian
  exact (nonDenseDrops_iff_finite_optima V.data.e B.smooth.1).mp fun Y =>
    h.of_envelope hB (hf _ (hB.envelope_defined Y))

theorem ArithmeticSpecials.finiteOptima_iff_arithmetic : V.FiniteOptima ↔ V.ArithmeticOptimaFinite := by
  refine ⟨fun hv A hA => hv A ?_,fun hf => (h.finiteOptima_iff_arithmetic_drops hB).mpr ?_⟩
  · exact B.M.isClosed_of_described (Chow.described_of_definedOverAlgebraics
      (B.M.coordinates_pos (Classical.arbitrary B.X)) hA)
  exact fun Y hY => (boundsDrops_of_finite (hf _ hY)).arithmetic

end
end ZilberPink.Coordinates.Variation

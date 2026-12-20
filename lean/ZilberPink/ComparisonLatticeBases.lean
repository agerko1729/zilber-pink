import ZilberPink.ComparisonLatticeReference

/-!
# The general height test in all tensor formats

Only a single format appears in polynomial marked height. On
a smooth base this test is equivalent to short bases in every
format at every point of maximal group dimension.
-/

namespace ZilberPink.Coordinates.Variation

open Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

theorem genericMark_bases (hs : M.Smooth) :
    ∃ N : ℕ → ℕ → ℕ, ∀ (z : X) (Z : Subvariety X) (s : V.GenericMark z Z) (x : X),
      x ∈ (Z : Set X) → V.dimPointLie x = V.data.g Z →
        V.MarkedBasisBound (V.Q z) x (fun m k => (2+s.height)^N m k) := by
  let L : Mat r →ₗ[ℂ] Mat r := LinearMap.id
  choose N hN using fun m k => IntegralImages.basisHeight_map L V.weight V.label m k
  refine ⟨N,fun z Z s x hx hm => ?_⟩
  have h : V.MarkedBasisBound (V.Q z) s.x (fun m k => (2+s.height)^N m k) := by
    refine ⟨s.e,s.integral,s.isometry,s.polarized,fun m k => ?_⟩
    have he := hN m k s.polarized s.polarized (Submodule.map_id _)
    have hb := basisHeight_spec V.weight V.label s.frame m k
    exact ⟨hb.1.trans he,fun j hj t => (hb.2 j hj t).mono he⟩
  exact h.transfer hs s.mem hx s.generic hm

theorem hasHeightComparison_iff_all_bases (hs : M.Smooth) (z : X) :
    V.HasHeightComparison ↔ ∃ N : ℕ → ℕ → ℕ, ∀ (Z : Subvariety X),
      Chow.DefinedOverAlgebraics M.chow (Z : Set X) → ∀ x ∈ (Z : Set X), V.dimPointLie x = V.data.g Z →
        V.MarkedBasisBound (V.Q z) x (fun m k => (2+M.chartCost Z)^N m k) := by
  rw [V.hasHeightComparison_iff_marked_height]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := h.at_reference z
    obtain ⟨N,hN⟩ := V.genericMark_bases hs
    refine ⟨fun m k => (3+d)*N m k,fun Z hZ x hx hm => ?_⟩
    obtain ⟨s,h⟩ := hd Z hZ
    apply (hN z Z s x hx hm).mono
    intro m k
    dsimp only
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    have h₁ : 1 ≤ (2+M.chartCost Z)^d := one_le_pow₀ (by omega)
    exact (show 2+s.height ≤ 3*(2+M.chartCost Z)^d by omega).trans (IntegralImages.mul_pow_le (by omega) 3 d)
  rintro ⟨N,hN⟩
  let p := V.testFormat
  refine ⟨z,N p.1 p.2,fun Z hZ => ?_⟩
  obtain ⟨x,hx,hm⟩ := (V.group_isGreatest Z).1
  obtain ⟨e,he,hq,_,h⟩ := hN Z hZ x hx hm
  let s : V.GenericMark z Z := ⟨x,hx,hm,e,he,hq⟩
  exact ⟨s,basisHeight_le _ _ _ _ _ (h p.1 p.2)⟩

end
end ZilberPink.Coordinates.Variation

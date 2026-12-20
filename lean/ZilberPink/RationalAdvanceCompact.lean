import ZilberPink.RationalAdvanceMetric
import ZilberPink.RationalAdvanceSite
import ZilberPink.ABRInterior

/-!
# Projector denominators for subvarieties meeting a compact set

In this comparison neither the model nor the subvarieties need arithmetic equations.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter GradingProjector
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

private theorem near_diagonal (x : B.X) :
    ∃ U : ℕ, 1 ≤ U ∧ B.M.Near x (fun y => ∃ γ : Path (B.M.point y) (B.M.point x),
      ∀ i, (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ U) := by
  obtain ⟨u,hu,h⟩ := V.near_weil_bound B.smooth (V.covers x)
  obtain ⟨U,hU⟩ := exists_nat_ge u
  refine ⟨U,by exact_mod_cast hu.trans hU,?_⟩
  apply ((V.open_connectedPatch B.smooth x x (V.mem_connectedPatch x)).and h).mono
  rintro y ⟨hy,hh⟩
  obtain ⟨γ,hγ⟩ := V.realizes_transported_pieces hy (.refl (B.M.point x))
  rw [V.transportChange_refl_l,one_mul] at hγ
  have he := torusOperator_eq_of_pieces_eq V.weight V.label V.label _ _
    (V.polarized_transportedFrame γ).basis (V.polarized _ _ (V.connectedPatch_subset _ hy)).basis hγ Complex.I
  refine ⟨γ,fun i => ?_⟩
  rw [weilForm,he]
  exact (hh i).trans hU

private theorem local_power (c u y n : ℕ) :
    c*(1+u*y)^n ≤ (2+y)^(c+(u+1)*n) := by
  refine (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_left
    (Nat.mul_le_mul_right y (show u ≤ 2^u from Nat.lt_two_pow_self.le)) 1) n)).trans ?_
  exact scale_bound c n u 0 y

private theorem compact_of_local {f g : Subvariety B.X → ℕ} {K : Set B.M.Points} (hk : IsCompact K)
    (h : ∀ x : B.X, ∃ n : ℕ, B.M.Near x (fun y => ∀ Z : Subvariety B.X,
      y ∈ (Z : Set B.X) → f Z ≤ (2+g Z)^n)) :
    ∃ N : ℕ, ∀ Z : Subvariety B.X, (K ∩ B.M.value ⁻¹' (Z : Set B.X)).Nonempty → f Z ≤ (2+g Z)^N := by
  classical
  choose a ha using fun x : B.M.Points => h (B.M.value x)
  let U := fun x => {y : B.M.Points | ∀ Z : Subvariety B.X, B.M.value y ∈ (Z : Set B.X) →
    f Z ≤ (2+g Z)^(a x)}
  have hu (x) : U x ∈ 𝓝 x := (B.M.eventually_point_iff (B.M.value x) (fun y => y ∈ U x)).mpr (ha x)
  obtain ⟨S,_,hS⟩ := hk.elim_nhds_subcover U fun x _ => hu x
  refine ⟨S.sup a,?_⟩
  rintro Z ⟨x,hx,hZ⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hS hx)
  exact (hxy Z hZ).trans (Nat.pow_le_pow_right (by omega) (Finset.le_sup hy))

theorem denominator_on_compact {K : Set B.M.Points} (hk : IsCompact K) :
    ∃ N : ℕ, ∀ Y : Subvariety B.X, (K ∩ B.M.value ⁻¹' (Y : Set B.X)).Nonempty →
      lieDenominator V Y ≤ (2+V.intrinsicHeight Y)^N := by
  apply compact_of_local hk
  intro x
  obtain ⟨C,N,k,h⟩ := denominator_of_sample V x
  obtain ⟨U,hU,hb⟩ := near_diagonal V x
  refine ⟨C+(U^k+1)*N,hb.mono ?_⟩
  rintro y ⟨γ,hγ⟩ Y hy
  exact (h Y y hy γ U hU hγ).trans (local_power C _ _ N)

theorem height_on_compact {K : Set B.M.Points} (hk : IsCompact K) :
    ∃ N : ℕ, ∀ Y : Subvariety B.X, (K ∩ B.M.value ⁻¹' (Y : Set B.X)).Nonempty →
      V.intrinsicHeight Y ≤ (2+lieDenominator V Y)^N := by
  apply compact_of_local hk
  intro x
  obtain ⟨C,N,h⟩ := height_of_sample V x
  obtain ⟨U,hU,hb⟩ := near_diagonal V.endomorphisms.endomorphisms x
  refine ⟨C+(U+1)*N,hb.mono ?_⟩
  rintro y ⟨γ,hγ⟩ Y hy
  rw [V.endomorphisms.endFrame_eq,V.endFrame_eq] at hγ
  exact (h Y y hy γ U hU hγ).trans (local_power C _ _ N)


end
end ZilberPink.Coordinates.RationalAdvance

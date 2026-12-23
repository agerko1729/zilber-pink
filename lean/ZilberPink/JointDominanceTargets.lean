import ZilberPink.JointDominanceLie
import ZilberPink.JointDominanceCurves
import ZilberPink.JointDominanceDetection

/-!
# More targets for Hodge realization

A regular map with virtually solvable loop kernel
transfers the target property to its source. Examples
include covers of products of curves. The auxiliary
curves and maps can have arbitrary complex coefficients.
-/

/-!
## Enlarging a kernel by a virtually solvable subgroup

Perfection of the normal monodromy Lie algebra puts it
in the closure of every term of a derived series. Thus
a virtually solvable quotient contributes no additional
Lie directions.
-/

namespace ZilberPink.Coordinates.Variation

open Set
open scoped commutatorElement
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)
    {K J : Subgroup (A.M.Loops z)}

theorem subgroupLie_of_relIndex (hle : J ≤ K) (hi : J.relIndex K ≠ 0) :
    V.subgroupLie z J = V.subgroupLie z K := by
  let ρ := V.loopChange z
  have h : (J.map ρ).relIndex (K.map ρ) ≠ 0 := by
    rw [← Subgroup.relIndex_comap]
    exact mt (Subgroup.relIndex_eq_zero_of_le_left (show J ≤ (J.map ρ).comap ρ from fun a ha => ⟨a,ha,rfl⟩)) hi
  exact SetLike.coe_injective (lie_matrixClosure_eq (Subgroup.map_mono hle) h)

theorem subgroupLie_le_derived [K.Normal] (hle : J ≤ K) (hi : J.relIndex K ≠ 0) (n : ℕ) :
    V.subgroupLie z K ≤ V.subgroupLie z ((derivedSeries J n).map J.subtype) := by
  induction n with
  | zero =>
    rw [derivedSeries_zero,show (⊤ : Subgroup J).map J.subtype = J by ext; simp,V.subgroupLie_of_relIndex z hle hi]
  | succ n ih =>
    let Γ := ((derivedSeries J n).map J.subtype).map (V.loopChange z)
    let Δ := ((derivedSeries J (n+1)).map J.subtype).map (V.loopChange z)
    have hc : ∀ e ∈ Γ, ∀ f ∈ Γ, e*f*e⁻¹*f⁻¹ ∈ Δ := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨x*y*x⁻¹*y⁻¹,Subgroup.commutator_mem_commutator hx hy,rfl⟩,by simp⟩
    have hr := (rational_matrixClosure Γ).derivedSpan_le_of_commutator (rational_matrixClosure Δ)
      (fun _ h₁ _ h₂ => commutator_mem_matrixClosure hc h₁ h₂)
    have he : derivedSpan (matrixClosure (K.map (V.loopChange z))) = V.subgroupLie z K := V.perfect_normal_monodromy z K
    rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨X,hX,Y,hY,rfl⟩
    exact hr (bracket_mem_derivedSpan (ih hX) (ih hY))

theorem subgroupLie_comap_solvable {G : Type} [Group G] (φ : A.M.Loops z →* G)
    {S : Subgroup G} [S.Normal] (T : Subgroup G) [IsSolvable T] (hle : T ≤ S) (hi : T.relIndex S ≠ 0) :
    V.subgroupLie z (S.comap φ) = V.subgroupLie z φ.ker := by
  refine le_antisymm ?_ (V.subgroupLie_mono z (fun _ hx => show φ _ ∈ S by rw [hx]; exact S.one_mem))
  let J := T.comap φ
  let p : J →* T := (φ.comp J.subtype).codRestrict T fun a => a.property
  obtain ⟨n,hn⟩ := IsSolvable.solvable (G := T)
  have hh : (derivedSeries J n).map J.subtype ≤ φ.ker := by
    rintro _ ⟨g,hg,rfl⟩
    have hy : p g ∈ derivedSeries T n := map_derivedSeries_le_derivedSeries p n ⟨g,hg,rfl⟩
    rw [hn] at hy
    exact congrArg Subtype.val (show p g = 1 from hy)
  exact (V.subgroupLie_le_derived z (Subgroup.comap_mono hle) (Subgroup.relIndex_comap_ne_zero φ hi) n).trans
    (V.subgroupLie_mono z hh)

end
end ZilberPink.Coordinates.Variation

/-! ## Application to Hodge realization -/

namespace ZilberPink.Coordinates

open ProjectiveModel Function
noncomputable section

variable {A B C : ModelObj} {f : A.X → B.X} {g : B.X → C.X}
    (hf : A.M.RegularInCharts B.M f) (hg : B.M.RegularInCharts C.M g)

theorem ProjectiveModel.RegularInCharts.ker_comp_loops (z : A.X) :
    ((hg.comp hf).loops z).ker = (hg.loops (f z)).ker.comap (hf.loops z) := by
  have h : (hg.comp hf).loops z = (hg.loops (f z)).comp (hf.loops z) :=
    PathCover.loops_comp hg.onPoints hf.onPoints _
  rw [h]
  rfl

theorem Variation.kernelLie_comp_solvable {r : ℕ} (V : Variation A.M r) (z : A.X)
    (T : Subgroup (B.M.Loops (f z))) [IsSolvable T] (ht : T ≤ (hg.loops (f z)).ker)
    (hi : T.relIndex (hg.loops (f z)).ker ≠ 0) :
    V.kernelLie z (hg.comp hf) = V.kernelLie z hf := by
  unfold kernelLie
  rw [hf.ker_comp_loops hg z,V.subgroupLie_comap_solvable z _ T ht hi]

namespace ModelObj.HasHodgeLifts

variable (h : C.HasHodgeLifts)

include h in
theorem of_solvable_kernel (hk : ∀ y, ∃ T : Subgroup (B.M.Loops y),
    IsSolvable T ∧ T ≤ (hg.loops y).ker ∧ T.relIndex (hg.loops y).ker ≠ 0) : B.HasHodgeLifts := by
  intro S p hp r V z D hD
  obtain ⟨T,hT,ht,hi⟩ := hk (p z)
  letI := hT
  have hh : V.FiniteKernelImage (hg.comp hp) z := by
    rw [V.finiteKernelImage_iff_kernelLie,V.kernelLie_comp_solvable hp hg z T ht hi]
    exact (V.finiteKernelImage_iff_kernelLie z hp).mp hD
  obtain ⟨W,hw⟩ := h (hg.comp hp) D hh
  exact ⟨WeightedVariation.pullback hg W,hw⟩

include h in
theorem of_injective (hi : ∀ y, Injective (hg.loops y)) : B.HasHodgeLifts := by
  apply h.of_solvable_kernel hg
  intro y
  have hb : (hg.loops y).ker = ⊥ := by
    refine bot_unique fun t ht => ?_
    exact hi y (ht.trans (map_one _).symm)
  rw [hb]
  exact ⟨⊥,inferInstance,le_rfl,by simp⟩

include h in
theorem of_cover (hc : IsCoveringMap hg.onPoints) : B.HasHodgeLifts :=
  h.of_injective hg fun y => PathCover.loops_injective_cover hc (B.M.point y)

end ModelObj.HasHodgeLifts
end
end ZilberPink.Coordinates

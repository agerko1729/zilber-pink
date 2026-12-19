import ZilberPink.JointDominanceLie

/-!
# Enlarging a kernel by a virtually solvable subgroup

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

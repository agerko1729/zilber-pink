import ZilberPink.RiemannArithmeticRoutes

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

namespace NormalCover

open Path.Homotopic.Quotient

variable {X G : Type} [TopologicalSpace X] [PathConnectedSpace X] [Group G]
  {z : X} (ρ : FundamentalGroup X z →* G) (h : HasBasis X)

theorem surjective_fromPath (hs : Surjective ρ) : Surjective (fromPath ρ h) := by
  rintro ⟨x,u⟩
  obtain ⟨a,ha⟩ := hs u
  let p := ((start z z).symm.trans a.toPath).trans (start z x)
  refine ⟨⟨x,p⟩,congrArg (Energy.Characters.Sheets.Total.mk x) ?_⟩
  change along ρ p = u
  have he : ((start z z).trans p).trans (start z x).symm = a.toPath := by
    unfold p
    rw [← trans_assoc,← trans_assoc,trans_symm,refl_trans,trans_assoc,trans_symm,trans_refl]
  rw [along,he]
  exact ha

theorem connected (hs : Surjective ρ) : PathConnectedSpace (sheets ρ h).Total := by
  have he := isPathConnected_univ.image (continuous_fromPath ρ h)
  rw [image_univ,(surjective_fromPath ρ h hs).range_eq] at he
  exact pathConnectedSpace_iff_univ.mpr he

abbrev projection := (Energy.Characters.Sheets.Total.proj : (sheets ρ h).Total → X)
def origin := fromPath ρ h (point z)

theorem finite_fiber [Finite G] : ((projection ρ h) ⁻¹' {z}).Finite := by
  refine (finite_range (fun a : G => (⟨z,a⟩ : (sheets ρ h).Total))).subset ?_
  rintro ⟨x,a⟩ (rfl : x = z)
  exact ⟨a,rfl⟩

theorem endpoint (a : FundamentalGroup X z) :
    ((sheets ρ h).covering.monodromy a.toPath ⟨origin ρ h,rfl⟩).val =
      ⟨z,(ρ (.fromPath (start z z)))⁻¹ * ρ a * ρ (.fromPath (start z z))⟩ := by
  have he := monodromy_natural (PathCover.isCoveringMap h z) (sheets ρ h).covering
    (continuous_fromPath ρ h) (fun _ => rfl) a.toPath ⟨point z,rfl⟩
  rw [PathCover.monodromy_deck] at he
  change _ = (⟨_,_⟩ : (sheets ρ h).Total)
  refine he.symm.trans ?_
  apply congrArg (Energy.Characters.Sheets.Total.mk z)
  change along ρ (a.toPath.trans (refl z)) = _
  rw [trans_refl,along_loop]

theorem endpoint_eq (a b : FundamentalGroup X z) :
    (sheets ρ h).covering.monodromy a.toPath ⟨origin ρ h,rfl⟩ =
      (sheets ρ h).covering.monodromy b.toPath ⟨origin ρ h,rfl⟩ ↔ ρ a = ρ b := by
  rw [Subtype.ext_iff,endpoint,endpoint]
  exact ⟨fun he => mul_left_cancel (mul_right_cancel (congrArg (fun u : (sheets ρ h).Total => u.label) he)),
    fun he => by rw [he]⟩

end NormalCover

end
end ZilberPink.RiemannCover

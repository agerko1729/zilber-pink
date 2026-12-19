import ZilberPink.ArithmeticFrameMonomials
import ZilberPink.RiemannArithmeticRealize

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover PathCover
namespace Normal

variable {P : Finset ℂ} [PathConnectedSpace (punctured P)] {G : Type} [Group G]
    {z : punctured P} (ρ : FundamentalGroup (punctured P) z →* G) (b : HasBasis (punctured P))

private abbrev Y := (NormalCover.sheets ρ b).Total
private def shift (t : G) (x : Y ρ b) : Y ρ b := ⟨x.proj,x.label * t⟩

private theorem continuous_shift (t : G) : Continuous (shift ρ b t) := by
  refine continuous_def.mpr fun U hU x hx => ?_
  refine (hU (shift ρ b t x) hx).mono fun y hy he => ?_
  change (⟨y,(NormalCover.along ρ _ * x.label) * t⟩ : Y ρ b) ∈ U
  rw [mul_assoc]
  exact hy he

private def base := ρ (.fromPath (NormalCover.start z z))

variable {n : ℕ} {S : Sheets (NormalCover.projection ρ b)} (F : S.CoordinatesOn n)

/-- Normalize the right action so that a loop with label g ends at
the translate of the distinguished lift by the inverse of g. -/
def deck : Deck (Model.of F) G where
  arrow g := ⟨shift ρ b ((base ρ)⁻¹ * g⁻¹ * base ρ),continuous_shift _ _ _,fun _ => rfl⟩
  one x := by
    change (⟨x.proj,x.label * ((base ρ)⁻¹ * (1:G)⁻¹ * base ρ)⟩ : Y ρ b) = x
    simp
    rfl
  mul a d x := by
    apply congrArg (Energy.Characters.Sheets.Total.mk x.proj)
    change x.label * ((base ρ)⁻¹ * (a*d)⁻¹ * base ρ) = (x.label * ((base ρ)⁻¹ * d⁻¹ * base ρ)) * ((base ρ)⁻¹ * a⁻¹ * base ρ)
    group
  free g x he := by
    have ht : x.label * ((base ρ)⁻¹ * g⁻¹ * base ρ) = x.label :=
      congrArg (fun u : Y ρ b => u.label) he
    have hh := congrArg (fun t => base ρ * x.label⁻¹ * t * (base ρ)⁻¹) ht
    group at hh
    simpa using hh
  transitive := by
    rintro ⟨x,u⟩ ⟨y,v⟩ (rfl : x = y)
    refine ⟨base ρ * v⁻¹ * u * (base ρ)⁻¹,congrArg (Energy.Characters.Sheets.Total.mk x) ?_⟩
    change u * ((base ρ)⁻¹ * (base ρ * v⁻¹ * u * (base ρ)⁻¹)⁻¹ * base ρ) = v
    group

theorem endpoint (a : FundamentalGroup (punctured P) z) :
    ((Model.of F).permutes z a ⟨NormalCover.origin ρ b,rfl⟩).val =
      (deck ρ b F).act (ρ a)⁻¹ (NormalCover.origin ρ b) := by
  refine (NormalCover.endpoint ρ b a).trans (congrArg (Energy.Characters.Sheets.Total.mk z) ?_)
  change (base ρ)⁻¹ * ρ a * base ρ = NormalCover.along ρ (.refl z) * ((base ρ)⁻¹ * (ρ a)⁻¹⁻¹ * base ρ)
  rw [NormalCover.along_refl,one_mul,inv_inv]

end Normal
end
end ZilberPink.ArithmeticFrame

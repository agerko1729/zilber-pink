import ZilberPink.GramLeakUniform
import ZilberPink.YHCover

namespace ZilberPink.GramField

open Set Function Filter
open scoped Topology
noncomputable section

open Energy.Hermitian RiemannCover
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
    {G : Type} [Group G] (D : ArithmeticFrame.Deck M G)

/-- The metric convention uses a right deck action. -/
def flat : FlatCover G M.Ω where
  base := PathCover.punctured P
  open_base := PathCover.isOpen_punctured P
  proj := M.π
  cover := M.S.cover
  onto := by
    let x := Classical.arbitrary M.Ω
    obtain ⟨i,_⟩ := M.S.list_surj (rfl : M.π x = M.π x)
    exact fun t => ⟨_,M.S.list_proj t i⟩
  deck g := D.act g⁻¹
  continuous g := (D.arrow _).continuous
  preserves g := (D.arrow _).proj
  transitive x y he := by
    obtain ⟨g,hg⟩ := D.transitive x y he
    exact ⟨g⁻¹,by simpa using hg⟩

theorem flat_cancel (g : G) (x : M.Ω) : (flat D).deck g⁻¹ ((flat D).deck g x) = x := by
  change (D.arrow (g⁻¹)⁻¹).map ((D.arrow g⁻¹).map x) = x
  rw [inv_inv,← D.mul,mul_inv_cancel,D.one]

def rep {r : ℕ} (ρ : G →* Equiv.Perm (Fin r)) : G →* Mat r :=
  Matrix.permMatrixHom.comp ρ

end
end ZilberPink.GramField

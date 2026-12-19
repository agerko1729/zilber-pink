import ZilberPink.AAIPi
import ZilberPink.MRTransport

/-!
# One-sided unipotent monodromy and change of basepoint
-/

namespace ZilberPink.Coordinates.Variation

open Function Set HodgeSum
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s)

/-- An ordinary loop is invisible in the second lattice and has a
nonzero square-zero increment in the first. -/
def HasUnipotentLoop (x : X) : Prop :=
  ∃ g : M.Loops x, W.piMatrices (M.point x) g = 1 ∧ V.piMatrices (M.point x) g ≠ 1 ∧
    (V.piMatrices (M.point x) g - 1)^2 = 0

variable {x y : X}

theorem hasUnipotentLoop_iff_path : V.HasUnipotentLoop W x ↔
    ∃ γ : Path (M.point x) (M.point x), (W.transportChange γ).l = 1 ∧
      (V.transportChange γ).l ≠ 1 ∧ ((V.transportChange γ).l - 1)^2 = 0 := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    subst g
    exact ⟨γ,hg⟩
  rintro ⟨γ,hγ⟩
  exact ⟨FundamentalGroup.fromPath (.mk γ),hγ⟩

private theorem conjugated_loop (γ : Path (M.point x) (M.point y)) (δ : Path (M.point x) (M.point x)) :
    (V.transportChange (γ.symm.trans (δ.trans γ))).l = (V.transportChange γ).act (V.transportChange δ).l := by
  rw [transportChange_trans_mul,transportChange_trans_mul,transportChange_symm]
  rfl

variable {V W}

theorem HasUnipotentLoop.transport (h : V.HasUnipotentLoop W x) (γ : Path (M.point x) (M.point y)) :
    V.HasUnipotentLoop W y := by
  obtain ⟨δ,he,hn,hq⟩ := (V.hasUnipotentLoop_iff_path W).mp h
  apply (V.hasUnipotentLoop_iff_path W).mpr
  refine ⟨γ.symm.trans (δ.trans γ),?_,?_,?_⟩
  · rw [conjugated_loop,he,RationalChange.act_one]
  · rw [conjugated_loop]
    intro hh
    exact hn (by simpa using congrArg (V.transportChange γ).reverse.act hh)
  let e := V.transportChange γ
  have hs (A : Mat r) : e.act (A-1) = e.act A-1 := by simp [RationalChange.act,mul_sub,sub_mul,e.lv]
  rw [conjugated_loop,← hs,pow_two,← e.act_mul,← pow_two,hq]
  simp [RationalChange.act]

theorem HasUnipotentLoop.change_point [IrreducibleSpace X] (h : V.HasUnipotentLoop W x) (z : X) :
    V.HasUnipotentLoop W z := by
  letI := M.pathConnected_points
  exact h.transport (PathConnectedSpace.somePath (M.point x) (M.point z))

end
end ZilberPink.Coordinates.Variation

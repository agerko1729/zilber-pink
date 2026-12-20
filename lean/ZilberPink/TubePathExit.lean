import ZilberPink.TubePathMark

/-!
# Every path in the tube is a section path and a fiber path up to a vertical loop
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open Arcs Path.Homotopic.Quotient AffineLine
variable {A : Type} {χ : (D.X x).G → A} {χ' : (D.X y).G → A}

variable {z : punctured (D.X y).P}

def afterArc (α : D.Across χ χ') (θ : Path (D.X y).w z) :
    Arc (D.mark x) (D.inclusion y z) :=
  (D.key α).trans (Path.Homotopic.Quotient.mk (θ.map (D.inclusion y).continuous))

/-- The last path may be prescribed in advance. Discrepancies
are absorbed by a loop in the vertical kernel at the source. -/
theorem factors (χ : (D.X x).G → A) (θ : Path (D.X y).w z)
    (p : Arc (D.mark x) (D.inclusion y z)) :
    ∃ (χ' : (D.X y).G → A) (α : D.Across χ χ') (g : D.verticalGroup x),
      g.val.toPath.trans (D.afterArc α θ) = p := by
  obtain ⟨γ,rfl⟩ := mk_surjective p
  let β : Path x y := γ.map D.projection.continuous
  obtain ⟨χ',α,hα⟩ := D.exists_across χ β
  let δ : Path (D.mark x) (D.inclusion y z) :=
    (β.map D.mark.continuous).trans (θ.map (D.inclusion y).continuous)
  have hd : Path.Homotopic.Quotient.mk δ = D.afterArc α θ := by
    unfold afterArc key
    rw [hα]
    exact mk_trans _ _
  have hs : Path.Homotopic.Quotient.mk (δ.map D.projection.continuous) = Path.Homotopic.Quotient.mk β := by
    unfold δ
    rw [Path.map_trans,mk_trans]
    exact trans_refl (Path.Homotopic.Quotient.mk β)
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans δ.symm))
  have hg : g ∈ D.verticalGroup x := by
    change Path.Homotopic.Quotient.mk ((γ.trans δ.symm).map D.projection.continuous) = .refl x
    rw [Path.map_trans,← Path.map_symm,mk_trans,mk_symm,hs]
    exact trans_symm (Path.Homotopic.Quotient.mk β)
  refine ⟨χ',α,⟨g,hg⟩,?_⟩
  change (Path.Homotopic.Quotient.mk (γ.trans δ.symm)).trans (D.afterArc α θ) = _
  rw [← hd,mk_trans,mk_symm,trans_assoc,symm_trans,trans_refl]

end Family
end
end ZilberPink.Energy.Characters

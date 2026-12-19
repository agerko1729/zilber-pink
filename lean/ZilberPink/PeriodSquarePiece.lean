import ZilberPink.PeriodSquareProper
import ZilberPink.ZLBase
import ZilberPink.SmoothPiece

/-!
# A smooth dense piece of the graph sees a varying first coordinate
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

open MvPolynomial
namespace Graph

variable (G : Graph)

abbrev Piece := SmoothPiece plane G.variety

variable (P : G.Piece)

def fstParam : Parameter P.B.M := parameter ((L.regular_fst L).comp P.regular)
def sndParam : Parameter P.B.M := parameter ((L.regular_snd L).comp P.regular)

theorem piece_lands (x : P.B.X) : P.val x ∈ G.hull :=
  (P.range_val ▸ mem_range_self x : P.val x ∈ P.U ∩ (G.variety : Set Plane)).2

theorem visits {Q : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, Q t) :
    ∃ t, Q t ∧ ∃ x : P.B.X, P.val x = G.pt t := by
  by_contra! hn
  have hh : ∀ᶠ t in 𝓝 0, G.pt t ∈ P.Uᶜ := by
    filter_upwards [G.lands,h] with t ht hq hu
    obtain ⟨z,hz⟩ := P.range_val.symm ▸ (show G.pt t ∈ P.U ∩ (G.variety : Set Plane) from ⟨hu,ht⟩)
    exact hn t hq z hz
  obtain ⟨z,hu,hz⟩ := P.nonempty
  exact (G.subset_closed P.isOpen.isClosed_compl hh hz) hu

theorem varies (x : P.B.X) :
    ¬ P.B.M.Near x (fun u => (G.fstParam P).f u = (G.fstParam P).f x) := by
  let a := (G.fstParam P).f x
  let S := zeros (X 0 - C a)
  have hs (u : Plane) : u ∈ S ↔ coord u.fst = a := by simp [S,zeros,coords,sub_eq_zero]
  have hc : IsClosed S := closed_zeros _
  intro h
  have hp : (whole P.B.X : Set P.B.X) ⊆ P.val ⁻¹' S :=
    P.B.M.subset_closed_of_near (hc.preimage P.embedding.continuous) (mem_univ x)
      (h.mono (fun u hu _ => (hs _).mpr hu))
  have ht : range P.val ⊆ S := by rintro _ ⟨u,rfl⟩; exact hp (mem_univ u)
  have hv : (G.variety : Set Plane) ⊆ S := P.closure_range ▸ closure_minimal ht hc
  have he : (fun t => G.x+t) =ᶠ[𝓝 0] (fun _ => a) := by
    filter_upwards [G.near_pt,G.lands] with t ht hm
    exact ht.1.symm.trans ((hs _).mp (hv hm))
  have hd := he.deriv_eq
  simp at hd

end Graph

end PeriodSquare
end
end ZilberPink.Legendre

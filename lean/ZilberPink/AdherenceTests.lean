import ZilberPink.AdherenceWindow

/-!
# An analytic test projects to an analytic test on the fixed window
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open Weierstrass
namespace VerticalChart
variable {d : ℕ} {S U : Set (Vec d × ℂ)} {I : Type}

variable {a : Patch S I} (b : Window a U)

theorem Window.project (hs : ∀ u ∈ U, ZerosAt S u) {T : Set (Vec d × ℂ)}
    (hT : ∀ u ∈ U, ZerosAt T u) (x : Vec d) (hx : x ∈ b.W) :
    ZerosAt {y | ∃ z ∈ a.roots y, (y,z) ∈ T} x := by
  let D := {u : Vec d × ℂ | u.2 ∈ a.roots u.1 ∧ u ∈ T}
  have hb : BoundedNear D x :=
    ⟨b.K,b.compact,(b.opened.eventually_mem hx).mono fun y hy z hz => b.small y hy z hz.1⟩
  have hd (w : ℂ) : ZerosAt D (x,w) := by
    by_cases hw : w ∈ b.K
    · have hU : (x,w) ∈ U := b.lands ⟨hx,interior_subset (b.inside hw)⟩
      apply ((hs _ hU).inter (hT _ hU)).congr
      filter_upwards [prod_mem_nhds (b.opened.mem_nhds hx)
        (mem_interior_iff_mem_nhds.mp (b.inside hw))] with y hy
      exact ⟨fun h => ⟨(b.roots _ hy.1 _).mpr ⟨h.1,hy.2⟩,h.2⟩,
        fun h => ⟨((b.roots _ hy.1 _).mp h.1).1,h.2⟩⟩
    apply ZerosAt.empty.congr
    filter_upwards [prod_mem_nhds (b.opened.mem_nhds hx)
      (b.compact.isClosed.isOpen_compl.mem_nhds hw)] with y hy
    exact ⟨False.elim,fun h => hy.2 (b.small _ hy.1 _ h.1)⟩
  have hv (w : ℂ) : Vertical D x w := by
    apply vertical_of_equations (hd w)
    intro h
    have h' : (↑((a.roots x).image (fun u => u-w)) : Set ℂ) ∈ 𝓝 0 := by
      filter_upwards [h] with z hz
      exact Finset.mem_image.mpr ⟨w+z,(not_not.mp hz).1,by ring⟩
    exact infinite_of_mem_nhds (0 : ℂ) h' (Finset.finite_toSet _)
  exact image_zeros hb hv hd

end VerticalChart
end
end ZilberPink.ComplexGerms

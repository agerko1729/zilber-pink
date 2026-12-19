import ZilberPink.AdherenceRegular
import ZilberPink.AdherencePiece
import ZilberPink.AdherenceSlice
import ZilberPink.AdherenceFrame

/-!
# Propagation from algebraic and separated parameters on an analytic locus
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

open Separation

variable {d : ℕ} (S U : Set (Vec d))

/-- The countable cover can use compact subsets of leaf images. The
arithmetic restart is needed only where one piece contains the locus germ. -/
structure RestartCover where
  I : Type
  count : Countable I
  C : I → Set (Vec d)
  closed : ∀ i, IsClosed (C i)
  covers : ∀ y ∈ S ∩ U, ∃ i, y ∈ C i
  restart : ∀ i y, y ∈ S ∩ U → (∃ k, RegularAt S y k) →
    (∀ j, IsAlgebraic ℚ (y j)) → (∀ᶠ z in 𝓝 y, z ∈ S → z ∈ C i) → Nonempty (ArithmeticLeaf S y)

variable {S U} {T : Set (Vec d)} {x : Vec d}

/-- Only the coordinate slices are needed. Singularities of their ambient
algebraic fibers do not enter the argument. -/
theorem ZerosAt.frequently_separated (ha : ZerosAt S x) (hx : x ∈ S) (hu : U ∈ 𝓝 x)
    (hT : GenericOverAlgebraics T x) (hs : S ∩ U ⊆ T) (P : RestartCover S U)
    (hi : ∀ y ∈ S ∩ U, IsolatedBySlice S y → ∀ j, IsAlgebraic ℚ (y j)) :
    ∃ᶠ y in 𝓝 x, y ∈ S ∩ U ∧ SeparatedOn T y := by
  letI := P.count
  intro hn
  obtain ⟨W,hw,ho,hwx⟩ := mem_nhds_iff.mp (inter_mem hu hn)
  have hw' : S ∩ W ⊆ S ∩ U := fun _ h => ⟨h.1,(hw h.2).1⟩
  obtain ⟨L⟩ := ha.exists_attachedChart hx (ho.mem_nhds hwx)
  obtain ⟨R,i,hR⟩ := L.exists_piece P.C P.closed (L.lands.mono fun _ h => P.covers _ (hw' h.1))
  have hc := R.analytic.continuousAt.eventually hR.eventually_nhds
  obtain ⟨t,hI,⟨Q,hQ⟩,he⟩ := (R.frequently_slice.and_eventually (R.nearby.and hc)).exists
  rw [← hQ] at hI he
  have hy := hw' Q.lands.self_of_nhds.1
  obtain ⟨A⟩ := P.restart i _ hy ⟨Q.k,Q.regular⟩ (hi _ hy hI) he
  obtain ⟨y,hys,hy'⟩ := Q.separated_leaf hT (hw'.trans hs) ho A
  exact (hw hys.2).2 ⟨hw' hys,hy'⟩
end
end ZilberPink.ComplexGerms

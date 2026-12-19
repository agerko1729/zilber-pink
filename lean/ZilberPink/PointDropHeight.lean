import ZilberPink.SmoothIntrinsicHeight
import ZilberPink.PointDenseDrops

/-!
# Point drops of bounded intrinsic height lie in a proper closed set
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

/-- The height belongs to the singleton, with no assumption of
specialness or optimality. -/
def pointsBelow (H : ℕ) : Set A.X :=
  {x | V.pointOrbitRank x < V.data.e (whole A.X) ∧ V.intrinsicHeight (point x) ≤ H}

theorem pointsBelow_mono : Monotone V.pointsBelow :=
  fun _ _ h _ hx => ⟨hx.1,hx.2.trans h⟩

theorem closure_pointsBelow_ne_univ (H : ℕ) : closure (V.pointsBelow H) ≠ univ := by
  let U := {Z ∈ V.data.special | V.intrinsicHeight Z ≤ H ∧ V.data.a Z < V.data.e (whole A.X)}
  have hf : U.Finite := (V.finite_special_height A.smooth H).subset (fun _ h => ⟨h.1,h.2.1⟩)
  let D := ⋃ Z ∈ U, (Z : Set A.X)
  have hd : IsClosed D := hf.isClosed_biUnion fun Z _ => Z.isClosed
  have hle : V.pointsBelow H ⊆ D := by
    rintro x ⟨hx,hH⟩
    obtain ⟨Z,hZ,hzx,hg⟩ := V.exists_special_above A.smooth.1 (point x)
    have ha := V.domain_eq_smooth A.smooth hzx hg.symm
    have he := V.intrinsicHeight_eq_of_group A.smooth hzx hg.symm
    rw [V.domain_point] at ha
    exact mem_iUnion₂.mpr ⟨Z,⟨hZ,he.ge.trans hH,ha.ge.trans_lt hx⟩,hzx rfl⟩
  obtain ⟨z,_,hz⟩ := (V.domain_isGreatest (whole A.X)).1
  intro h
  obtain ⟨Z,hZ,hz'⟩ := mem_iUnion₂.mp (closure_minimal hle hd (h.ge (mem_univ z)))
  have hh : V.pointOrbitRank z ≤ V.data.a Z := (V.domain_isGreatest Z).2 ⟨z,hz',rfl⟩
  have ha := hZ.2.2
  rw [source_defect_sdim] at ha
  have hn : 0 ≤ sdim (whole A.X) := Int.natCast_nonneg _
  omega

/-- A counterexample on this base gives points of arbitrarily large
height even after removing any prescribed proper closed subset. -/
theorem large_point_of_dense (h : ¬ V.OpenPointBound) (H : ℕ)
    {O : Set A.X} (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ x ∈ O, V.pointOrbitRank x < V.data.e (whole A.X) ∧ H < V.intrinsicHeight (point x) := by
  let U := (closure (V.pointsBelow H))ᶜ
  have hu : IsOpen U := isClosed_closure.isOpen_compl
  have hne : U.Nonempty := nonempty_compl.mpr (V.closure_pointsBelow_ne_univ H)
  obtain ⟨x,⟨hx,hU⟩,hk⟩ := V.densePointDrop_one_iff.mpr h (O ∩ U) (ho.inter hu)
    (nonempty_preirreducible_inter ho hu hn hne)
  have hh : V.pointOrbitRank x < V.data.e (whole A.X) := by omega
  exact ⟨x,hx,hh,lt_of_not_ge fun hH => hU (subset_closure ⟨hh,hH⟩)⟩

end Variation
end
end ZilberPink.Coordinates

import ZilberPink.YPTopology

/-!
# Comparing path classes at a common endpoint
-/

namespace ZilberPink.PathCover

open Function Set Filter
open scoped Topology
noncomputable section

open Path.Homotopic.Quotient

namespace Arcs

variable {X : Type*} [TopologicalSpace X] {x y z : X}

abbrev Arc (x y : X) := Path.Homotopic.Quotient x y

theorem cancel_right {u v : Arc x y} (k : Arc y z) (h : u.trans k = v.trans k) : u = v := by
  simpa only [trans_assoc,trans_symm,trans_refl] using congrArg (fun p => p.trans k.symm) h

def before (u : Arc x y) (g : FundamentalGroup X y) : FundamentalGroup X x :=
  .fromPath ((u.trans g.toPath).trans u.symm)

theorem before_eq (u : Arc x y) (g : FundamentalGroup X y) :
    (before u g).toPath.trans u = u.trans g.toPath := by
  change ((u.trans _).trans u.symm).trans u = _
  rw [trans_assoc,symm_trans,trans_refl]

theorem before_of_symm {u : Arc x y} {g : FundamentalGroup X y} {h : FundamentalGroup X x}
    (he : g.toPath.trans u.symm = u.symm.trans h.toPath) : before u g = h := by
  change (u.trans _).trans u.symm = h.toPath
  rw [trans_assoc,he,← trans_assoc,trans_symm,refl_trans]

theorem intertwine {u v : Arc x y} {h : FundamentalGroup X x} (he : h.toPath.trans v = u)
    (g : FundamentalGroup X y) : h * before u g = before v g * h := by
  change (before u g).toPath.trans h.toPath = h.toPath.trans (before v g).toPath
  apply cancel_right v
  simp only [trans_assoc,he,before_eq]
  rw [← trans_assoc,he]

end Arcs
end
end ZilberPink.PathCover

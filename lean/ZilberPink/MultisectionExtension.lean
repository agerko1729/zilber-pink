import ZilberPink.ExtensionGeometryVariation
import ZilberPink.AAGPuncturedCurve
import ZilberPink.AAIPi
import ZilberPink.SmoothPiece

/-!
# Extending a variation whose monodromy factors through the ambient base

The based loop criterion implies trivial monodromy in small
punctured neighborhoods, even at singular points of the boundary.
-/

namespace ZilberPink.Coordinates

open Set Function Path.Homotopic.Quotient

variable {A B : ModelObj} {r : ℕ}

theorem Variation.kernel_change_point {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (V : Variation A.M r) (z : A.X) (h : ∀ g, hf.loops z g = 1 → V.piMatrices (A.M.point z) g = 1)
    (y : A.X) (g : A.M.Loops y) (hg : hf.loops y g = 1) : V.piMatrices (A.M.point y) g = 1 := by
  letI := A.M.pathConnected_points
  let δ := PathConnectedSpace.somePath (A.M.point y) (A.M.point z)
  have ht := PathCover.map_change_point hf.onPoints δ g
  change hf.loops z _ = _ at ht
  change FundamentalGroup.map hf.onPoints _ g = 1 at hg
  rw [hg,map_one] at ht
  have hu := h _ ht
  obtain ⟨γ,hγ⟩ := mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  change (V.transportChange (δ.symm.trans (γ.trans δ))).l = 1 at hu
  have he : V.transportChange (δ.symm.trans (γ.trans δ)) = 1 := RationalChange.eq_of_left_eq hu
  rw [V.transportChange_trans_mul,V.transportChange_symm,V.transportChange_trans_mul] at he
  have ha : V.transportChange γ = 1 := by
    apply mul_left_cancel (a := V.transportChange δ)
    simpa only [mul_one] using mul_inv_eq_one.mp he
  exact congrArg RationalChange.l ha

namespace ModelObj

variable (B) {U : Set B.X} (ho : IsOpen U)

include ho in
theorem irreducible_openPart (hn : U.Nonempty) : IrreducibleSpace U := by
  apply Subtype.irreducibleSpace
  have h := SmoothPiece.irreducible_open (Y := whole B.X) ho (show (U ∩ univ).Nonempty by simpa using hn)
  change IsIrreducible (U ∩ univ) at h
  simpa using h

abbrev openPart [IrreducibleSpace U] : ModelObj :=
  ⟨U,B.n,B.M.restrictOpen ho,B.M.smooth_restrictOpen ho B.smooth⟩

end ModelObj

variable {U : Set B.X} {ho : IsOpen U} [IrreducibleSpace U]

theorem Variation.trivialLocalMonodromy_of_kernel (V : Variation (B.M.restrictOpen ho) r) (z : U)
    (h : ∀ g, (B.M.sameCoordinates_restrictOpen ho).regular.loops z g = 1 →
      V.piMatrices ((B.M.restrictOpen ho).point z) g = 1) : V.TrivialLocalMonodromy := by
  let f := (B.M.sameCoordinates_restrictOpen ho).regular
  intro x _
  obtain ⟨D,_,hd,hx,hD⟩ := TraceBound.base_hasBasis B.smooth univ isOpen_univ (B.M.point x) (mem_univ _)
  refine ⟨B.M.point ⁻¹' D,(B.M.eventually_point_iff x _).mp (hd.mem_nhds hx),fun y γ hγ => ?_⟩
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have hg : f.loops y g = 1 := by
    change Path.Homotopic.Quotient.mk (γ.map f.onPoints.continuous) = Path.Homotopic.Quotient.mk (Path.refl (B.M.point y.val))
    have hy : B.M.point y.val ∈ D := by simpa using hγ 0
    exact PathCover.eq_of_range hD _ _ (range_subset_iff.mpr hγ) (range_subset_iff.mpr fun _ => hy)
  exact RationalChange.eq_of_left_eq (Variation.kernel_change_point (A := B.openPart ho) (B := B) f V z h y g hg)

end ZilberPink.Coordinates

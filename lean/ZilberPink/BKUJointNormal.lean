import ZilberPink.BKUJointCentralizer
import ZilberPink.MKAdjoint

/-!
# The additional orbit gain of a summand under a normal pullback
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

open HodgeSum
variable {A B : ModelObj} {r s : ℕ} (V : Variation B.M r) (W : Variation B.M s)
    (hw : V.weight = W.weight) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (x : A.X)

theorem period_le_monodromyOrbitRank (z : B.X) : V.data.p (whole B.X) ≤ V.monodromyOrbitRank z := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  exact (D.period_le_moving _).trans_eq (D.orbitRank_at z).symm

/-- The orbit contribution of the smaller monodromy Lie algebra
is unchanged when computing the rank on the larger space. -/
theorem domain_normal_pullback
    (hn : V.genericGroup (f x) ⊆ normalizer (lieSpace ((V.pullback hf).rational_algebraicMonodromy x))) :
    V.data.a (whole B.X) = (V.pullback hf).monodromyOrbitRank x +
      Filtered.rank (parabolicSpace V.label (V.H (f x) (f x)))
        (lieSpace (V.rational_genericGroup B.smooth (f x)) ⊓ (V.pullback hf).monodromyCentralizer x) := by
  let P := V.pullback hf
  let G := lieSpace (V.rational_genericGroup B.smooth (f x))
  let N := lieSpace (P.rational_algebraicMonodromy x)
  let F := parabolicSpace V.label (V.H (f x) (f x))
  have h : N ≤ G := (V.lie_monodromy_pullback_le hf x).trans (V.lie_algebraicMonodromy_le B.smooth _)
  have he : G = N ⊔ (G ⊓ P.monodromyCentralizer x) := by
    refine le_antisymm (fun T ht => P.mem_monodromy_sup_centralizer A.smooth x h ht ?_) (sup_le h inf_le_left)
    exact lie_normalizer_iff.mp (lieSpace_mono (V.rational_genericGroup B.smooth _)
      (rational_normalizer (GradingLie.rational_lie (P.rational_algebraicMonodromy x))) hn ht)
  exact (V.domain_eq_generic_rank _).trans ((congrArg (Filtered.rank F) he).trans
    (P.rank_monodromy_sup_centralizer x G))

local notation "U" => V.directSum W hw

/-- No independence is required between the two variations.
The normality hypothesis concerns the joint system. -/
theorem directSum_normal_gain
    (hn : (U).genericGroup (f x) ⊆ normalizer (lieSpace (((U).pullback hf).rational_algebraicMonodromy x))) :
    (U).data.a (whole B.X) - ((U).pullback hf).data.a (whole A.X) ≤
      V.data.a (whole B.X) - (V.pullback hf).data.a (whole A.X) +
        (W.data.a (whole B.X) - (W.pullback hf).monodromyOrbitRank x) := by
  let P := (U).pullback hf
  let G := lieSpace ((U).rational_genericGroup B.smooth (f x))
  let H := lieSpace (P.rational_genericGroup A.smooth x)
  let F := parabolicSpace P.label (P.H x x)
  let C := P.monodromyCentralizer x
  have h₁ : (U).data.a (whole B.X) = P.monodromyOrbitRank x + Filtered.rank F (G ⊓ C) :=
    (U).domain_normal_pullback hf x hn
  have h₂ : P.data.a (whole A.X) = P.monodromyOrbitRank x + Filtered.rank F (H ⊓ C) :=
    P.domain_eq_monodromy_add_centralizer x
  have h₃ : (V.pullback hf).data.a (whole A.X) - (V.pullback hf).monodromyOrbitRank x ≤
      Filtered.rank F (H ⊓ C) := JointCentralizer.lower (V.pullback hf) (W.pullback hf) hw x
  have h₄ : Filtered.rank F (G ⊓ C) ≤
      V.data.a (whole B.X) - (V.pullback hf).monodromyOrbitRank x +
        (W.data.a (whole B.X) - (W.pullback hf).monodromyOrbitRank x) := by
    obtain ⟨hl,hr⟩ := V.generic_projections W (f x) hw
    rw [V.domain_eq_generic_rank (f x),W.domain_eq_generic_rank (f x),←hl,←hr]
    exact JointCentralizer.upper (V.pullback hf) (W.pullback hf) hw x
      (JointCentralizer.generic_blocks V W hw (f x))
      (((U).lie_monodromy_pullback_le hf x).trans ((U).lie_algebraicMonodromy_le B.smooth _))
  change (U).data.a (whole B.X) - P.data.a (whole A.X) ≤ _
  omega

end
end ZilberPink.Coordinates.Variation

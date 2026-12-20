import ZilberPink.GaloisFunctionCharacter
import ZilberPink.SpectrumPullIndex
import ZilberPink.ACGEmbedding
import ZilberPink.AAGCurveBasepoint

/-! The ordinary and completed loop maps of a rational substitution compute the character of its pullback. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Fuchsian Trace
namespace PlaneFunction

variable {P Q : Finset ℂ} (F : PlaneFunction P Q) (x : punctured P)

def substitution : LineSubstitution P Q := ⟨F.a,F.b,F.nonzero,F.avoids⟩

theorem loops_plane (g : (model P).Loops (mark x)) :
    F.loops x (planeLoops (mark x) g) =
      planeLoops (F.substitution.onModel (mark x)) (F.substitution.regular.loops (mark x) g) := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  rfl

theorem pull_character {r : ℕ} (V : Variation (model Q) r) :
    character (V.pullback F.substitution.regular) x = character V (F.map x) ∘ F.completed x := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  apply funext
  refine completed_ext (continuous_character _ x)
    ((continuous_character V _).comp (completedMap_continuous (F.loops x))) ?_
  intro a
  apply f.injective
  simp only [comp_apply,completed,completedMap_eta,character_eta]
  obtain ⟨b,rfl⟩ := (planeLoops_bijective (mark x)).2 a
  rw [loops_plane]
  change ((V.pullback F.substitution.regular).loopMatrices (classicalLine P)
    (planePoint (mark x)) (planeLoops (mark x) b)).trace =
    (V.loopMatrices (classicalLine Q) (planePoint (F.substitution.onModel (mark x)))
      (planeLoops _ (F.substitution.regular.loops (mark x) b))).trace
  rw [planeLoops_matrix,planeLoops_matrix,V.piMatrices_pullback]
  rfl

theorem powers_lift (hd : DenseRange F.substitution.onModel) :
    ∃ k : ℕ, 0 < k ∧ ∀ a : Completed (F.map x), ∃ b, F.completed x b = a^k := by
  let h := F.substitution.regular
  let H := (h.loops (mark x)).range
  have hi : H.FiniteIndex := h.finiteIndex_of_denseRange
    (A:=ThreePointOptima.base P) (B:=ThreePointOptima.base Q) hd ((model P).point (mark x))
  let k := H.index.factorial
  refine ⟨k,Nat.factorial_pos _,fun a => ?_⟩
  have hc : IsClosed (range (F.completed x)) := (isCompact_range (completedMap_continuous (F.loops x))).isClosed
  change a ∈ (fun t => t^k) ⁻¹' range (F.completed x)
  refine closure_minimal ?_ (hc.preimage (continuous_id.pow k)) (dense_eta _ a)
  rintro _ ⟨w,rfl⟩
  obtain ⟨v,rfl⟩ := (planeLoops_bijective (F.substitution.onModel (mark x))).2 w
  have hp : v^k ∈ H :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd hi.index_ne_zero _ (fun _ hj hk => Nat.dvd_factorial hj hk)
  obtain ⟨u,hu⟩ := hp
  refine ⟨eta _ (planeLoops (mark x) u),?_⟩
  change completedMap (F.loops x) (eta _ _) = eta _ _ ^ k
  rw [completedMap_eta,loops_plane,hu,map_pow]
  exact map_pow (eta (Loops (F.map x))) _ k

end PlaneFunction

end
end ZilberPink.RiemannCover

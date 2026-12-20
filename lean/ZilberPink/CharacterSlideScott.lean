import ZilberPink.CharacterSlideGroup
import ZilberPink.CharacterSlideReorders
import ZilberPink.ScottLogCriterion

/-! Scott's inequality bounds the characters obtained from all labeled slides of a punctured plane. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

open Arithmetic Trace ClosedFamily RiemannCover.Inertia GroupRigidity Equations.Filtered

variable {P : Finset ℂ} (V : Variation (model P) r) {x : punctured P} {n : ℕ} (b : MeridianCircuit x n)
  (hr : ∑ j, lieCodim V (of x.val x.property) (V.loopMatrices (classicalLine P) x (b.loop j)) ≤
    2 * V.monodromyDimension (of x.val x.property))

include b hr in
theorem finite_of_lieCodim : (orbit V x).Finite := by
  let z := of x.val x.property
  let e := MulEquiv.ofBijective (planeLoops z) (planeLoops_bijective z)
  let β := (MulAut.congr e.symm).toMonoidHom.comp (slides x).subtype
  let c : MeridianCircuit (planePoint z) n := b
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) z
  have he (j) : e (circuitLoop c j) = b.loop j := e.apply_symm_apply _
  have ht (j) : V.piMatrices ((model P).point z) (circuitLoop c j) = V.loopMatrices (classicalLine P) x (b.loop j) := by
    rw [←planeLoops_matrix]
    exact congrArg (V.loopMatrices (classicalLine P) x) (he j)
  have hd : ∑ j, lieCodim V z (V.piMatrices ((model P).point z) (circuitLoop c j)) ≤ 2 * V.monodromyDimension z := by
    simpa only [ht] using hr
  have hl (j : Fin n) : ∃ k : ℕ, 0 < k ∧ (D.moving.variation.dyadicPi z (eta _ (circuitLoop c j)) ^ k - 1)^D.s = 0 :=
    dyadic_meridian_power _ (circuitLoop_meridian c j)
  have hβ (a : slides x) (u) : e (β a u) = a.val (e u) := e.apply_symm_apply _
  have hb (a : slides x) : Reorders (β a) (circuitLoop c) := by
    obtain ⟨f,hf,_,ha⟩ := a.property
    obtain ⟨p,hp⟩ := hf.reorders b
    refine ⟨p,fun j => ?_⟩
    obtain ⟨g,hg⟩ := hp j
    refine ⟨e.symm g,e.injective ?_⟩
    rw [hβ,←ha,map_mul,map_mul,map_inv,e.apply_symm_apply,he,he]
    exact hg
  have hh := finite_of_reorders D (modelCircuit c) hd hl β hb
  have hu (a) : ((V.integerPiMatrices z a).trace : ℂ) = (V.loopMatrices (classicalLine P) x (e a)).trace := by
    change (Int.castRingHom ℂ) (V.integerPiMatrices z a).trace =
      (V.loopMatrices (classicalLine P) (planePoint z) (planeLoops z a)).trace
    rw [planeLoops_matrix,AddMonoidHom.map_trace,V.integerPiMatrices_cast]
  refine (hh.image (fun t g => (t (e.symm g) : ℂ))).subset ?_
  rintro χ ⟨f,hf,hfix,hχ⟩
  let a : slides x := ⟨f.loops,f,hf,hfix,rfl⟩
  refine ⟨_,mem_range_self a,funext fun g => ?_⟩
  change ((V.integerPiMatrices z (β a (e.symm g))).trace : ℂ) = χ g
  rw [hu,hβ,e.apply_symm_apply,hχ]

include b hr in
theorem finite_characters_of_lieCodim {A : ℂ → Mat r} {d : Fin r → ℤ} (C : Realization V A)
    (hn : NormalSplit P A d) : (AdjointMotion.characters C hn x).Finite :=
  (finite_characters_iff C hn x).mpr
    ⟨(countableTraces_iff_one C hn).mpr (ScottLog.criterion C hn b hr).countable,finite_of_lieCodim V b hr⟩

end
end ZilberPink.CharacterSlide

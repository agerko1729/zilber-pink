import ZilberPink.GaloisFunctionInclusion
import ZilberPink.GaloisFunctionCompare
import ZilberPink.GaloisFunctionCharacter
import ZilberPink.ACGEmbedding

/-! An ordinary comparison through a finite covering gives finite arithmetic orbit of the dyadic character. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine ScottMotion.Restriction Trace

namespace PlaneFunction

variable {P Q R D E : Finset ℂ} {F : PlaneFunction D R} {G : PlaneFunction E R}
  {x : punctured D} {y : punctured E} {z : punctured R}
  {r s : ℕ} (V : Variation (model P) r) (W : Variation (model Q) s)

theorem stable_diagram (hP : P ⊆ D) (hQ : Q ⊆ E)
    (hd : ∀ a ∈ D, IsAlgebraic ℚ a) (he : ∀ a ∈ E, IsAlgebraic ℚ a) (hr : ∀ a ∈ R, IsAlgebraic ℚ a)
    (hx : IsAlgebraic ℚ x.val) (hy : IsAlgebraic ℚ y.val) (hz : IsAlgebraic ℚ z.val)
    (hf : F.map x = z) (hg : G.map y = z) (hF : F.Algebraic) (hG : G.Algebraic)
    (hc : IsCoveringMap G.map) (hu : (G.map ⁻¹' {z}).Finite)
    (hw : Stable (character W (inc hQ y))) {k : ℕ} (hk : 0 < k)
    (hm : ∀ a b, F.loopsTo hf a = G.loopsTo hg b →
      (V.loopMatrices (classicalLine P) (inc hP x) (incLoops hP x (a^k))).trace =
      (W.loopMatrices (classicalLine Q) (inc hQ y) (incLoops hQ y (b^k))).trace) :
    Stable (character V (inc hP x)) := by
  let χ := fun a => character V (inc hP x) (completedMap (incLoops hP x) (a^k))
  let ψ := fun b => character W (inc hQ y) (completedMap (incLoops hQ y) (b^k))
  have hχ : Continuous χ := ((continuous_character V _).comp (completedMap_continuous _)).comp (continuous_id.pow k)
  have hψ : Continuous ψ := ((continuous_character W _).comp (completedMap_continuous _)).comp (continuous_id.pow k)
  have hs : Stable ψ := ((stable_inc hQ y he hy _).mpr hw).power k
  obtain ⟨ι⟩ := padic_complex_embedding 2
  have hh (a b) (h : F.loopsTo hf a = G.loopsTo hg b) : χ (eta _ a) = ψ (eta _ b) := by
    apply ι.injective
    simp only [χ,ψ,←map_pow,completedMap_eta,character_eta]
    exact hm a b h
  obtain ⟨m,hm,h⟩ := stable_power hf hg hc hu hF hG he hy hr hz hχ hψ hs hh
  apply stable_of_power V (inc hP x) (fun _ ht => hd _ (hP ht)) hx (Nat.mul_pos hm hk)
  apply (stable_inc hP x hd hx _).mp
  have hc : (fun a => character V (inc hP x) (a^(m*k))) ∘ completedMap (incLoops hP x) = fun a => χ (a^m) := by
    funext a
    simp only [χ,comp_apply,pow_mul,map_pow]
  rw [hc]
  exact h

end PlaneFunction

end
end ZilberPink.RiemannCover

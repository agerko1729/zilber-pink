import ZilberPink.PermutedSpinGraph
import ZilberPink.PermutedSpinBridge
import ZilberPink.SpinRotateScalar
import ZilberPink.SpinPinNeutral

/-!
# Arithmetic correction for one ternary summand

Only the projected discrepancy is compared. A partial Hodge map
acts by zero on the other summands.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation Infinitesimal
variable {r : ℕ} {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}
variable {δ : ArithmeticDerivation} {B F : ℂ → Mat r} {x : ℂ} {L : Block r} {v : ℂ → Vec 3}

def AtSite (W : Variation (model P) r) (i : Space P) (F : ℂ → Mat r) (t : ℂ) : Prop :=
  t ∉ P ∧ line P t ∈ W.patch i ∧ ∀ p, step W.label (F t)⁻¹ p = step W.label (W.H i (line P t)) p

theorem Block.Live.exists_neutral (h : L.Live W i v x) (hw : W.weight = 0)
    (hF : ∀ᶠ t in 𝓝 x, AtSite W i F t ∧ Sample δ F B t) :
    ∃ E : Mat 3, Neutral L.Q v (fun t => L.proj.l (discrepancy δ F B t) - E) x := by
  obtain ⟨a,H,hm,h⟩ := h
  let D := L.proj.l ∘ discrepancy δ F B
  have hg := Block.good_near (W:=W) hm h (hF.mono fun _ hu => ⟨hu.1.1,hu.1.2.1⟩)
  obtain ⟨U,hU,S,hS,ho,hc,hh⟩ := hm.disk (hg.and hF)
  apply SpinSquare.exists_neutral (D:=D) hm.polarized hm.shape hm.analytic hm.nonzero hm.highest hm.moving hm.null
  refine ⟨U,hU,S,hS,fun R hR hr t ht s hs u hu w hw' hts huw => ?_⟩
  obtain ⟨f,hf,h⟩ := hh R hR hr
  rw [←(h t ht).2.2.2 s hs hts,←(h u hu).2.2.2 w hw' huw]
  let M := deltaAction (discrepancy δ F B) (L.extend R.l) t (f t) -
    deltaAction (discrepancy δ F B) (L.extend R.l) u (f u)
  have heq : L.proj.l M = deltaAction D R.l t (f t) - deltaAction D R.l u (f u) := by
    simp only [M,map_sub,L.l_deltaAction,D]
  have h' (y : ℂ) (hy : y ∈ U) : Sample δ F B y ∧ Sample δ F B (f y) :=
    ⟨(h y hy).1.2.2,(h y hy).2.1.2.2⟩
  obtain ⟨p,hp,hn⟩ := equation_of_match hw hR (hf t ht) ((ho.eventually_mem ht).mono fun y hy =>
    ⟨(h y hy).1.1,(h y hy).2.1.1,(h y hy).2.2.1⟩)
  have hstep (y : ℂ) (hy : y ∈ U) (T : Mat r) :
      FilteredLine.upper W.label (bridge F T y (f y)) ↔
        ∀ q, MapsTo T.mulVec (step W.label (W.H i (line P y)) q) (step W.label (W.H i (line P (f y))) q) := by
    rw [bridge_filtered _ (h' y hy).2.det]
    simp only [(h y hy).1.2.1.2.2,(h y hy).2.1.2.1.2.2]
  have hM (y : ℂ) (hy : y ∈ U) : rayMatch v (L.proj.l M) y (f y) := by
    apply (h y hy).1.1.restricts (h y hy).2.1.1
    apply (hstep y hy M).mp _ 1
    intro j k hj
    apply comparison_agrees ho hc ht hu hf h' hp hn (L.extend R.l) (L.rational_extend R) _ y hy
    intro z hz
    obtain ⟨⟨h₁,_⟩,⟨h₂,_⟩,h₃,_⟩ := h z hz
    apply (hstep z hz _).mpr _ j k hj
    exact (h₁.match_tori h₂ hR h₃).maps_step (W.polarized _ _ h₁.2.1).basis (W.polarized _ _ h₂.2.1).basis
  have hv : ∀ᶠ y in 𝓝 x, rayMatch v (R.v * L.proj.l M) y y := by
    filter_upwards [hU] with y hy
    exact ((h y hy).2.2.1.reverse (h y hy).1.1.2.2.2.nonzero).mul (hM y hy)
  obtain ⟨c,he⟩ := scalar_of_ray hm.polarized hm.shape hm.analytic hm.nonzero hm.highest hm.moving hm.null hv
  refine ⟨c,?_⟩
  have hd := congrArg (fun T => R.l * T) he
  simpa only [←mul_assoc,R.lv,one_mul,mul_smul_comm,mul_one,heq] using hd

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

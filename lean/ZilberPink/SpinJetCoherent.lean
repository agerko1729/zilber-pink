import ZilberPink.SpinJetDisk
import ZilberPink.SpinJetConstant
import ZilberPink.SpinRotateScalar
import ZilberPink.SpinInnerGraph

/-!
# A projectively constant arithmetic variation of each local isometry
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {P : Finset ℂ} {V : Variation (model P) 3} {δ : ArithmeticDerivation}
    {B F : ℂ → Mat 3} {x : ℂ} {i : Space P} {j : Fin 3}

def Marked (V : Variation (model P) 3) (i : Space P) (j : Fin 3) (F : ℂ → Mat 3) (t : ℂ) : Prop :=
  t ∉ P ∧ line P t ∈ V.patch i ∧ highColumn j F t ∈ piece V.label (V.H i (line P t)) 1

theorem MovingRay.coherent (hm : MovingRay V.label (V.Q i) (V.H i (line P x)) (highColumn j F) x)
    (hw : V.weight = 0) (hp : 0 < V.data.p (whole (Space P)))
    (hF : ∀ᶠ t in 𝓝 x, Marked V i j F t ∧ Sample δ F B t) :
    ∃ U ∈ 𝓝 x, ∃ L ∈ 𝓝 (1 : Mat 3), ∀ R : RationalChange 3, Isom (V.Q i) R → R.l ∈ L →
      ∀ t ∈ U, ∀ s ∈ U, ∀ a ∈ U, ∀ b ∈ U, rayMatch (highColumn j F) R.l t s → rayMatch (highColumn j F) R.l a b →
        ∃ c : ℂ, deltaAction (discrepancy δ F B) R.l t s - deltaAction (discrepancy δ F B) R.l a b = c • R.l := by
  let v := highColumn j F
  obtain ⟨U,hU,L,hL,ho,hc,hh⟩ := hm.disk hF
  refine ⟨U,hU,L,hL,fun R hR hr t ht s hs a ha b hb hts hab => ?_⟩
  obtain ⟨f,hf,h⟩ := hh R hR hr
  rw [←(h t ht).2.2.2 s hs hts,←(h a ha).2.2.2 b hb hab]
  let M := deltaAction (discrepancy δ F B) R.l t (f t) - deltaAction (discrepancy δ F B) R.l a (f a)
  have h' (y : ℂ) (hy : y ∈ U) : Sample δ F B y ∧ Sample δ F B (f y) := ⟨(h y hy).1.2,(h y hy).2.1.2⟩
  obtain ⟨p,hp',hn⟩ := equation_of_isom hw hm.shape hp hR (hf t ht) (by
    filter_upwards [ho.eventually_mem ht] with y hy
    obtain ⟨⟨⟨h₁,h₂,h₃⟩,h₄⟩,⟨⟨h₅,h₆,h₇⟩,_⟩,⟨d,hd⟩,_⟩ := h y hy
    refine ⟨line P y,line P (f y),coord_line h₁,coord_line h₅,h₂,h₆,v y,high_ne_zero h₄.det,h₃,?_⟩
    change R.l.mulVec (highColumn j F y) ∈ _
    rw [hd]
    obtain ⟨w,hw',he⟩ := h₇
    exact ⟨d • w,fun k hk => by simp [hw' k hk],by rw [mulVec_smul,he]⟩)
  have hM (y : ℂ) (hy : y ∈ U) : rayMatch v M y (f y) := by
    apply (rayMatch_iff_bridge (h' y hy).2.det).mpr
    intro k hk
    apply comparison_agrees ho hc ht ha hf h' hp' hn R _ y hy
    intro z hz
    exact (rayMatch_iff_bridge (h' z hz).2.det).mp (h z hz).2.2.1 k hk
  have hv : ∀ᶠ y in 𝓝 x, rayMatch v (R.v*M) y y := by
    filter_upwards [hU] with y hy
    exact ((h y hy).2.2.1.reverse (high_ne_zero (h' y hy).1.det)).mul (hM y hy)
  obtain ⟨c,he⟩ := scalar_of_ray hm.polarized hm.shape hm.analytic hm.nonzero hm.highest hm.moving hm.null hv
  refine ⟨c,?_⟩
  have hd := congrArg (fun T => R.l * T) he
  simpa only [←mul_assoc,R.lv,one_mul,mul_smul_comm,mul_one] using hd

end
end ZilberPink.Fuchsian.SpinSquare

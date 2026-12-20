import ZilberPink.HiggsGermRamified
import ZilberPink.HiggsGermMass
import ZilberPink.HiggsGermOrder
import ZilberPink.ACHDiagonal
import ZilberPink.ACHExtension

/-!
# Estimating negative components modulo the zeroth filtration step
-/

namespace ZilberPink.Coordinates.HiggsGerm

open FixedPart Matrix Filter HodgeMinors PuncturedLine AffineLine PlaneVariation Energy.Hermitian.EndCover
open scoped Topology
noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {v : ℂ → Vec r} {b : ℝ} {m : ℕ}

theorem slow_mass (hb : 0 < b) (h : ∀ z ∈ upper, HorizontalAt w a Q H z)
    (hv : Slow (fun t => ‖v t‖)) (p : ℤ) (m : ℕ) :
    Slow (fun t => mass w a Q (diskFrame H b m t) (v t) p) := by
  obtain ⟨C,l,hC⟩ := halfplane_diagonal h
  let D := 2 + |(m:ℝ)/b| * ‖turn‖
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨B,n,hB,he⟩ := hv
  refine ⟨(r:ℝ)^2 * C * D^l * B^2,l+n*2,by positivity,?_⟩
  filter_upwards [eventually_disk,he] with t ht hv
  let z := logParameter b m (Complex.log t)
  have hz : 1 ≤ z.im := logParameter_height hb m (by rw [Complex.exp_log ht.1]; exact ht.2.le)
  have hh := (h z (zero_lt_one.trans_le hz)).1
  refine ⟨mass_nonneg hh _ _,?_⟩
  have hd (i) : (weilForm w a Q (H z) i i).re ≤ C * (D * (1+‖logCoord t‖))^l :=
    (hC z hz i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (logParameter_norm b m t) _) (by positivity))
  have hv' (i) := (norm_le_pi_norm (v t) i).trans hv.2
  change mass w a Q (H z) (v t) p ≤ _
  refine (mass_bound hh (by positivity) (by positivity) hd hv').trans_eq ?_
  rw [mul_pow,mul_pow,pow_add,pow_mul]
  ring

variable {P : Finset ℂ} {V : Variation (model P) r} {f : Space P → Vec r}

theorem marked_size (hp : p < 0) {t : ℂ} {x : Space P} (γ : Path ((model P).point (line P t)) ((model P).point x))
    {u : Vec r} (he : (V.transportChange γ).l.mulVec (f (line P t)) - u ∈
      step V.label (V.transportedFrame γ).val 0) :
    size V p (component V f p) t = mass V.weight V.label (V.Q x) (V.transportedFrame γ).val u p := by
  let e := V.transportChange γ
  let B := V.H (line P t) (line P t)
  let z := e.l.mulVec (f (line P t))
  have hh := component_sub (x := z) (V.polarized_transportedFrame γ).basis (step_incl (show p+1 ≤ 0 by omega) he)
  change hodgeComponent V.label (e.l*B) (z-(z-u)) p = hodgeComponent V.label (e.l*B) z p at hh
  rw [sub_sub_cancel] at hh
  change _ = FiniteMonodromy.energy _ _ _ (hodgeComponent V.label (e.l*B) u p)
  rw [hh,component_transport,show z = e.l.mulVec _ from rfl,mulVec_mulVec,e.vl,one_mulVec]
  exact (energy_transport _ _ _ (V.transportChange_isometry γ)).symm

def EndEstimate (V : Variation (model P) r) (f : Space P → Vec r) (q : Pole P) : Prop :=
  ∃ (m : ℕ) (b : ℝ) (x : Space P) (H : ℂ → Mat r) (u : ℂ → Vec r),
    0 < m ∧ 0 < b ∧ (∀ z ∈ upper, HorizontalAt V.weight V.label (V.Q x) H z) ∧ Slow (fun t => ‖u t‖) ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), let y := line P (q.back (q.scale*t^m))
      ∃ γ : Path ((model P).point y) ((model P).point x), (V.transportedFrame γ).val = diskFrame H b m t ∧
        (V.transportChange γ).l.mulVec (f y) - u t ∈ step V.label (V.transportedFrame γ).val 0

theorem subpower_of_estimates (h : ∀ q, EndEstimate V f q) (hp : p < 0) :
    Subpower P (size V p (component V f p)) := by
  apply Subpower.of_ramified
  intro q
  obtain ⟨m,b,x,H,u,hm,hb,hh,hu,hf⟩ := h q
  obtain ⟨C,N,hC,he⟩ := slow_mass hb hh hu p m
  refine ⟨m,hm,C,N,hC,?_⟩
  filter_upwards [hf,he] with t ht hs
  obtain ⟨γ,hγ,hg⟩ := ht
  rw [marked_size hp γ hg,hγ]
  exact hs

end
end ZilberPink.Coordinates.HiggsGerm

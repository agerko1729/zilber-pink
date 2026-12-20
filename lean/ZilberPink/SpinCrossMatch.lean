import ZilberPink.SpinCrossGraph
import ZilberPink.SpinCrossConstant
import ZilberPink.SpinCrossNeutral
import ZilberPink.SpinJetCanonical

/-!
# Comparing canonical corrections of two moving ternary systems

A rational map matching the highest lines may scale the polarization.
The discrepancies, with their scalar traces removed, intertwine at
the matched parameters. No arithmeticity of the connections is needed.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Cross

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {P Q : Finset ℂ} {V : Variation (model P) 3} {W : Variation (model Q) 3}
    {i : Space P} {k : Space Q} {A A' : ℂ → Mat 3} {C : Realization V A} {C' : Realization W A'}
    {j l : Fin 3} {s t x y : ℂ} {R : RationalChange 3}

open Infinitesimal
variable {δ : ArithmeticDerivation} {B B' : ℂ → Mat 3}

theorem neutral_of_canonical (hu : ∀ᶠ t in 𝓝 x, Active C i j t) (hk : Canonical C j δ B x) :
    Neutral (V.Q i) (highColumn j (C.C i)) (discrepancy δ (C.C i) B) x := by
  obtain ⟨i',hi,hn⟩ := hk
  exact hn.remark hu.self_of_nhds.marked.1 (hi.mono fun _ ht => ht.agrees) (hu.mono fun _ ht => ht.agrees)
    (analytic_of_linear (hi.mono fun _ ht => ht.linear))

theorem sample_near (ha : Regular P A) (hu : ∀ᶠ t in 𝓝 x, Active C i j t)
    (hb : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B t) : ∀ᶠ t in 𝓝 x, Sample δ (C.C i) B t := by
  filter_upwards [hu,hb.eventually_nhds,(hu.mono fun _ ht => ht.linear).eventually_nhds] with t ht hb hu
  exact Sample.of_system ha ht.marked.1 hb hu ht.det

theorem discrepancy_scalar
    (hw : V.weight = 0) (hw' : W.weight = 0) (ha : Regular P A) (ha' : Regular Q A')
    (hu : ∀ᶠ t in 𝓝 x, Active C i j t) (hu' : ∀ᶠ t in 𝓝 y, Active C' k l t)
    (hk : Canonical C j δ B x) (hk' : Canonical C' l δ B' y)
    (hb : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B t)
    (hb' : ∀ᶠ t in 𝓝 y, SolvesAt A' (arithVel δ A') B' t)
    (hi : Similarity (V.Q i) (W.Q k) R)
    (hv : Match (highColumn j (C.C i)) (highColumn l (C'.C k)) R.l x y) :
    ∃ c : ℂ, discrepancy δ (C'.C k) B' y * R.l - R.l * discrepancy δ (C.C i) B x = c • R.l := by
  have hx := hu.self_of_nhds.ray
  obtain ⟨f,h₀,hf,hm⟩ := exists_match hx hu'.self_of_nhds.ray hi hv
  have ht : Tendsto f (𝓝 x) (𝓝 y) := by simpa only [h₀] using hf.continuousAt.tendsto
  obtain ⟨p,hp,hn⟩ := equation_of_match hw hw' hi hf (hu.and ((ht.eventually hu').and hm))
  have he := comparison_constant hx hf hp hn
    ((sample_near ha hu hb).and ((ht.eventually (sample_near ha' hu' hb')).and hm))
  rw [h₀] at he
  exact scalar_on_branch hx (neutral_of_canonical hu hk) (neutral_of_canonical hu' hk') ht h₀ hi
    (hm.and (hu.mono fun _ h => h.ray.nonzero)) he

theorem clean_eq {D E : ℂ → Mat 3} (h : ∃ c : ℂ, E y * R.l - R.l * D x = c • R.l) :
    Pin.clean E y * R.l = R.l * Pin.clean D x := by
  obtain ⟨c,h⟩ := h
  have ht := congrArg (fun M : Mat 3 => (R.v * M).trace) h
  dsimp only at ht
  rw [mul_sub,trace_sub,←mul_assoc R.v R.l,R.vl,one_mul,trace_mul_comm R.v,mul_assoc,R.lv,mul_one,
    Matrix.mul_smul,R.vl,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at ht
  have he : c = Pin.scalar E y - Pin.scalar D x := by
    unfold Pin.scalar
    linear_combination -ht / 3
  rw [he,sub_smul] at h
  simp only [Pin.clean,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  exact sub_eq_sub_iff_sub_eq_sub.mp h

theorem discrepancy_clean
    (hw : V.weight = 0) (hw' : W.weight = 0) (ha : Regular P A) (ha' : Regular Q A')
    (hu : ∀ᶠ t in 𝓝 x, Active C i j t) (hu' : ∀ᶠ t in 𝓝 y, Active C' k l t)
    (hk : Canonical C j δ B x) (hk' : Canonical C' l δ B' y)
    (hb : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B t)
    (hb' : ∀ᶠ t in 𝓝 y, SolvesAt A' (arithVel δ A') B' t)
    (hi : Similarity (V.Q i) (W.Q k) R)
    (hv : Match (highColumn j (C.C i)) (highColumn l (C'.C k)) R.l x y) :
    Pin.clean (discrepancy δ (C'.C k) B') y * R.l = R.l * Pin.clean (discrepancy δ (C.C i) B) x :=
  clean_eq (discrepancy_scalar hw hw' ha ha' hu hu' hk hk' hb hb' hi hv)

end
end ZilberPink.Fuchsian.SpinSquare.Cross

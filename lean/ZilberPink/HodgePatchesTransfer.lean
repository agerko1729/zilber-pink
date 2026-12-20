import ZilberPink.HodgePatchesProject
import ZilberPink.HodgePatchesBall

/-!
# Quantitative separation in a locus containing the entire projected level germ
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

open GaugeFamily
variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

open ProjectionPatches
variable {f : Vec h → Vec q} {A : Set (Vec q)}

def HodgeChart.contributes (H : HodgeChart C W Q B v e V x N S) (f : Vec h → Vec q) (A : Set (Vec q)) :=
  ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → f (source C t) ∈ A ∧
    ((∀ i, IsAlgebraic ℚ (f (source C t) i)) → (∀ p ∈ H.deleted t, IsAlgebraic ℚ p) ∧
      HasArithmeticEquation (H.deleted t) (H.equation t))

theorem HodgeChart.project_transfer (hx : IsAlgebraic ℚ x.val)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) (h : H.contributes f A) :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → At A (f (source C 0)) (f (source C t)) := by
  let G := f ∘ source C
  have hc : AnalyticAt ℂ G 0 := analyticAt_pi_iff.mpr fun i => (hf i).analyticAt C.analytic
  have hm := parameter_mem (f := G) (C.relations.of_regular hf)
  filter_upwards [hc.eventually_analyticAt,eventually_eventually_nhds.mpr h,hm,H.separated_connection hx hf]
    with t hc h hm hs hl
  refine ⟨(h.self_of_nhds hl).1,hm,fun ha => ?_⟩
  obtain ⟨hp,hb⟩ := (h.self_of_nhds hl).2 ha
  intro hn
  obtain ⟨z,hz,hh,hn⟩ := ((hs hl hp hb).and_eventually (h.and (hc.continuousAt.tendsto.eventually hn))).exists
  exact hn ⟨(hh hz.1).1,hz.2.2.1⟩

theorem HodgeChart.project_piece (hx : IsAlgebraic ℚ x.val)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) (h : H.contributes f A) :
    ∃ K : Set (Vec q), Piece A K ∧ ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → f (source C t) ∈ K := by
  let F := f ∘ source C
  obtain ⟨k,s,b,_,hb,h₀,hu,hv⟩ := H.exists_patch hf
  let w := select s (F 0)
  let G := F ∘ b
  have ha : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => (hf i).analyticAt C.analytic
  have hg : AnalyticAt ℂ G w := ha.comp_of_eq hb h₀
  have ht := hb.continuousAt.tendsto
  rw [h₀] at ht
  have hh : ∀ᶠ z in 𝓝 w, ContinuousAt G z ∧ select s (G z) = z ∧ At A (G w) (G z) := by
    filter_upwards [hg.eventually_analyticAt,hu,ht.eventually (H.project_transfer hx hf h)] with z hz hu he
    rw [show G w = f (source C 0) from congrArg F h₀]
    exact ⟨hz.continuousAt,hu.2,he hu.1⟩
  obtain ⟨K,hK,he⟩ := piece_of_graph s hh
  refine ⟨K,hK,?_⟩
  filter_upwards [((select s).continuous.continuousAt.comp ha.continuousAt).eventually he,hv] with t he hv hl
  change (f ∘ source C) t ∈ K
  rw [← hv hl]
  exact he

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian

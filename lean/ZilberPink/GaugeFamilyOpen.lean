import ZilberPink.GaugeFamilyInverse

/-!
# Full projected rank gives an analytic lift over the arithmetic parameter locus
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


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Vec n → Y}

open FreeCoordinates

def projectedRank (M : Vec n → Y) (f : Vec n → Vec q) :=
  Module.finrank ℂ ((fderiv ℂ M 0).toLinearMap.ker.map (fderiv ℂ f 0).toLinearMap)

/-- A germ of analytic sections above *all* nearby points of the
arithmetic closure, landing on the given level. -/
def Liftable (M : Vec n → Y) (f : Vec n → Vec q) :=
  ∃ L : Vec q → Vec n, AnalyticAt ℂ L (f 0) ∧ L (f 0) = 0 ∧
    ∀ᶠ z in 𝓝 (f 0), z ∈ parameterClosure (f 0) → M (L z) = M 0 ∧ f (L z) = z

theorem ArithmeticLeaves.liftable (H : ArithmeticLeaves C M) (D : Specialization.Chart (f 0) k)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f t i)) :
    projectedRank M f ≤ k ∧ (k ≤ projectedRank M f → Liftable M f) := by
  have ha : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i => (hf i).analyticAt C.analytic
  obtain ⟨j,s,A,_,h⟩ := (H _ f hf).1
  obtain ⟨hr,_,_,b,hb,he,hu,_⟩ := h.self_of_nhds
  let S := select s
  let w := S (f 0)
  let F := retract D ∘ f ∘ b
  let G := S ∘ D.g
  have he' : b w = 0 := he
  have ht : Tendsto b (𝓝 w) (𝓝 0) := by rw [← he'];exact hb.continuousAt.tendsto
  have hv : Tendsto (f ∘ b) (𝓝 w) (𝓝 (f 0)) := ha.continuousAt.tendsto.comp ht
  have hz : retract D (f 0) = 0 := sub_self _
  have hF : AnalyticAt ℂ F w := by
    have hR : AnalyticAt ℂ (retract D) (f 0) := ((select D.idx).analyticAt _).sub analyticAt_const
    exact hR.comp_of_eq (ha.comp_of_eq hb he) (congrArg f he)
  have hG : AnalyticAt ℂ G 0 := (S.analyticAt _).comp D.analytic
  have hk : F w = 0 := by simp only [F,Function.comp_apply,he',hz]
  have hp := parameter_mem (C.relations.of_regular hf)
  have hi : ∀ᶠ z in 𝓝 w, D.g (F z) = f (b z) := by
    filter_upwards [hv.eventually D.recover,ht.eventually hp] with z hd hp
    exact hd (mem_parameterClosure.mp hp)
  have hi' : ∀ᶠ z in 𝓝 w, G (F z) = z := by
    filter_upwards [hi,hu] with z hi hu
    exact (congrArg S hi).trans hu.2
  obtain ⟨hk,hg⟩ := inverse_in_dimension hF hG hk hi'
  change projectedRank M f = j at hr
  rw [hr]
  refine ⟨hk,fun hk => ⟨b ∘ S,hb.comp (S.analyticAt _),he,?_⟩⟩
  have hR := (retract_continuous D).tendsto (f 0)
  rw [hz] at hR
  filter_upwards [D.recover,hR.eventually (hg hk),(S.continuous.tendsto _).eventually (hi.and hu)] with z he hh hi hp
  have hz : D.g (retract D z) = z := he (mem_parameterClosure.mp hp)
  change F (S (D.g (retract D z))) = _ at hh
  rw [hz] at hh
  exact ⟨hi.2.1,hi.1.symm.trans ((congrArg D.g hh).trans hz)⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian

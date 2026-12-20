import ZilberPink.HodgePatchesBase

/-!
# Local comparison of the dimensions of arithmetic relation loci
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

namespace ProjectionPatches

variable {A K T : Set (Vec q)} {u y z : Vec q}

open FreeCoordinates
variable {j : ℕ}

theorem analytic_retract (D : Specialization.Chart u k) (z : Vec q) : AnalyticAt ℂ (retract D) z :=
  ((select D.idx).analyticAt _).sub analyticAt_const

theorem relation_rank (D : Specialization.Chart u k) :
    ∀ᶠ y in 𝓝 u, y ∈ parameterClosure u → ∀ j, Nonempty (Specialization.Chart y j) →
      j ≤ k ∧ (k ≤ j → ∀ᶠ t in 𝓝 (retract D y), D.g t ∈ parameterClosure y) := by
  have ht := (retract_continuous D).tendsto u
  rw [show retract D u = 0 from sub_self _] at ht
  filter_upwards [eventually_eventually_nhds.mpr D.recover,ht.eventually D.analytic.eventually_analyticAt]
    with y hr ha hy j hE
  obtain ⟨E⟩ := hE
  let a := retract D y
  let F := retract D ∘ E.g
  let G := retract E ∘ D.g
  have he : D.g a = y := hr.self_of_nhds (mem_parameterClosure.mp hy)
  have he' : F 0 = a := congrArg (retract D) E.center
  have hF : AnalyticAt ℂ F 0 := (analytic_retract D _).comp E.analytic
  have hG : AnalyticAt ℂ G a := (analytic_retract E _).comp ha
  have h₀ : G a = 0 := by rw [show G a = retract E (D.g a) from rfl,he];exact sub_self _
  have hT := E.analytic.continuousAt.tendsto
  rw [E.center] at hT
  have hd : ∀ᶠ z in 𝓝 0, D.g (F z) = E.g z := by
    filter_upwards [hT.eventually hr,E.lands] with z hr hl
    exact hr (fun p h => hl p ((mem_parameterClosure.mp hy) p h))
  have h := inverse_in_dimension hF hG he' (by
    filter_upwards [hd,E.coords] with z hd he
    change retract E (D.g (F z)) = z
    rw [hd,retract,he,add_sub_cancel_left])
  refine ⟨h.1,fun hj => ?_⟩
  have h' := hG.continuousAt.tendsto
  rw [h₀] at h'
  filter_upwards [h.2 hj,h'.eventually hd,h'.eventually E.lands] with t ht hd he
  rw [ht] at hd
  rw [hd]
  exact mem_parameterClosure.mpr he

end ProjectionPatches

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian

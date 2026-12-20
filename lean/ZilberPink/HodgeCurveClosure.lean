import ZilberPink.HodgeCurveDimension

/-!
# Equal dimension forces equality of arithmetic closures near the original parameter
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

theorem relation_closure (D : Specialization.Chart u k) :
    ∀ᶠ y in 𝓝 u, y ∈ parameterClosure u → ∀ j, Nonempty (Specialization.Chart y j) →
      j ≤ k ∧ (k ≤ j → parameterClosure y = parameterClosure u) := by
  have ht := (retract_continuous D).tendsto u
  rw [show retract D u = 0 from sub_self _] at ht
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp D.analytic.eventually_analyticAt
  filter_upwards [relation_rank D,ht.eventually (Metric.ball_mem_nhds _ hr)] with y h hm hy j hE
  obtain ⟨hj,he⟩ := h hy j hE
  refine ⟨hj,fun ht => Set.Subset.antisymm (fun _ hz p hp hu => hz p hp (hy p hp hu)) ?_⟩
  intro z hz p hp he'
  apply hz p hp
  have hP : AnalyticOnNhd ℂ (fun v => p.eval (D.g v)) (Metric.ball 0 r) :=
    fun v hv => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (ha hv)) p
  have h₀ : p.eval (D.g 0) = 0 :=
    hP.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hm
      ((he ht).mono fun _ h => h p hp he') (Metric.mem_ball_self hr)
  rwa [D.center] at h₀

theorem algebraic_of_zero (A : Specialization.Chart u 0) : ∀ i, IsAlgebraic ℚ (u i) := by
  obtain ⟨y,hy,h,he⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense u) _ A.recover
  have hu : y = u := (hy he).symm.trans ((congrArg A.g (Subsingleton.elim _ 0)).trans A.center)
  rwa [hu] at h

theorem countable_algebraic (q : ℕ) : {u : Vec q | ∀ i, IsAlgebraic ℚ (u i)}.Countable := by
  haveI : Countable k₀ :=
    ((Algebraic.countable ℚ ℂ).mono (show (k₀ : Set ℂ) ⊆ {x | IsAlgebraic ℚ x} from
      fun _ h => mem_algebraicClosure_iff.mp h)).to_subtype
  apply (countable_range (fun t : Fin q → k₀ => fun i => (t i : ℂ))).mono
  exact fun x hx => ⟨fun i => ⟨x i,mem_algebraicClosure_iff.mpr (hx i)⟩,rfl⟩

end ProjectionPatches

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian

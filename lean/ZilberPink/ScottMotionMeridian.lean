import ZilberPink.ScottMotionNormal
import ZilberPink.ScottMotionSlide
import ZilberPink.GroupRigidityArithmetic

/-! Conjugating a normalized equation and its punctures preserves paired meridian similarity. -/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation PlaneFlag Infinitesimal AffineLine PathCover
open RiemannCover.Inertia Physical ConjugateReturn LogDegree MeridianLimit
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {N : PolMat r}

open RegularSingular Energy.Characters

variable {V : Variation (model P) r} {x : punctured P}
    (C : Realization V A) (h : NormalSplit P A d) (σ : ArithmeticAut)
    {y : punctured (P.image σ)}

def moved (e : Change ⟨P,x⟩ ⟨P.image σ,y⟩) : FundamentalGroup (punctured P) x →* Mat r :=
  (returnRep (analytic_image h σ) y (initial_map_det x C σ)).comp e.loops.toMonoidHom

theorem betti (ha : AnalyticOnNhd ℂ A (punctured P)) (g : FundamentalGroup (punctured P) x) :
    returnRep ha x (initial_det x C) g = V.loopMatrices (classicalLine P) x g := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  rw [returnRep_loop,initial,C.returnMatrix_eq_betti]

theorem meridian {q : Pole P} {g : FundamentalGroup (punctured P) x}
    (hg : Meridian (place q) g) {a : FundamentalGroup (punctured (P.image σ)) y}
    (ha : Meridian ((place q).map σ) a) :
    Similar (returnRep (analytic_image h σ) y (initial_map_det x C σ) a)
      (V.loopMatrices (classicalLine P) x g) := by
  obtain ⟨N,hN,hd⟩ := exists_clears h.fitted
  have hh := normal_image h σ
  have hs := split_local hh (clears_image σ hN) (profile_image σ hd) (pole σ q)
  have hr := unitSpectrum_factor h hN hd q
  rw [residue_image] at hs
  rw [←place_pole] at ha
  have hv := meridian_similar (analytic_image h σ) (initial_map_det x C σ) ha hs (hr.map σ)
  rw [circle_pole] at hv
  have hu := meridian_similar (fun _ hz => C.analytic_connection hz) (initial_det x C) hg
    (split_local h hN hd q) hr
  rw [betti C] at hu
  exact hv.trans ((similar_residue (similar_of_unitSpectrum hr σ)).trans hu.symm)

theorem paired {n : ℕ} (b : MeridianCircuit x n) (e : Change ⟨P,x⟩ ⟨P.image σ,y⟩)
    (he : MeridianOrbit.Slide e) (hm : ∀ t ∈ P, e.map t = σ t) (i : Fin n) :
    Similar (moved C h σ e (b.loop i)) (V.loopMatrices (classicalLine P) x (b.loop i)) := by
  obtain ⟨q,hq⟩ := GroupRigidity.pole_of_circuit b i
  have hv := he.place (b.places ▸ mem_range_self i) (b.meridian i)
  change Meridian ((b.place i).map e.map) (e.loops (b.loop i)) at hv
  have ht : (place q).map e.map = (place q).map σ := by
    cases q with
    | none => rfl
    | some z => exact congrArg some (hm z.val z.property)
  rw [←hq,ht] at hv
  exact meridian C h σ (hq.symm ▸ b.meridian i) hv

end
end ZilberPink.ScottMotion

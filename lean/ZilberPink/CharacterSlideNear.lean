import ZilberPink.CharacterSlideStage

/-! Local agreement of joint integral characters under slides that fix a finite character test. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

namespace Stage

variable {B : Type} [TopologicalSpace B] (f : B → Stage l r)

private theorem integer_eq {x y : ℂ} (hx : x ∈ range (fun n : ℤ => (n:ℂ)))
    (hy : y ∈ range (fun n : ℤ => (n:ℂ))) (h : dist x y < 1) : x = y := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  rw [dist_eq_norm] at h
  have hh := (Complex.abs_re_le_norm _).trans_lt h
  have hu : |m - n| < 1 := by
    simp only [Complex.sub_re,Complex.intCast_re] at hh
    exact_mod_cast hh
  rw [abs_lt] at hu
  exact congrArg (fun t : ℤ => (t:ℂ)) (by omega)

def Integral (S : Stage l r) : Prop :=
  ∀ g, (S.rep g).trace ∈ range (fun n : ℤ => (n:ℂ))

theorem near (a : B) (hu : ContinuousAt (fun t => (f t).u) a)
    (hi : Injective (f a).u) (hP : ∀ t, Finset.univ.image (f t).u = (f t).X.P)
    (hw : ∀ t, (f a).X.w.val = (f t).X.w.val) (hI : ∀ t, (f t).Integral)
    (hA : ∀ γ : Path (f a).X.w (f a).X.w, ContinuousAt (fun t => (returnMatrix (f t).A γ 1).trace) a) :
    ∀ᶠ t in 𝓝 a, (f a).Equivalent (f t) := by
  let X := (f a).X
  obtain ⟨K,hK,ht⟩ := finite_paths X.P X.w r
  have hn : ∀ᶠ t in 𝓝 a, ∀ γ ∈ K, dist (returnMatrix (f t).A γ 1).trace (returnMatrix (f a).A γ 1).trace < 1 :=
    (eventually_all_finite hK).mpr fun γ _ => (hA γ).tendsto.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [hu.tendsto.eventually (ScottMotion.slide_loops hi (hP a) X.w K hK),hn] with t he hn
  rw [hP t] at he
  obtain ⟨y,e,hs,hv,hy,hγ⟩ := he
  have he : y = (f t).X.w := Subtype.ext (hy.symm.trans (hw t))
  subst y
  refine ⟨e,hs,hv,ht ((f t).rep.comp e.loops.toMonoidHom) (f a).rep fun γ hγ' => ?_⟩
  apply integer_eq (hI t _) (hI a _)
  have hh := congrFun (framedReturn_eq_of_path (hγ γ hγ') (fun b : B × ℂ => (f b.1).A b.2) (fun _ => 1)) t
  change returnMatrix (f t).A (e.onPath γ) 1 = returnMatrix (f t).A γ 1 at hh
  change dist ((f t).rep (e.loops (.fromPath (.mk γ)))).trace ((f a).rep (.fromPath (.mk γ))).trace < 1
  rw [e.loops_apply,rep,rep,returnRep_loop,returnRep_loop,hh]
  exact hn γ hγ'

end Stage

end
end ZilberPink.CharacterSlide

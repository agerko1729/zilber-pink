import ZilberPink.ScottMotionArithmetic
import ZilberPink.FirstMonodromyActual
import ZilberPink.FirstMonodromyPreserve

/-! A chart of coefficients carrying normalized monodromy and its distinguished initial frame. -/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation PlaneFlag Infinitesimal AffineLine PathCover
open RiemannCover.Inertia Physical ConjugateReturn LogDegree MeridianLimit
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Energy.Characters

variable {r m k l : ℕ} {P : Finset ℂ} {x : punctured P} {p : Vec m} {C : Specialization.Chart p k}
    {V : Variation (model P) r} {A : Vec k → ℂ → Mat r} {u : Vec k → Fin l → ℂ} {L : Vec k → Mat r}
    {R : Realization V (A 0)} {d : Fin r → ℤ} {hn : NormalSplit P (A 0) d}

def CountableMotion {B : ℂ → Mat r} (R : Realization V B) (hn : NormalSplit P B d) (x : punctured P) : Prop :=
  ∀ g : FundamentalGroup (punctured P) x, ∃ K : Set ℂ, K.Countable ∧
    ∀ (σ : ArithmeticAut) (y : punctured (P.image σ)) (e : Change ⟨P,x⟩ ⟨P.image σ,y⟩),
      σ x.val = y.val → MeridianOrbit.Slide e → (∀ t ∈ P, e.map t = σ t) → (moved R hn σ e g).trace ∈ K

theorem AlgebraicMotion.countable {B : ℂ → Mat r} {R : Realization V B} {hn : NormalSplit P B d}
    (ha : AlgebraicMotion R hn x) : CountableMotion R hn x :=
  fun g => ⟨_,Algebraic.countable ℚ ℂ,fun σ y e hy he hm => ha σ y e hy he hm g⟩

structure ChartData (C : Specialization.Chart p k) (R : Realization V (A 0)) (x : punctured P)
    (L : Vec k → Mat r) (u : Vec k → Fin l → ℂ) : Prop where
  mark : IsAlgebraic ℚ x.val
  center : initial x R = L 0
  frame : AnalyticAt ℂ L 0
  sites : ContinuousAt u 0
  injective : Injective (u 0)
  image : Finset.univ.image (u 0) = P
  analytic : ∀ z ∉ P, AnalyticAt ℂ (uncurry A) (0,z)
  equivariant : ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ p = C.g t →
    A t = conjugate σ (A 0) ∧ u t = σ ∘ u 0 ∧ L t = σ.toRingHom.mapMatrix (L 0)

variable (H : ChartData (A:=A) C R x L u)

include H in
theorem ChartData.analytic_return (γ : Path x x) : AnalyticAt ℂ (fun t => returnMatrix (A t) γ (L t)) 0 :=
  analytic_framedReturn (A:=uncurry A) γ (fun s => H.analytic _ (γ s).property) H.frame (H.center ▸ initial_det x R)

include H in
theorem ChartData.central (γ : Path x x) : returnMatrix (A 0) γ (L 0) = V.loopMatrices (classicalLine P) x (.fromPath (.mk γ)) := by
  rw [←H.center,initial,R.returnMatrix_eq_betti]

include H in
theorem ChartData.slides (hn : NormalSplit P (A 0) d) (S : Set (Path x x)) (hs : S.Finite) :
    ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ p = C.g t →
      ∃ (y : punctured (P.image σ)) (e : Change ⟨P,x⟩ ⟨P.image σ,y⟩), σ x.val = y.val ∧
        MeridianOrbit.Slide e ∧ (∀ z ∈ P, e.map z = σ z) ∧
        ∀ γ ∈ S, returnMatrix (A t) γ (L t) = moved R hn σ e (.fromPath (.mk γ)) := by
  filter_upwards [H.sites.tendsto.eventually (ScottMotion.slide_loops H.injective H.image x S hs),H.equivariant] with t ht he σ hσ
  obtain ⟨hA,hu,hL⟩ := he σ hσ
  have hh : Finset.univ.image (u t) = P.image σ := by rw [hu,←Finset.image_image,H.image]
  rw [hh] at ht
  obtain ⟨y,e,hs,hm,hx,he⟩ := ht
  refine ⟨y,e,(σ.fix H.mark).trans hx,hs,?_,fun γ hγ => ?_⟩
  · intro z hz
    rw [←H.image] at hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact (hm i).trans (congrFun hu i)
  have h := congrFun (framedReturn_eq_of_path (he γ hγ) (uncurry A) L) t
  change returnMatrix (A t) (e.onPath γ) (L t) = returnMatrix (A t) γ (L t) at h
  rw [←h,hA,hL,←H.center]
  change _ = returnRep (analytic_image hn σ) y (initial_map_det x R σ) (e.loops (.fromPath (.mk γ)))
  rw [e.loops_apply,returnRep_loop]

end
end ZilberPink.ScottMotion

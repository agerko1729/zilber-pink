import ZilberPink.CharacterSlideContinuation

/-! A single slide matches the character of every conjugated return with the original Betti character. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

open Equations Equations.Filtered ConjugateReturn ArithmeticKernel FrameTuple GaugeFamily

variable {P : Finset ℂ} {x : punctured P} {V : Variation (model P) r}
    {d : Fin r → ℤ} {h : ℕ} {p : Vec (h+r*r)} {W : Slots d l → Ring h} {s : Fin l → Fin h}

theorem slide_of_presentation (hp : BasedPresentation W (fun b => b ∘ s) V x p)
    (R : Realization V (coeff W (base h r p))) (hm : MotionAligns V x) (hx : IsAlgebraic ℚ x.val)
    (σ : ArithmeticAut) (y : punctured (P.image σ)) (hy : σ x.val = y.val) :
    ∃ e : Change ⟨P,x⟩ ⟨P.image σ,y⟩, Slide e ∧ (∀ t ∈ P, e.map t = σ t) ∧
      ∀ g, (moved R hp.normal σ e g).trace = (V.loopMatrices (classicalLine P) x g).trace := by
  let π := Fin.castAdd (r*r) ∘ s
  have he : Finset.univ.image (p ∘ π) = P := hp.poles
  obtain ⟨M⟩ := exists_spectrumModel (p:=p) (π:=π) hx hp.distinct (by rw [he];exact x.property)
  let B := coeff W ∘ base h r
  let K := spectrumAt P x.val (B p)
  have hK : K ⊆ range (fun j : ℤ => (j:ℂ)) := by
    rw [show K = bettiSpectrum V x from (bettiSpectrum_eq R).symm]
    exact bettiSpectrum_integral V x
  have hB (t : M.T.M.Points) (z : ℂ) (hz : z ∉ M.sites t) : AnalyticAt ℂ (uncurry B) (M.tuple t,z) := by
    have hd := specializes_denominator (s:=s) (q:=M.tuple t) (hp.denominator.trans (congrArg polePolynomial he.symm))
      hp.distinct (M.good (M.T.M.value t)).1 (M.specializes t)
    exact analytic_coefficient hd hz
  have hh : ∀ᶠ t in 𝓝 (M.T.M.point M.b), M.values B t = K := by
    have ht : Tendsto M.tuple (𝓝 (M.T.M.point M.b)) (𝓝 p) := by
      have hz := M.continuous_tuple.tendsto (M.T.M.point M.b)
      rwa [M.tuple_at] at hz
    exact (ht.eventually (aligned_spectrum_near hp hm)).mono fun t ht => ht (M.specializes t)
  let S : Stage l r := ⟨⟨P,x⟩,p ∘ π,B p,analytic_equation hp.denominator⟩
  let T : Stage l r := ⟨⟨P.image σ,y⟩,σ ∘ p ∘ π,conjugate σ (B p),analytic_image hp.normal σ⟩
  have hs : stage M hB (M.T.M.point M.b) = S := by
    apply Stage.eq_of_fields
    · exact (congrArg (fun a => Finset.univ.image (a ∘ π)) M.tuple_at).trans he
    · rfl
    · exact congrArg (· ∘ π) M.tuple_at
    exact congrArg B M.tuple_at
  have ht : stage M hB (M.T.M.point (M.hT.act σ M.b)) = T := by
    apply Stage.eq_of_fields
    · change Finset.univ.image (M.tuple _ ∘ π) = P.image σ
      rw [M.tuple_act,Function.comp_assoc,←Finset.image_image,he]
    · exact (σ.fix hx).symm.trans hy
    · exact congrArg (· ∘ π) (M.tuple_act σ)
    exact (congrArg B (M.tuple_act σ)).trans (coeff_act σ W _)
  have hst := continuation M hB hK hh (M.T.M.point M.b) (M.T.M.point (M.hT.act σ M.b))
  rw [hs,ht] at hst
  obtain ⟨e,he',hu,hg⟩ := hst
  refine ⟨e,he',?_,fun g => ?_⟩
  · intro t ht
    rw [←he] at ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact hu i
  rw [←betti R S.analytic]
  exact (returnRep_trace T.analytic y (initial_map_det x R σ) (e.loops g)).trans
    ((hg g).trans (returnRep_trace S.analytic x (initial_det x R) g).symm)

theorem exists_slide {A : ℂ → Mat r} (C : Realization V A) (hn : NormalSplit P A d)
    (hm : MotionAligns V x) (hx : IsAlgebraic ℚ x.val) (σ : ArithmeticAut) (y : punctured (P.image σ))
    (hy : σ x.val = y.val) :
    ∃ e : Change ⟨P,x⟩ ⟨P.image σ,y⟩, Slide e ∧ (∀ t ∈ P, e.map t = σ t) ∧
      ∀ g, (moved C hn σ e g).trace = (V.loopMatrices (classicalLine P) x g).trace := by
  obtain ⟨d,Y,Z,T,e,b,L,N,n,Q,S,hS,H⟩ := exists_hodge_chart V x hx (0 : Vec 0)
  letI := hS
  let s := fun i : Fin P.card => Fintype.equivFin (Packet d P.card (count r b 0)) (.inr (.inl i))
  have hp := H.based
  obtain ⟨R,_⟩ := hp.realized
  obtain ⟨e,he,hu,h⟩ := slide_of_presentation (s:=s) hp R hm hx σ y hy
  refine ⟨e,he,hu,?_⟩
  rw [moved_eq C hn hp.normal σ e hy R]
  exact h

end
end ZilberPink.CharacterSlide

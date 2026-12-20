import ZilberPink.FirstMonodromyMark
import ZilberPink.FirstMonodromyShift

/-! Simultaneous motion of the labeled poles and the marked point. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open Coordinates PathCover Filter Function
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {l : ℕ}
    {u : Z → Fin l → ℂ} {a : Z} {e : Z → ℂ} {P : Finset ℂ} {x : punctured P}

def shiftedPoles (v : Fin l → ℂ) (c : ℂ) := Finset.univ.image (fun i => v i - c)

theorem off_shiftedPoles (v : Fin l → ℂ) (c z : ℂ) :
    z ∉ shiftedPoles v c ↔ z+c ∉ Finset.univ.image v := by
  simp only [shiftedPoles,Finset.mem_image,Finset.mem_univ,true_and,sub_eq_iff_eq_add]

omit [NormedSpace ℂ Z] in
theorem exists_moving_mark_tests (hu : ContinuousAt u a) (he : ContinuousAt e a)
    (hi : Injective (u a)) (hp : Finset.univ.image (u a) = P) (x : punctured P) (h₀ : e a = 0) :
    ∃ S : Set (Path x x), S.Finite ∧ ∀ᶠ w in 𝓝 a, MovingTests (shiftedPoles (u w) (e w)) x S := by
  obtain ⟨S,hS,h⟩ := exists_moving_tests (u a) hi hp x
  let v := fun w i => u w i - e w
  have h₁ : v a = u a := funext fun i => by simp [v,h₀]
  have hv : ContinuousAt v a := continuousAt_pi.mpr fun i => (continuousAt_pi.mp hu i).sub he
  exact ⟨S,hS,((show Tendsto v (𝓝 a) (𝓝 (u a)) from h₁ ▸ hv.tendsto).eventually h)⟩

variable {r : ℕ} {S : Set (Path x x)} {A : Z × ℂ → Mat r} {L : Z → Mat r}

theorem MovingTests.marked [Fintype S] (h : MovingTests (shiftedPoles (u a) (e a)) x S)
    (he : AnalyticAt ℂ e a) (ha : ∀ z ∉ Finset.univ.image (u a), AnalyticAt ℂ A (a,z))
    (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) :
    let F := loopTuple S (translateFamily A e) L
    (∃ (y : punctured (Finset.univ.image (u a))) (f : Path x x → Path y y),
      y.val = x.val + e a ∧ Generates (f '' S) ∧ ∀ γ : S, (∀ t, (γ.val t).val + e a = (f γ.val t).val) ∧
        F a γ = returnMatrix (fun z => A (a,z)) (f γ.val) (L a)) ∧
    AnalyticAt ℂ F a ∧ ∀ v, v ∈ (fderiv ℂ F a).toLinearMap.ker ↔
      Framed (Finset.univ.image (u a)) (fun z => A (a,z)) (fun z => fderiv ℂ A (a,z) (v,0)) (x.val+e a)
        (fderiv ℂ L a v * (L a)⁻¹ - fderiv ℂ e a v • A (a,x.val+e a)) := by
  have hp := off_shiftedPoles (u a) (e a)
  obtain ⟨y,f,hy,hf,hg⟩ := h.translated_paths hp
  refine ⟨⟨y,f,hy,hf,fun γ => ⟨(hg γ.val γ.property).1,(hg γ.val γ.property).2 r (fun z => A (a,z)) (L a)⟩⟩,
    h.analytic (fun z hz => analytic_translateFamily (ha _ ((hp z).mp hz)) he) hl hd,h.mark_kernel hp he ha hl hd⟩

end
end ZilberPink.Fuchsian.Infinitesimal

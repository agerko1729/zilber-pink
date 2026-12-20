import ZilberPink.FirstMonodromyPreserve

/-! In translated coordinates the loop tuples are the actual return
matrices of the translated based paths. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open Coordinates PathCover Filter Energy.Characters Set
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {r : ℕ} {D D' : Set ℂ} {x : D} {y : D'} {γ : Path x x} {δ : Path y y}
    {A : ℂ → Mat r} {c : ℂ}

private theorem Along.translate {f : I → Mat r} (h : Along (LinearAt A) δ f)
    (he : ∀ t, (γ t).val + c = (δ t).val) : Along (LinearAt (fun z => A (z+c))) γ f := by
  intro s
  obtain ⟨U,hU,hu⟩ := h s
  refine ⟨fun z => U (z+c),?_,?_⟩
  · rw [← he s] at hU
    have ht : ContinuousAt (fun z => z + c) (γ s).val := continuousAt_id.add continuousAt_const
    filter_upwards [ht.eventually hU] with z hz
    have hv := hz.scomp_of_eq z ((hasDerivAt_id' z).add_const c) rfl
    simpa only [LinearAt,Function.comp_def,one_smul] using hv
  filter_upwards [hu] with t ht
  rw [he,ht]

theorem returnMatrix_translate (he : ∀ t, (γ t).val + c = (δ t).val) (N : Mat r) :
    returnMatrix (fun z => A (z+c)) γ N = returnMatrix A δ N := by
  have h : Along (LinearAt (fun z => A (z+c))) γ = Along (LinearAt A) δ := by
    funext f
    apply propext
    refine ⟨fun hh => ?_,fun hh => hh.translate he⟩
    have hj := hh.translate (γ:=δ) (c:=-c) (fun t => by rw [← he];abel)
    simpa only [add_assoc,neg_add_cancel,add_zero] using hj
  unfold returnMatrix
  rw [h]

theorem MovingTests.translated_paths {P P' Q : Finset ℂ} {x : punctured P} {S : Set (Path x x)}
    (h : MovingTests Q x S) (hp : ∀ z, z ∉ Q ↔ z+c ∉ P') :
    ∃ (y : punctured P') (f : Path x x → Path y y), y.val = x.val + c ∧ Generates (f '' S) ∧
      ∀ γ ∈ S, (∀ t, (γ t).val + c = (f γ t).val) ∧ ∀ (r : ℕ) (A : ℂ → Mat r) (N : Mat r),
        returnMatrix (fun z => A (z+c)) γ N = returnMatrix A (f γ) N := by
  obtain ⟨u,g,hx,hg,he⟩ := h
  let y : punctured P' := ⟨u.val+c,(hp _).mp u.property⟩
  have him : Homeomorph.addRight c '' punctured Q = punctured P' := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact (hp _).mp ht
    intro hz
    exact ⟨z-c,(hp _).mpr (by rwa [sub_add_cancel]),sub_add_cancel _ _⟩
  let e : Change ⟨Q,u⟩ ⟨P',y⟩ := ⟨Homeomorph.addRight c,him,rfl⟩
  refine ⟨y,e.onPath ∘ g,congrArg (· + c) hx,?_,fun γ hγ => ?_⟩
  · rw [image_comp]
    exact hg.change e
  have ht (t : I) : (γ t).val + c = ((e.onPath ∘ g) γ t).val := by
    change (γ t).val + c = (g γ t).val + c
    rw [he γ hγ t]
  exact ⟨ht,fun _ _ _ => returnMatrix_translate ht _⟩

end
end ZilberPink.Fuchsian.Infinitesimal

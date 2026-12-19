import ZilberPink.TannakianDescent
import ZilberPink.AAIDyadic

/-!
# Polynomial dependencies extend to continuous functions on the completion
-/

namespace ZilberPink.Tannakian

open Set Trace
noncomputable section

variable {G I : Type} [Group G] (s : I → Completion G → ℚ_[2])
    (hs : ∀ i, Continuous (s i))

include hs in
theorem completed_adjoin {f : Completion G → ℚ_[2]} (hf : Continuous f)
    (h : f ∘ eta G ∈ Algebra.adjoin ℚ_[2] (range fun i => s i ∘ eta G)) :
    f ∈ Algebra.adjoin ℚ_[2] (range s) := by
  let V := Algebra.adjoin ℚ_[2] (range s)
  have hx (g : G → ℚ_[2]) (hg : g ∈ Algebra.adjoin ℚ_[2] (range fun i => s i ∘ eta G)) :
      ∃ u ∈ V, Continuous u ∧ g = u ∘ eta G := by
    induction hg using Algebra.adjoin_induction with
    | mem _ he =>
      obtain ⟨i,rfl⟩ := he
      exact ⟨s i,Algebra.subset_adjoin (mem_range_self i),hs i,rfl⟩
    | algebraMap c => exact ⟨_,V.algebraMap_mem c,continuous_const,rfl⟩
    | add _ _ _ _ hu hv =>
      obtain ⟨u,hu,hcu,rfl⟩ := hu
      obtain ⟨v,hv,hcv,rfl⟩ := hv
      exact ⟨u+v,V.add_mem hu hv,hcu.add hcv,rfl⟩
    | mul _ _ _ _ hu hv =>
      obtain ⟨u,hu,hcu,rfl⟩ := hu
      obtain ⟨v,hv,hcv,rfl⟩ := hv
      exact ⟨u*v,V.mul_mem hu hv,hcu.mul hcv,rfl⟩
  obtain ⟨u,hu,hcu,he⟩ := hx _ h
  rw [funext (completed_ext hf hcu (congrFun he))]
  exact hu

include hs in
theorem completed_of_complex {f : Completion G → ℚ_[2]} (hf : Continuous f)
    (v : I → G → ℤ) (w : G → ℤ)
    (hv : ∀ i, s i ∘ eta G = castFun ℚ_[2] (v i)) (hw : f ∘ eta G = castFun ℚ_[2] w)
    (h : castFun ℂ w ∈ Algebra.adjoin ℂ (range fun i => castFun ℂ (v i))) :
    f ∈ Algebra.adjoin ℚ_[2] (range s) := by
  apply completed_adjoin s hs hf
  simp only [hv,hw]
  exact adjoin_change_field v w h

end
end ZilberPink.Tannakian

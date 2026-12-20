import ZilberPink.ClosedFamilyGaugeWindows
import ZilberPink.ClosedFamilyRelative

/-! The realizability condition is relatively closed for every integral polarized variation. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates ClosedFamily PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {P : Finset ℂ} {x : punctured P} {S : Set (Path x x)}
    {V : Variation (model P) r} {B : Mat r} {l : ℕ} {u : Fin l → ℂ}

theorem Carries.of_closure_general (hs : S.Finite)
    (hm : MovingTests (Finset.univ.image u) x S) (hi : Injective u)
    (hu : u ∈ closure {v | Carries V x S (Finset.univ.image v)}) :
    Carries V x S (Finset.univ.image u) := by
  let D := Finset.univ.image u
  obtain ⟨y,f,hy,hf,hpath⟩ := hm
  obtain ⟨s,_,he⟩ := sample hs hy hpath hi rfl hu isClosed_empty (empty_subset _)
  have hk (K : Set ℂ) (hK : IsClosed K) (hK' : K ⊆ punctured D) :
      ∃ t : ClosedFamily.Sample y V.weight V.label (form V x), t.rep = s.rep ∧ t.Fixes K := by
    obtain ⟨t,ht,hg⟩ := sample hs hy hpath hi rfl hu hK hK'
    refine ⟨t,t.rep_eq s hf ?_,ht⟩
    rintro δ ⟨γ,hγ,rfl⟩
    exact (hg γ hγ).trans (he γ hγ).symm
  obtain ⟨W,hw,ha,hq,hr⟩ := realize_windows_general hk
  refine ⟨W,y,f,hy,hw,ha,hq,hf,fun γ hγ => ⟨hpath γ hγ,?_⟩⟩
  rw [←cast_classical W,hr,s.cast,he γ hγ]

theorem Carries.of_tendsto_general {I : Type*} {f : Filter I} [f.NeBot] {v : I → Fin l → ℂ}
    (hs : S.Finite)
    (hm : MovingTests (Finset.univ.image u) x S) (hi : Injective u)
    (ht : Tendsto v f (𝓝 u)) (hu : ∀ᶠ i in f, Carries V x S (Finset.univ.image (v i))) :
    Carries V x S (Finset.univ.image u) :=
  of_closure_general hs hm hi (mem_closure_of_tendsto ht hu)

theorem isClosed_carries_general (hs : S.Finite)
    (l : ℕ) : IsClosed {u : MarkedConfigurations x S l | Carries V x S (Finset.univ.image u.val)} := by
  let C := {v : Fin l → ℂ | Carries V x S (Finset.univ.image v)}
  have he : {u : MarkedConfigurations x S l | Carries V x S (Finset.univ.image u.val)} =
      Subtype.val ⁻¹' closure C := by
    ext u
    exact ⟨fun hu => subset_closure (s:=C) hu,Carries.of_closure_general hs u.property.2 u.property.1⟩
  rw [he]
  exact isClosed_closure.preimage continuous_subtype_val

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
